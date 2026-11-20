use std::collections::VecDeque;

use anyhow::{Context, Result, bail, ensure};
use id_arena::Arena;
use smallvec::{SmallVec, smallvec};
use smol_str::{SmolStr, ToSmolStr};

use super::cflow::{Cond, CondRhs, RawBlock, RawBlockExit, build_raw_from_proto};
use super::ssa::{Input, Phi, Ssa};
use super::{
    self as ir, Block, BlockExit, Capture, DebugBinding, Function, Pack, PackId, ParamCell, Value,
    ValueId,
};
use crate::collections::{ArenaSet, HashMap, HashSet, IndexMap, IndexSet, RegSet};
use crate::common::ByteString;
use crate::disasm::Chunk;
use crate::il::{
    self, ChildProtoId, ConstId, Count, DecodedInstr, ImportPath, Proto, ProtoId, ProtoTypeInfo,
    StringId, reg_add, reg_range,
};
use crate::ir::fir::{Cell, CellId, CellOrigin, ControlFlowGraph, Edge};
use crate::ir::graph::{GraphView as _, GraphViewMut as _};
use crate::ir::{Debug, DebugLocal, Unit, UserdataTypeMapping};
use crate::operator::{BinOp, UnOp};

pub const CAPTURE_VAL: u8 = 0;
pub const CAPTURE_REF: u8 = 1;
pub const CAPTURE_UPVAL: u8 = 2;

/// An open value pack waiting for a variadic consumer.
#[derive(Debug, Clone, Copy)]
struct PendingValues {
    /// First register the pack fills.
    base: u8,
    /// The open pack.
    pack: PackId,
}

/// A register value that can be projected from an open pack when needed.
#[derive(Debug, Clone, Copy)]
struct DeferredValue {
    /// Pack that contains the value.
    pack: PackId,
    /// Zero-based position in the pack.
    index: usize,
}

/// A place that needs a captured register in a cell.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
enum CellOpen {
    /// A reference `CAPTURE` instruction.
    Capture { block: usize, instr: usize },
    /// The end of a block, before the block's exit, where a hoist needs the cell.
    Hoisted { block: usize, reg: u8 },
    /// The start of the function, before the entry block runs.
    Entry { reg: u8 },
}

/// Cells of the registers that closures capture by reference.
struct FunctionCaptures {
    /// Cell born at each birth site.
    open_cells: HashMap<CellOpen, CellId>,
    /// Cells active at each raw block entry, with the register each one backs.
    entry_cells: Box<[Vec<(u8, CellId)>]>,
    /// Registers whose cell each raw block demands at its end.
    block_hoists: Box<[RegSet]>,
    /// Registers whose cell is born with the function, before the entry block runs.
    entry_hoists: RegSet,
}

impl FunctionCaptures {
    /// Finds which cell backs each captured register at every block entry.
    ///
    /// Registers never affect each other's cells, so each register that some
    /// `CAPTURE` shares runs its own [`RegisterFlow`].
    fn analyze(
        slots: u8,
        cfg: &ControlFlowGraph<RawBlock<'_>>,
        cells: &mut Arena<Cell>,
    ) -> Result<Self> {
        let mut captures = Self {
            open_cells: HashMap::default(),
            entry_cells: vec![Vec::new(); cfg.len()].into_boxed_slice(),
            block_hoists: vec![RegSet::new(); cfg.len()].into_boxed_slice(),
            entry_hoists: RegSet::new(),
        };

        let captured: RegSet = cfg
            .items()
            .flat_map(|raw| raw.instrs.iter())
            .filter_map(|decoded| match decoded.instr {
                il::Instr::Capture {
                    capture_type: CAPTURE_REF,
                    reg,
                } => Some(reg),
                _ => None,
            })
            .collect();
        if captured.is_empty() {
            return Ok(captures);
        }

        for reg in &captured {
            let mut flow = RegisterFlow::new(reg, slots, cfg);
            let (entries, births) = flow.solve()?;

            // Allocation does not make a cell active. The lifter activates each
            // cell when it reaches the cell's birth.
            for birth in births {
                let cell = cells.alloc(Cell {
                    origin: CellOrigin::CapturedRegister(reg),
                });
                captures.open_cells.insert(birth, cell);
            }
            for (block, entry) in entries.into_iter().enumerate() {
                if let Some(site) = entry {
                    captures.entry_cells[block].push((reg, captures.cell(site)?));
                }
            }
            for block in flow.hoists.iter() {
                captures.block_hoists[block].insert(reg);
            }
            if flow.entry_hoist {
                captures.entry_hoists.insert(reg);
            }
        }

        Ok(captures)
    }

    /// Returns the cell born at one site.
    fn cell(&self, site: CellOpen) -> Result<CellId> {
        self.open_cells
            .get(&site)
            .copied()
            .with_context(|| format!("no cell is born at {site:?}"))
    }
}

/// A capture related event.
#[derive(Debug, Clone, Copy)]
enum CellEvent {
    /// A reference capture or a hoist. It gives birth to a cell when the
    /// register has none, and shares the register's cell otherwise.
    Demand(CellOpen),
    /// A `CLOSEUPVALS` that covers the register.
    Close,
    /// A write to the register.
    Write,
}

/// Where a captured register lives at one point of the function.
///
/// The states are ordered from [`CellState::Ended`] up to
/// [`CellState::Celled`]. Paths meet at their lowest state. One ended path
/// ends the register, and one path without a cell leaves it plain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CellState {
    /// Some path reaches the point from a `CLOSEUPVALS` with no write or
    /// demand after it. The local that owned the cell has ended there, so
    /// the point needs no cell.
    Ended,
    /// The register is a plain value on some path.
    Plain,
    /// The register is in a cell on every path.
    Celled,
}

impl CellState {
    /// Returns the state after one event.
    const fn after(self, event: CellEvent) -> Self {
        match (event, self) {
            (CellEvent::Demand(_), _) => Self::Celled,
            (CellEvent::Close, _) => Self::Ended,
            (CellEvent::Write, Self::Ended) => Self::Plain,
            (CellEvent::Write, state) => state,
        }
    }
}

/// The cell analysis of one register that closures capture by reference.
///
/// A demand is a reference `CAPTURE` or a hoist. Both need the register in a
/// cell. A demand that finds the register without a cell gives birth to a new
/// cell. A demand that finds a cell already there shares it.
///
/// The lifter has to know, at every block entry, whether the register is in a
/// cell and in which one. Three steps answer that. The first and the last are
/// forward dataflow problems with a finite lattice and monotone transfer
/// functions, so each one reaches its fixed point:
///
/// 1. State. The [`CellState`] at the start and the end of every block.
/// 2. Births. A demand that finds the register outside [`CellState::Celled`]
///    gives birth to a new cell. This is a single scan with the states.
/// 3. Reaching births. This is reaching definitions, where the definitions
///    are the births. It names the cell at every celled point.
///
/// A cell has one birth, and the birth must dominate every place the cell is
/// used. A join breaks this when only some of its inputs are celled, or when
/// two different births reach it. Such a join gets a hoist at the end of its
/// immediate dominator, and the analysis runs again. Every join is repaired
/// at most once, so this ends too.
struct RegisterFlow<'a, 'c> {
    /// The captured register.
    reg: u8,
    /// Graph of the function's raw blocks.
    cfg: &'a ControlFlowGraph<RawBlock<'c>>,
    /// Events of each block body, in order.
    events: Box<[Vec<CellEvent>]>,
    /// Blocks that demand the register's cell at their end.
    hoists: IndexSet<usize>,
    /// Whether the register's cell is born with the function.
    entry_hoist: bool,
}

impl<'a, 'c> RegisterFlow<'a, 'c> {
    /// Collects the events of every block for one register.
    fn new(reg: u8, slots: u8, cfg: &'a ControlFlowGraph<RawBlock<'c>>) -> Self {
        let events = cfg
            .nodes()
            .map(|block| {
                cfg[block]
                    .instrs
                    .iter()
                    .enumerate()
                    .filter_map(|(instr, decoded)| match decoded.instr {
                        il::Instr::Capture {
                            capture_type: CAPTURE_REF,
                            reg: captured,
                        } if captured == reg => {
                            Some(CellEvent::Demand(CellOpen::Capture { block, instr }))
                        }
                        il::Instr::CloseUpvals { reg: from } if from <= reg => {
                            Some(CellEvent::Close)
                        }
                        other => other
                            .written_registers(slots)
                            .contains(&reg)
                            .then_some(CellEvent::Write),
                    })
                    .collect()
            })
            .collect();
        Self {
            reg,
            cfg,
            events,
            hoists: IndexSet::new(),
            entry_hoist: false,
        }
    }

    /// Returns the events of one block, including its hoist and the writes
    /// of its exit.
    fn block_events(&self, block: usize) -> impl Iterator<Item = CellEvent> + '_ {
        let hoist = self
            .hoists
            .contains(block)
            .then_some(CellEvent::Demand(CellOpen::Hoisted {
                block,
                reg: self.reg,
            }));
        let exit_write = self.cfg[block]
            .exit_writes
            .contains(&self.reg)
            .then_some(CellEvent::Write);
        self.events[block]
            .iter()
            .copied()
            .chain(hoist)
            .chain(exit_write)
    }

    /// Finds the cell at every block entry and every site that gives birth to a cell.
    fn solve(&mut self) -> Result<(Vec<Option<CellOpen>>, Vec<CellOpen>)> {
        let mut repaired = HashSet::default();
        loop {
            let (entries, births, conflicts) = self.analyze()?;
            if conflicts.is_empty() {
                return Ok((entries, births));
            }

            for join in conflicts {
                ensure!(
                    repaired.insert(join),
                    "captured R{} still disagrees at bb{join} after hoisting its cell",
                    self.reg
                );

                // Only the entry block has no immediate dominator.
                match self.cfg.idoms().idom(join) {
                    Some(dominator) => _ = self.hoists.insert(dominator),
                    None => self.entry_hoist = true,
                }
            }
        }
    }

    /// Runs the three steps once with the current hoists.
    ///
    /// Returns the birth of the cell at each block entry, the births in
    /// reverse post order, and the joins that break the single birth rule.
    #[allow(clippy::type_complexity)]
    fn analyze(&self) -> Result<(Vec<Option<CellOpen>>, Vec<CellOpen>, Vec<usize>)> {
        // 1. State. Where the register lives at the start and the end of
        //    each block.
        let entry_state = if self.entry_hoist {
            CellState::Celled
        } else {
            CellState::Plain
        };
        let (state_in, state_out) =
            self.forward(CellState::Celled, entry_state, Ord::min, CellState::after);

        // 2. Births. The demands that find the register without a cell.
        let entry_demand = CellOpen::Entry { reg: self.reg };
        let mut opens = Vec::new();
        if self.entry_hoist {
            opens.push(entry_demand);
        }
        for &block in self.cfg.rpo() {
            let mut state = state_in[block];
            for event in self.block_events(block) {
                if let CellEvent::Demand(site) = event
                    && state != CellState::Celled
                {
                    opens.push(site);
                }
                state = state.after(event);
            }
        }

        // 3. Reaching births. Which births reach the start and the end of
        //    each block. This is a may problem.
        let mut initial: SmallVec<[_; 2]> = SmallVec::new();
        if self.entry_hoist {
            initial.push(entry_demand);
        }
        let (cells_in, cells_out) = self.forward(
            SmallVec::new(),
            initial,
            |mut a, b| {
                for site in b {
                    if !a.contains(&site) {
                        a.push(site);
                    }
                }
                a
            },
            |reaching, event| match event {
                CellEvent::Demand(site) if opens.contains(&site) => smallvec![site],
                _ => reaching,
            },
        );

        let mut conflicts = Vec::new();
        for &block in self.cfg.rpo() {
            if state_in[block] == CellState::Ended {
                continue;
            }
            let function_entry = (block == self.cfg.entry())
                .then(|| (self.entry_hoist, self.entry_hoist.then_some(entry_demand)));
            let inputs = function_entry
                .into_iter()
                .chain(self.cfg.predecessors(block).map(|predecessor| {
                    let birth = match cells_out[predecessor].as_slice() {
                        [site] => Some(*site),
                        _ => None,
                    };
                    (state_out[predecessor] == CellState::Celled, birth)
                }));

            // A block conflicts when only some inputs are celled, or when the
            // celled inputs bring different births.
            //
            // An input that more than one birth reaches lies after a join
            // that already conflicts, so it only counts for being celled.
            let mut any_celled = false;
            let mut all_celled = true;
            let mut incoming_births = SmallVec::<[CellOpen; 2]>::new();
            for (celled, birth) in inputs {
                any_celled |= celled;
                all_celled &= celled;
                if let Some(site) = birth.filter(|_| celled)
                    && !incoming_births.contains(&site)
                {
                    incoming_births.push(site);
                }
            }
            if any_celled && (!all_celled || incoming_births.len() > 1) {
                conflicts.push(block);
            }
        }
        if !conflicts.is_empty() {
            return Ok((Vec::new(), Vec::new(), conflicts));
        }

        // Without conflicts, exactly one birth reaches each celled entry.
        let entries = self
            .cfg
            .nodes()
            .map(|block| {
                if state_in[block] != CellState::Celled {
                    return Ok(None);
                }
                let [site] = cells_in[block].as_slice() else {
                    bail!("captured R{} has no single cell at bb{block}", self.reg);
                };
                Ok(Some(*site))
            })
            .collect::<Result<_>>()?;
        Ok((entries, opens, conflicts))
    }

    /// Solves one forward dataflow problem to its fixed point.
    ///
    /// Every block exit starts at `initial`, which must be the identity of
    /// `meet`. The function entry feeds `entry` into the entry block. `step`
    /// applies one event.
    ///
    /// Returns the value at every block entry and every block exit.
    fn forward<T: Clone + PartialEq>(
        &self,
        initial: T,
        entry: T,
        meet: impl Fn(T, T) -> T,
        step: impl Fn(T, CellEvent) -> T,
    ) -> (Vec<T>, Vec<T>) {
        let mut ins = vec![initial.clone(); self.cfg.len()];
        let mut outs = vec![initial.clone(); self.cfg.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for &block in self.cfg.rpo() {
                let function_entry = (block == self.cfg.entry()).then(|| entry.clone());
                let merged = function_entry
                    .into_iter()
                    .chain(
                        self.cfg
                            .predecessors(block)
                            .map(|predecessor| outs[predecessor].clone()),
                    )
                    .fold(initial.clone(), &meet);
                ins[block] = merged.clone();
                let out = self.block_events(block).fold(merged, &step);
                if outs[block] != out {
                    outs[block] = out;
                    changed = true;
                }
            }
        }
        (ins, outs)
    }
}

/// Mutable state for lifting one function directly into flat IR.
struct FunctionLifter<'c> {
    /// Proto currently being lifted.
    proto: &'c Proto,
    /// Chunk that owns constants and child protos.
    chunk: &'c Chunk,
    /// A control flow graph over the raw blocks.
    graph: ControlFlowGraph<RawBlock<'c>>,
    /// Mutable cells owned by the function.
    cells: Arena<Cell>,
    /// Cell for each declared upvalue.
    upvalues: Vec<CellId>,
    /// Function-wide reference capture facts.
    captures: FunctionCaptures,
}

impl<'c> FunctionLifter<'c> {
    /// Creates lifting state for one already analyzed raw function.
    fn new(
        proto: &'c Proto,
        chunk: &'c Chunk,
        graph: ControlFlowGraph<RawBlock<'c>>,
    ) -> Result<Self> {
        let mut cells = Arena::new();
        let upvalues = (0..proto.num_upvals)
            .map(|index| {
                cells.alloc(Cell {
                    origin: CellOrigin::Upvalue(index),
                })
            })
            .collect();
        let captures = FunctionCaptures::analyze(proto.max_stack_size, &graph, &mut cells)?;

        Ok(Self {
            proto,
            chunk,
            graph,
            cells,
            upvalues,
            captures,
        })
    }

    /// Returns the cell of one declared upvalue.
    fn upvalue(&self, index: u8) -> Result<CellId> {
        self.upvalues
            .get(index as usize)
            .copied()
            .with_context(|| format!("invalid upvalue {index}"))
    }

    /// Resolves one string of the chunk.
    fn string(&self, id: StringId) -> Result<ByteString> {
        self.chunk
            .get_string(id)
            .with_context(|| format!("invalid string id {id:?}"))
    }

    /// Returns the cells born with the function, each holding its parameter.
    fn param_cells(
        &self,
        params: &[ValueId],
        bindings: &mut [DebugBinding],
    ) -> Result<Vec<ParamCell>> {
        self.captures
            .entry_hoists
            .iter()
            .map(|reg| {
                // A register that is live into the entry block is defined before the
                // first instruction, which only a parameter is.
                let param = *params.get(reg as usize).with_context(|| {
                    format!("captured R{reg} has a cell on entry but is not a parameter")
                })?;
                let cell = self.captures.cell(CellOpen::Entry { reg })?;
                if let Some(index) = self.proto.local_index_at(reg, 0) {
                    bindings[index].cells.push(cell);
                }
                Ok(ParamCell { cell, param })
            })
            .collect()
    }

    /// Lifts blocks, seals SSA, resolves aliases, and verifies the function.
    fn lift(self, type_info: ProtoTypeInfo) -> Result<Function> {
        let mut ssa = Ssa::new(&self.graph, self.proto.max_stack_size);
        let mut packs = Arena::new();
        let mut bindings = vec![DebugBinding::default(); self.proto.locals.len()];
        let mut close_loads = Vec::new();

        let params: Vec<_> = (0..self.proto.num_params)
            .map(|reg| {
                let value = ssa.alloc();
                ssa.write_entry(reg, value);
                if let Some(index) = self.proto.local_index_at(reg, 0) {
                    bindings[index].values.push(value);
                }
                value
            })
            .collect();
        let param_cells = self.param_cells(&params, &mut bindings)?;

        let mut blocks = vec![None; self.graph.len()];
        for &block_index in self.graph.rpo() {
            let lifter = BlockLifter::new(
                &self,
                &mut ssa,
                &mut packs,
                &mut bindings,
                &mut close_loads,
                block_index,
            );
            blocks[block_index] = Some(lifter.lift()?);
        }

        let mut cfg = ControlFlowGraph::from_nodes_and_exits(blocks.into_iter().map(|block| {
            let block = block.expect("every raw block is reachable");
            let targets = block.exit.targets();
            (block, targets)
        }));

        let (values, aliases, phis) = ssa.finish();
        let entry = bind_phis(&mut cfg, phis);

        let read = resolve_aliases(&mut cfg, &values, &aliases);

        // Closing a cell loads its value back into the register, which is dead
        // when the register is never read again, as at the end of a scope.
        let mut dead_loads = ArenaSet::new(&values);
        dead_loads.extend(
            close_loads
                .into_iter()
                .filter(|value| !read.contains(*value)),
        );
        for block in cfg.items_mut() {
            block.instrs.retain(|instr| {
                !matches!(instr, ir::Instr::LoadCell { out, .. } if dead_loads.contains(*out))
            });
        }

        cfg = fold_select_diamonds(cfg);

        for binding in &mut bindings {
            for value in &mut binding.values {
                *value = resolve_alias(*value, &aliases);
            }
            binding.values.retain(|value| !dead_loads.contains(*value));
            binding.values.sort_unstable_by_key(|value| value.index());
            binding.values.dedup();
            binding.cells.sort_unstable_by_key(|cell| cell.index());
            binding.cells.dedup();
        }

        let function = Function {
            id: self.proto.id,
            debug: resolve_debug(self.proto, self.chunk)?,
            type_info,
            bindings,
            params,
            entry,
            param_cells,
            is_vararg: self.proto.is_vararg,
            upvalues: self.upvalues,
            values,
            packs,
            cells: self.cells,
            cfg,
        };

        #[cfg(debug_assertions)]
        function.verify()?;

        Ok(function)
    }
}

/// Mutable state for lifting one complete basic block.
struct BlockLifter<'l, 'c, 'g> {
    /// Function-wide lifting state.
    function: &'l FunctionLifter<'c>,
    /// Function SSA state.
    ssa: &'l mut Ssa<'g, ControlFlowGraph<RawBlock<'c>>>,
    /// Function pack arena.
    packs: &'l mut Arena<Pack>,
    /// FIR identities associated with source debug locals.
    bindings: &'l mut [DebugBinding],
    /// Values loaded back into registers when their cells are closed.
    close_loads: &'l mut Vec<ValueId>,

    /// Block currently being lifted.
    block: usize,
    /// Current instruction cursor relative to [`instr_range`].
    cursor: usize,

    /// Flat instructions emitted for this block.
    emitted: Vec<ir::Instr>,
    /// Pack available to an immediate variadic consumer.
    pending: Option<PendingValues>,
    /// Register values projected only when they are read.
    deferred: Box<[Option<DeferredValue>]>,
    /// Active cell backing each register at the current instruction.
    active_cells: Box<[Option<CellId>]>,
}

impl<'l, 'c, 'g> BlockLifter<'l, 'c, 'g> {
    /// Creates a lifter for one raw bytecode block.
    fn new(
        function: &'l FunctionLifter<'c>,
        ssa: &'l mut Ssa<'g, ControlFlowGraph<RawBlock<'c>>>,
        packs: &'l mut Arena<Pack>,
        bindings: &'l mut [DebugBinding],
        close_loads: &'l mut Vec<ValueId>,
        block: usize,
    ) -> Self {
        let mut active_cells =
            vec![None; function.proto.max_stack_size as usize].into_boxed_slice();
        for &(reg, cell) in &function.captures.entry_cells[block] {
            active_cells[reg as usize] = Some(cell);
        }
        Self {
            function,
            ssa,
            packs,
            bindings,
            close_loads,
            block,
            cursor: 0,
            emitted: Vec::new(),
            pending: None,
            deferred: vec![None; function.proto.max_stack_size as usize].into_boxed_slice(),
            active_cells,
        }
    }

    /// Lifts the block body and its exit.
    fn lift(mut self) -> Result<Block> {
        while let Some(instr) = self.next() {
            self.flush_pending_before(instr);
            self.lift_instr(instr)?;
        }

        // Cells shared by paths that join later are demanded before the block's exit.
        for reg in &self.function.captures.block_hoists[self.block] {
            self.demand_cell(
                reg,
                CellOpen::Hoisted {
                    block: self.block,
                    reg,
                },
            )?;
        }

        self.ssa.mark_filled(self.block);

        let (exit, outputs) = self.lift_exit()?;

        Ok(Block {
            // Block params will be filled by bind_phis()
            params: Vec::new(),
            outputs,
            instrs: self.emitted,
            exit,
        })
    }

    /// Returns the instructions for the current block.
    fn instrs(&self) -> &[DecodedInstr] {
        &self.function.graph[self.block].instrs
    }

    /// Returns the instruction at a given position.
    fn instr_at(&self, pos: usize) -> Option<DecodedInstr> {
        self.instrs().get(pos).copied()
    }

    /// Returns the next bytecode instruction and advances the cursor.
    fn next(&mut self) -> Option<il::Instr> {
        let instr = self.instr_at(self.cursor)?.instr;
        self.cursor += 1;
        Some(instr)
    }

    /// Returns the next bytecode instruction without advancing the cursor.
    fn peek(&self) -> Option<il::Instr> {
        Some(self.instr_at(self.cursor)?.instr)
    }

    /// Returns the program counter of the instruction that was just consumed.
    fn current_pc(&self) -> Option<u32> {
        let pos = self.cursor.checked_sub(1)?;
        match self.instr_at(pos) {
            Some(decoded) => Some(decoded.word_pc),
            None => self.function.graph[self.block].exit_pc,
        }
    }

    /// Allocates a immutable value identity.
    #[must_use]
    fn value(&mut self) -> ValueId {
        self.ssa.alloc()
    }

    /// Allocates a value pack identity.
    #[must_use]
    fn pack(&mut self) -> PackId {
        self.packs.alloc(Pack)
    }

    /// Emits a fixed value pack.
    #[must_use]
    fn fixed_pack(&mut self, head: Vec<ValueId>) -> PackId {
        let out = self.pack();
        self.emitted.push(ir::Instr::MakePack {
            out,
            head,
            tail: None,
        });
        out
    }

    /// Emits a pack with a fixed prefix and open tail.
    #[must_use]
    fn open_pack(&mut self, head: Vec<ValueId>, tail: PackId) -> PackId {
        let out = self.pack();
        self.emitted.push(ir::Instr::MakePack {
            out,
            head,
            tail: Some(tail),
        });
        out
    }

    /// Returns the active cell for a captured register.
    fn active_cell(&self, reg: u8) -> Option<CellId> {
        self.active_cells[reg as usize]
    }

    /// Projects a deferred register into its current storage.
    fn materialize_deferred(&mut self, reg: u8) -> Option<ValueId> {
        let deferred = self.deferred[reg as usize].take()?;
        let out = self.value();
        self.emitted.push(ir::Instr::Project {
            out,
            pack: deferred.pack,
            index: deferred.index,
        });
        self.write_reg(reg, out);
        Some(out)
    }

    /// Records all register values represented by an open pack.
    fn defer_pack(&mut self, base: u8, pack: PackId) {
        for reg in base..self.function.proto.max_stack_size {
            self.deferred[reg as usize] = Some(DeferredValue {
                pack,
                index: (reg - base) as usize,
            });
            if self.active_cell(reg).is_some() {
                self.materialize_deferred(reg);
            }
        }
    }

    /// Associates a read value with the declaration active at this instruction.
    fn record_debug_read(&mut self, reg: u8, value: ValueId) {
        if let Some(pc) = self.current_pc()
            && let Some(index) = self.function.proto.local_index_at(reg, pc)
        {
            self.bindings[index].values.push(value);
        }
    }

    /// Associates a written value with the declaration visible after this instruction.
    fn record_debug_write(&mut self, reg: u8, value: ValueId) {
        if let Some(pc) = self.current_pc()
            && let Some(index) = self.function.proto.local_index_after(reg, pc)
        {
            self.bindings[index].values.push(value);
        }
    }

    /// Associates a read cell with the declaration active at this instruction.
    fn record_debug_cell_read(&mut self, reg: u8, cell: CellId) {
        if let Some(pc) = self.current_pc()
            && let Some(index) = self.function.proto.local_index_at(reg, pc)
        {
            self.bindings[index].cells.push(cell);
        }
    }

    /// Associates a written cell with the declaration visible after this instruction.
    fn record_debug_cell_write(&mut self, reg: u8, cell: CellId) {
        if let Some(pc) = self.current_pc()
            && let Some(index) = self.function.proto.local_index_after(reg, pc)
        {
            self.bindings[index].cells.push(cell);
        }
    }

    /// Reads a register and emits a cell load when its storage is captured.
    fn read_reg(&mut self, reg: u8) -> ValueId {
        if let Some(value) = self.materialize_deferred(reg) {
            self.record_debug_read(reg, value);
            return value;
        }

        let value = match self.active_cell(reg) {
            Some(cell) => {
                self.record_debug_cell_read(reg, cell);
                let out = self.value();
                self.emitted.push(ir::Instr::LoadCell { out, cell });
                out
            }
            None => self.ssa.read_reg(self.block, reg),
        };
        self.record_debug_read(reg, value);
        value
    }

    /// Reads a register version from another block.
    fn read_reg_in(&mut self, block: usize, reg: u8) -> ValueId {
        let value = self.ssa.read_reg(block, reg);
        self.record_debug_read(reg, value);
        value
    }

    /// Reads a fixed register range in order.
    #[must_use]
    fn read_regs(&mut self, start: u8, count: u8) -> Vec<ValueId> {
        reg_range(start, count)
            .map(|reg| self.read_reg(reg))
            .collect()
    }

    /// Defines a register from an already emitted immutable value.
    fn write_reg(&mut self, reg: u8, value: ValueId) {
        self.deferred[reg as usize] = None;
        self.record_debug_write(reg, value);
        match self.active_cell(reg) {
            Some(cell) => {
                self.record_debug_cell_write(reg, cell);
                self.emitted.push(ir::Instr::StoreCell { cell, value });
            }
            None => self.ssa.write_reg(self.block, reg, value),
        }
    }

    /// Defines a register with a fresh copy identity.
    fn copy_reg(&mut self, reg: u8, value: ValueId) {
        let out = self.value();
        self.emitted.push(ir::Instr::Copy { out, value });
        self.write_reg(reg, out);
    }

    /// Projects fixed results from a pack into consecutive registers.
    fn write_pack(&mut self, start: u8, count: u8, pack: PackId) {
        for (index, reg) in reg_range(start, count).enumerate() {
            let out = self.value();
            self.emitted.push(ir::Instr::Project { out, pack, index });
            self.write_reg(reg, out);
        }
    }

    /// Emits one literal constant.
    #[must_use]
    fn constant(&mut self, value: ir::Constant) -> ValueId {
        let out = self.value();
        self.emitted.push(ir::Instr::Const { out, value });
        out
    }

    /// Emits a global read.
    #[must_use]
    fn global(&mut self, name: SmolStr) -> ValueId {
        let out = self.value();
        self.emitted.push(ir::Instr::GetGlobal { out, name });
        out
    }

    /// Emits a binary operation.
    #[must_use]
    fn binary(&mut self, lhs: ValueId, op: BinOp, rhs: ValueId) -> ValueId {
        let out = self.value();
        self.emitted.push(ir::Instr::Binary { out, lhs, op, rhs });
        out
    }

    /// Emits a string-keyed table read without changing the key bytes.
    #[must_use]
    fn string_access(&mut self, table: ValueId, key: ByteString) -> ValueId {
        let key = self.constant(ir::Constant::String(key));
        let out = self.value();
        self.emitted.push(ir::Instr::GetTable { out, table, key });
        out
    }

    /// Emits a string-keyed table write without changing the key bytes.
    fn string_store(&mut self, table: ValueId, key: ByteString, value: ValueId) {
        let key = self.constant(ir::Constant::String(key));
        self.emitted.push(ir::Instr::SetTable { table, key, value });
    }

    /// Returns the [`NeedsCell`] for the instruction that was just consumed.
    fn capture_site(&self) -> CellOpen {
        CellOpen::Capture {
            block: self.block,
            instr: self.cursor - 1,
        }
    }

    /// Makes the cell born at `site` the register's active cell without initializing it.
    fn activate_cell(&mut self, reg: u8, site: CellOpen) -> Result<CellId> {
        let cell = self.function.captures.cell(site)?;
        self.active_cells[reg as usize] = Some(cell);
        Ok(cell)
    }

    /// Returns the register's active cell. A register without one gets the
    /// cell born at `site`, initialized with the register's current value.
    fn demand_cell(&mut self, reg: u8, site: CellOpen) -> Result<CellId> {
        if let Some(cell) = self.active_cell(reg) {
            return Ok(cell);
        }

        let value = self.read_reg(reg);
        let cell = self.activate_cell(reg, site)?;
        self.record_debug_cell_read(reg, cell);
        self.emitted.push(ir::Instr::OpenCell { cell, value });
        Ok(cell)
    }

    /// Closes captured cells and moves their values back into registers.
    fn close_cells(&mut self, from_reg: u8) {
        for reg in from_reg..self.function.proto.max_stack_size {
            let Some(cell) = self.active_cell(reg) else {
                continue;
            };
            self.materialize_deferred(reg);
            let value = self.value();
            self.emitted.push(ir::Instr::LoadCell { out: value, cell });
            self.close_loads.push(value);
            self.record_debug_cell_read(reg, cell);
            self.record_debug_read(reg, value);
            self.ssa.write_reg(self.block, reg, value);
        }

        self.active_cells[from_reg as usize..].fill(None);
    }

    /// Flushes deferred values unless this instruction preserves or consumes them.
    fn flush_pending_before(&mut self, instr: il::Instr) {
        let Some(pending) = self.pending else {
            return;
        };

        let base = pending.base;
        let consumed = match instr {
            il::Instr::Call {
                func, arg_count, ..
            } if Count::from(arg_count).is_variadic() => base >= reg_add(func, 1),
            il::Instr::SetList {
                base: values,
                count,
                ..
            } if Count::from(count).is_variadic() => base >= values,
            // `lift_namecall` already checks that the CALL is there.
            il::Instr::NameCall { .. } | il::Instr::NameCallUData { .. } => matches!(
                self.peek(),
                Some(il::Instr::Call {
                    func, arg_count, ..
                }) if Count::from(arg_count).is_variadic() && base >= reg_add(func, 2)
            ),
            _ => false,
        };

        let preserves = match instr {
            il::Instr::FastCall1 { .. }
            | il::Instr::FastCall2 { .. }
            | il::Instr::FastCall2K { .. }
            | il::Instr::FastCall3 { .. }
            | il::Instr::FastCall { .. }
            | il::Instr::CloseUpvals { .. } => true,
            il::Instr::GetImport { dest, .. }
            | il::Instr::GetGlobal { dest, .. }
            | il::Instr::GetUpval { dest, .. }
            | il::Instr::Move { dest, .. } => dest < base,
            _ => false,
        };

        if !consumed && !preserves {
            self.pending = None;
        }
    }

    /// Takes a pending open pack and prefixes earlier fixed registers.
    fn take_variadic_from(&mut self, first: u8) -> Result<PackId> {
        let pending = self
            .pending
            .take()
            .context("variadic consumer without open values")?;
        ensure!(
            pending.base >= first,
            "open values start before variadic consumer base"
        );

        let head = self.read_regs(first, pending.base - first);
        Ok(if head.is_empty() {
            pending.pack
        } else {
            self.open_pack(head, pending.pack)
        })
    }

    /// Resolves one byte-string constant.
    fn const_string(&self, id: ConstId) -> Result<ByteString> {
        let constant = self
            .function
            .proto
            .get_constant(id)
            .with_context(|| format!("missing constant at {id:?}"))?;
        let il::Constant::String(string) = constant else {
            bail!("expected string constant at {id:?}, got {constant:?}");
        };
        self.function.string(*string)
    }

    /// Resolves one UTF-8 name constant.
    fn const_name(&self, id: ConstId) -> Result<SmolStr> {
        let string = self.const_string(id)?;
        string
            .as_utf8()
            .map(ToSmolStr::to_smolstr)
            .with_context(|| format!("string constant {id:?} is not valid UTF-8"))
    }

    /// Emits a numeric constant required by an arithmetic opcode.
    fn emit_const_number(&mut self, id: ConstId) -> Result<ValueId> {
        let value = match self.function.proto.get_constant(id) {
            Some(il::Constant::Number(value)) => *value,
            _ => bail!("arithmetic constant {id:?} is not a number"),
        };
        Ok(self.constant(ir::Constant::Number(value)))
    }

    /// Emits one proto constant and all instructions needed to construct it.
    fn emit_constant(&mut self, id: ConstId) -> Result<ValueId> {
        let constant = self
            .function
            .proto
            .get_constant(id)
            .with_context(|| format!("missing constant at {id:?}"))?;

        Ok(match constant {
            il::Constant::Nil => self.constant(ir::Constant::Nil),
            il::Constant::Boolean(value) => self.constant(ir::Constant::Bool(*value)),
            il::Constant::Number(value) => self.constant(ir::Constant::Number(*value)),
            il::Constant::Integer(value) => self.constant(ir::Constant::Integer(*value)),
            il::Constant::String(string) => {
                let value = self.function.string(*string)?;
                self.constant(ir::Constant::String(value))
            }
            il::Constant::Import(path) => self.emit_import(*path)?,
            il::Constant::Table => {
                let out = self.value();
                self.emitted.push(ir::Instr::NewTable { out });
                out
            }
            il::Constant::TableWithConstants(entries) => {
                let table = self.value();
                self.emitted.push(ir::Instr::NewTable { out: table });
                for (key, value) in entries {
                    let Some(value) = value else {
                        continue;
                    };
                    let key = self.emit_constant(*key)?;
                    let value = self.emit_constant(*value)?;
                    self.emitted.push(ir::Instr::SetTable { table, key, value });
                }
                table
            }
            il::Constant::Vector { x, y, z, w } => {
                let vector = self.global("vector".into());
                let key = self.constant(ir::Constant::String(ByteString::from("create")));
                let function = self.value();
                self.emitted.push(ir::Instr::GetTable {
                    out: function,
                    table: vector,
                    key,
                });

                let args = [x, y, z, w]
                    .into_iter()
                    .map(|value| self.constant(ir::Constant::Number(*value as f64)))
                    .collect();
                let args = self.fixed_pack(args);
                let results = self.pack();
                self.emitted.push(ir::Instr::Call {
                    out: results,
                    function,
                    args,
                });

                let out = self.value();
                self.emitted.push(ir::Instr::Project {
                    out,
                    pack: results,
                    index: 0,
                });
                out
            }
            il::Constant::Closure(_) => bail!("closure constant requires DUPCLOSURE"),
        })
    }

    /// Emits a packed import path as a global followed by table reads.
    fn emit_import(&mut self, path: ImportPath) -> Result<ValueId> {
        let mut names = Vec::new();
        for id in path.const_ids()? {
            names.push(self.const_string(id)?);
        }

        let mut names = names.into_iter();
        let first = names.next().context("import path is empty")?;
        let first = first
            .as_utf8()
            .context("first import path component is not valid UTF-8")?
            .to_smolstr();

        let mut value = self.global(first);
        for field in names {
            value = self.string_access(value, field);
        }
        Ok(value)
    }

    /// Emits one ordinary call instruction.
    fn lift_call(&mut self, function_reg: u8, arg_count: u8, result_count: u8) -> Result<()> {
        let first_arg = reg_add(function_reg, 1);
        let args = match Count::from(arg_count) {
            Count::Number(count) => {
                let values = self.read_regs(first_arg, count);
                self.fixed_pack(values)
            }
            Count::Variadic => self.take_variadic_from(first_arg)?,
        };

        let function = self.read_reg(function_reg);
        let results = self.pack();
        self.emitted.push(ir::Instr::Call {
            out: results,
            function,
            args,
        });

        self.handle_call_results(function_reg, result_count, results)
    }

    /// Emits a method call and consumes its following CALL instruction.
    fn lift_namecall(&mut self, dest: u8, object: u8, method: u32) -> Result<()> {
        let namecall_pc = self.current_pc();
        let Some(il::Instr::Call {
            func,
            arg_count,
            ret_count,
        }) = self.next()
        else {
            bail!(
                "malformed bytecode: NAMECALL at {:?} is not followed by CALL",
                namecall_pc
            );
        };

        ensure!(
            func == dest,
            "NAMECALL destination does not match CALL function"
        );

        let first_arg = reg_add(func, 2);
        let args = match Count::from(arg_count) {
            Count::Number(count) if count > 1 => {
                let values = self.read_regs(first_arg, count - 1);
                self.fixed_pack(values)
            }
            Count::Variadic => self.take_variadic_from(first_arg)?,
            Count::Number(_) => self.fixed_pack(Vec::new()),
        };

        let object = self.read_reg(object);
        let method = self.const_name(ConstId(method))?;
        let results = self.pack();
        self.emitted.push(ir::Instr::MethodCall {
            out: results,
            object,
            method,
            args,
        });

        self.handle_call_results(func, ret_count, results)
    }

    /// Writes fixed call results or records open call results.
    fn handle_call_results(&mut self, dest: u8, count: u8, pack: PackId) -> Result<()> {
        match Count::from(count) {
            Count::Number(count) => self.write_pack(dest, count, pack),
            Count::Variadic => {
                self.defer_pack(dest, pack);
                self.pending = Some(PendingValues { base: dest, pack });
            }
        }
        Ok(())
    }

    /// Emits one closure and consumes its capture instructions.
    fn lift_closure(&mut self, dest: u8, proto: ProtoId) -> Result<()> {
        let capture_count = self
            .function
            .chunk
            .get_proto(proto)
            .with_context(|| format!("missing child proto {proto:?}"))?
            .num_upvals;

        let out = self.value();
        let (captures, recursive_cell) = self.consume_captures(capture_count, dest, out)?;
        self.emitted.push(ir::Instr::Closure {
            out,
            proto,
            captures,
        });
        if let Some(cell) = recursive_cell {
            self.deferred[dest as usize] = None;
            self.emitted.push(ir::Instr::OpenCell { cell, value: out });
        } else {
            self.write_reg(dest, out);
        }

        Ok(())
    }

    /// Consumes the CAPTURE instructions following a closure opcode.
    fn consume_captures(
        &mut self,
        count: u8,
        closure_reg: u8,
        closure: ValueId,
    ) -> Result<(Vec<Capture>, Option<CellId>)> {
        let mut captures = Vec::with_capacity(count as usize);
        let mut recursive_cell = None;
        for capture_index in 0..count {
            let Some(il::Instr::Capture { capture_type, reg }) = self.next() else {
                bail!("malformed bytecode: missing CAPTURE #{capture_index}");
            };

            let capture = match capture_type {
                CAPTURE_VAL if reg == closure_reg => Capture::Copy(closure),
                CAPTURE_VAL => Capture::Copy(self.read_reg(reg)),
                CAPTURE_REF if reg == closure_reg && self.active_cell(reg).is_none() => {
                    let cell = self.activate_cell(reg, self.capture_site())?;
                    recursive_cell = Some(cell);
                    Capture::Share(cell)
                }
                CAPTURE_REF => Capture::Share(self.demand_cell(reg, self.capture_site())?),
                CAPTURE_UPVAL => Capture::Share(self.function.upvalue(reg)?),
                _ => bail!("unknown capture type {capture_type}"),
            };
            captures.push(capture);
        }
        Ok((captures, recursive_cell))
    }

    /// Emits SETLIST with a fixed or open value pack.
    fn lift_setlist(&mut self, table: u8, base: u8, count: u8, index: u32) -> Result<()> {
        let values = match Count::from(count) {
            Count::Number(count) => {
                let values = self.read_regs(base, count);
                self.fixed_pack(values)
            }
            Count::Variadic => self.take_variadic_from(base)?,
        };

        let table = self.read_reg(table);
        self.emitted.push(ir::Instr::SetList {
            table,
            index,
            values,
        });

        Ok(())
    }

    /// Lifts one bytecode instruction into explicit flat instructions.
    fn lift_instr(&mut self, instr: il::Instr) -> Result<()> {
        match instr {
            il::Instr::Nop => {}
            il::Instr::LoadNil { reg } => {
                let value = self.constant(ir::Constant::Nil);
                self.write_reg(reg, value);
            }
            il::Instr::LoadB { reg, value, .. } => {
                let value = self.constant(ir::Constant::Bool(value));
                self.write_reg(reg, value);
            }
            il::Instr::LoadN { reg, value } => {
                let value = self.constant(ir::Constant::Number(value as f64));
                self.write_reg(reg, value);
            }
            il::Instr::LoadK { reg, index } => {
                let value = self.emit_constant(ConstId(index as u32))?;
                self.write_reg(reg, value);
            }
            il::Instr::LoadKX { reg, index } => {
                let value = self.emit_constant(ConstId(index))?;
                self.write_reg(reg, value);
            }
            il::Instr::Move { dest, src } => {
                let value = self.read_reg(src);
                self.copy_reg(dest, value);
            }
            il::Instr::GetGlobal { dest, key, .. } => {
                let name = self.const_name(ConstId(key))?;
                let value = self.global(name);
                self.write_reg(dest, value);
            }
            il::Instr::SetGlobal { src, key, .. } => {
                let name = self.const_name(ConstId(key))?;
                let value = self.read_reg(src);
                self.emitted.push(ir::Instr::SetGlobal { name, value });
            }
            il::Instr::GetUpval { dest, upval } => {
                let cell = self.function.upvalue(upval)?;
                let out = self.value();
                self.emitted.push(ir::Instr::LoadCell { out, cell });
                self.write_reg(dest, out);
            }
            il::Instr::SetUpval { src, upval } => {
                let cell = self.function.upvalue(upval)?;
                let value = self.read_reg(src);
                self.emitted.push(ir::Instr::StoreCell { cell, value });
            }
            il::Instr::GetImport { dest, path, .. } => {
                let value = self.emit_import(ImportPath(path))?;
                self.write_reg(dest, value);
            }
            il::Instr::NameCall {
                dest,
                object,
                method,
                ..
            } => self.lift_namecall(dest, object, method)?,
            il::Instr::NameCallUData {
                dest,
                object,
                method,
                ..
            } => self.lift_namecall(dest, object, method as u32)?,
            il::Instr::Call {
                func,
                arg_count,
                ret_count,
            } => self.lift_call(func, arg_count, ret_count)?,
            il::Instr::GetTableKS {
                dest, table, key, ..
            } => {
                let table = self.read_reg(table);
                let key = self.const_string(ConstId(key))?;
                let value = self.string_access(table, key);
                self.write_reg(dest, value);
            }
            il::Instr::GetUDataKS {
                dest,
                userdata,
                key,
                ..
            } => {
                let table = self.read_reg(userdata);
                let key = self.const_string(ConstId(key as u32))?;
                let value = self.string_access(table, key);
                self.write_reg(dest, value);
            }
            il::Instr::GetTable { dest, table, key } => {
                let table = self.read_reg(table);
                let key = self.read_reg(key);
                let out = self.value();
                self.emitted.push(ir::Instr::GetTable { out, table, key });
                self.write_reg(dest, out);
            }
            il::Instr::GetTableN { dest, table, index } => {
                let table = self.read_reg(table);
                let key = self.constant(ir::Constant::Number(index as f64));
                let out = self.value();
                self.emitted.push(ir::Instr::GetTable { out, table, key });
                self.write_reg(dest, out);
            }
            il::Instr::SetTableKS {
                src, table, key, ..
            } => {
                let table = self.read_reg(table);
                let value = self.read_reg(src);
                let key = self.const_string(ConstId(key))?;
                self.string_store(table, key, value);
            }
            il::Instr::SetUDataKS {
                src, userdata, key, ..
            } => {
                let table = self.read_reg(userdata);
                let value = self.read_reg(src);
                let key = self.const_string(ConstId(key as u32))?;
                self.string_store(table, key, value);
            }
            il::Instr::SetTableN { src, table, index } => {
                let table = self.read_reg(table);
                let value = self.read_reg(src);
                let key = self.constant(ir::Constant::Number(index as f64));
                self.emitted.push(ir::Instr::SetTable { table, key, value });
            }
            il::Instr::SetTable { src, table, key } => {
                let table = self.read_reg(table);
                let key = self.read_reg(key);
                let value = self.read_reg(src);
                self.emitted.push(ir::Instr::SetTable { table, key, value });
            }
            il::Instr::Add { dest, a, b }
            | il::Instr::Sub { dest, a, b }
            | il::Instr::Mul { dest, a, b }
            | il::Instr::Div { dest, a, b }
            | il::Instr::IDiv { dest, a, b }
            | il::Instr::Mod { dest, a, b }
            | il::Instr::Pow { dest, a, b }
            | il::Instr::And { dest, a, b }
            | il::Instr::Or { dest, a, b } => {
                let lhs = self.read_reg(a);
                let rhs = self.read_reg(b);
                let value = self.binary(lhs, binop_for_instr(instr), rhs);
                self.write_reg(dest, value);
            }
            il::Instr::AddK { dest, reg, k }
            | il::Instr::SubK { dest, reg, k }
            | il::Instr::MulK { dest, reg, k }
            | il::Instr::DivK { dest, reg, k }
            | il::Instr::IDivK { dest, reg, k }
            | il::Instr::ModK { dest, reg, k }
            | il::Instr::PowK { dest, reg, k } => {
                let lhs = self.read_reg(reg);
                let rhs = self.emit_const_number(ConstId(k as u32))?;
                let value = self.binary(lhs, binop_for_instr(instr), rhs);
                self.write_reg(dest, value);
            }
            il::Instr::SubRK { dest, k, reg } | il::Instr::DivRK { dest, k, reg } => {
                let lhs = self.emit_const_number(ConstId(k as u32))?;
                let rhs = self.read_reg(reg);
                let value = self.binary(lhs, binop_for_instr(instr), rhs);
                self.write_reg(dest, value);
            }
            il::Instr::AndK { dest, reg, k } | il::Instr::OrK { dest, reg, k } => {
                let lhs = self.read_reg(reg);
                let rhs = self.emit_constant(ConstId(k as u32))?;
                let value = self.binary(lhs, binop_for_instr(instr), rhs);
                self.write_reg(dest, value);
            }
            il::Instr::Concat { dest, a, b } => {
                ensure!(a < b, "concat must have at least two operands");
                let operands = (a..=b).map(|reg| self.read_reg(reg)).collect();
                let out = self.value();
                self.emitted.push(ir::Instr::Concat { out, operands });
                self.write_reg(dest, out);
            }
            il::Instr::Not { dest, reg }
            | il::Instr::Minus { dest, reg }
            | il::Instr::Length { dest, reg } => {
                let value = self.read_reg(reg);
                let out = self.value();
                self.emitted.push(ir::Instr::Unary {
                    out,
                    op: unop_for_instr(instr),
                    value,
                });
                self.write_reg(dest, out);
            }
            il::Instr::NewTable { dest, .. } => {
                let out = self.value();
                self.emitted.push(ir::Instr::NewTable { out });
                self.write_reg(dest, out);
            }
            il::Instr::DupTable { dest, k } => {
                let value = self.emit_constant(ConstId(k as u32))?;
                self.write_reg(dest, value);
            }
            il::Instr::SetList {
                table,
                base,
                count,
                index,
            } => self.lift_setlist(table, base, count, index)?,
            il::Instr::NewClosure { dest, proto } => {
                let proto = self
                    .function
                    .proto
                    .get_child_proto(ChildProtoId(proto))
                    .with_context(|| format!("missing child proto {proto}"))?;
                self.lift_closure(dest, proto)?;
            }
            il::Instr::DupClosure { dest, k } => {
                let proto = match self.function.proto.get_constant(ConstId(k as u32)) {
                    Some(il::Constant::Closure(proto)) => *proto,
                    _ => bail!("DUPCLOSURE constant {k} is not a closure"),
                };
                self.lift_closure(dest, proto)?;
            }
            il::Instr::CloseUpvals { reg } => self.close_cells(reg),
            il::Instr::GetVarArgs { dest, count } => {
                let pack = self.pack();
                self.emitted.push(ir::Instr::VarArgs { out: pack });

                match Count::from(count) {
                    Count::Number(count) => self.write_pack(dest, count, pack),
                    Count::Variadic => {
                        self.defer_pack(dest, pack);
                        self.pending = Some(PendingValues { base: dest, pack });
                    }
                }
            }
            il::Instr::FastCall1 { .. }
            | il::Instr::FastCall2 { .. }
            | il::Instr::FastCall2K { .. }
            | il::Instr::FastCall3 { .. }
            | il::Instr::FastCall { .. }
            | il::Instr::PrepVarArgs { .. }
            | il::Instr::Break
            | il::Instr::Coverage
            | il::Instr::NativeCall => { /* not relevant to the lifter */ }
            il::Instr::Jump { .. }
            | il::Instr::JumpBack { .. }
            | il::Instr::JumpIf { .. }
            | il::Instr::JumpIfNot { .. }
            | il::Instr::JumpX { .. }
            | il::Instr::JumpIfEq { .. }
            | il::Instr::JumpIfLe { .. }
            | il::Instr::JumpIfLt { .. }
            | il::Instr::JumpIfNotEq { .. }
            | il::Instr::JumpIfNotLe { .. }
            | il::Instr::JumpIfNotLt { .. }
            | il::Instr::JumpXEqKNil { .. }
            | il::Instr::JumpXEqKB { .. }
            | il::Instr::JumpXEqKN { .. }
            | il::Instr::JumpXEqKS { .. }
            | il::Instr::FornPrep { .. }
            | il::Instr::ForgPrep { .. }
            | il::Instr::ForgPrepInext { .. }
            | il::Instr::ForgPrepNext { .. }
            | il::Instr::FornLoop { .. }
            | il::Instr::ForgLoop { .. }
            | il::Instr::Return { .. } => {
                bail!("{instr:?} remained in the raw block body")
            }
            il::Instr::Capture { .. } => {
                bail!("CAPTURE was not consumed by closure lifting")
            }
        }
        Ok(())
    }

    /// Lifts a [`RawBlockExit`] to a [`BlockExit`] after its body has been lifted.
    ///
    /// Returns a tuple of the lifted [`BlockExit`] and a vector of output values.
    fn lift_exit(&mut self) -> Result<(BlockExit, Vec<ValueId>)> {
        self.cursor = self.instrs().len() + 1;
        let raw = &self.function.graph[self.block];
        let mut outputs = Vec::new();
        let exit = match &raw.exit {
            RawBlockExit::Jump(target) => {
                self.apply_exit_writes(raw, &mut outputs);
                BlockExit::Jump(Edge::empty(*target))
            }
            RawBlockExit::Fallthrough(target) => {
                self.apply_exit_writes(raw, &mut outputs);
                BlockExit::Fallthrough(Edge::empty(*target))
            }
            RawBlockExit::CondJump {
                cond,
                then_block,
                else_block,
            } => {
                let condition = match cond {
                    Cond::Unary(reg) => self.read_reg(*reg),
                    Cond::Binary { lhs, op, rhs } => {
                        let lhs = self.read_reg(*lhs);
                        let rhs = match rhs {
                            CondRhs::Reg(reg) => self.read_reg(*reg),
                            CondRhs::Const(index) => self.emit_constant(ConstId(*index))?,
                            CondRhs::Nil => self.constant(ir::Constant::Nil),
                            CondRhs::Bool(value) => self.constant(ir::Constant::Bool(*value)),
                        };
                        self.binary(lhs, *op, rhs)
                    }
                };
                self.apply_exit_writes(raw, &mut outputs);
                BlockExit::Branch {
                    condition,
                    then_edge: Edge::empty(*then_block),
                    else_edge: Edge::empty(*else_block),
                }
            }
            RawBlockExit::FornPrep {
                base,
                body_block,
                exit_block,
            } => {
                let start = self.read_reg(reg_add(*base, 2));
                let end = self.read_reg(*base);
                let step = self.read_reg(reg_add(*base, 1));
                self.apply_exit_writes(raw, &mut outputs);
                let variable = self.read_reg_in(*body_block, reg_add(*base, 2));
                BlockExit::NumericFor {
                    body_edge: Edge::empty(*body_block),
                    exit_edge: Edge::empty(*exit_block),
                    variable,
                    start,
                    end,
                    step,
                }
            }
            RawBlockExit::FornLoop {
                body_block,
                exit_block,
                ..
            } => {
                self.apply_exit_writes(raw, &mut outputs);
                BlockExit::NumericForLoop {
                    body_edge: Edge::empty(*body_block),
                    exit_edge: Edge::empty(*exit_block),
                }
            }
            RawBlockExit::ForgPrep {
                base,
                body_block,
                exit_block,
            } => {
                let values = [
                    self.read_reg(*base),
                    self.read_reg(reg_add(*base, 1)),
                    self.read_reg(reg_add(*base, 2)),
                ];
                self.apply_exit_writes(raw, &mut outputs);
                let variables = raw
                    .exit_writes
                    .clone()
                    .map(|reg| self.read_reg_in(*body_block, reg))
                    .collect();
                BlockExit::GenericFor {
                    body_edge: Edge::empty(*body_block),
                    exit_edge: Edge::empty(*exit_block),
                    variables,
                    values,
                }
            }
            RawBlockExit::ForgLoop {
                base,
                body_block,
                exit_block,
                result_count,
            } => {
                self.apply_exit_writes(raw, &mut outputs);
                let variables = (0..*result_count)
                    .map(|index| {
                        let reg = reg_add(reg_add(*base, 3), index as u8);
                        self.read_reg_in(*body_block, reg)
                    })
                    .collect();
                BlockExit::GenericForLoop {
                    body_edge: Edge::empty(*body_block),
                    exit_edge: Edge::empty(*exit_block),
                    variables,
                }
            }
            RawBlockExit::Return { base, count } => match Count::from(*count) {
                Count::Number(count) => {
                    let values = self.read_regs(*base, count);
                    BlockExit::Return(self.fixed_pack(values))
                }
                Count::Variadic => {
                    let pack = self.take_variadic_from(*base)?;
                    BlockExit::Return(pack)
                }
            },
        };
        Ok((exit, outputs))
    }

    /// Applies register definitions produced by a bytecode block exit.
    fn apply_exit_writes(&mut self, raw: &RawBlock, outputs: &mut Vec<ValueId>) {
        for reg in raw.exit_writes.clone() {
            let value = self.value();
            self.write_reg(reg, value);
            outputs.push(value);
        }
    }
}

/// Returns the binary operator encoded by an arithmetic instruction.
const fn binop_for_instr(instr: il::Instr) -> BinOp {
    match instr {
        il::Instr::Add { .. } | il::Instr::AddK { .. } => BinOp::Add,
        il::Instr::Sub { .. } | il::Instr::SubK { .. } | il::Instr::SubRK { .. } => BinOp::Sub,
        il::Instr::Mul { .. } | il::Instr::MulK { .. } => BinOp::Mul,
        il::Instr::Div { .. } | il::Instr::DivK { .. } | il::Instr::DivRK { .. } => BinOp::Div,
        il::Instr::IDiv { .. } | il::Instr::IDivK { .. } => BinOp::IDiv,
        il::Instr::Mod { .. } | il::Instr::ModK { .. } => BinOp::Mod,
        il::Instr::Pow { .. } | il::Instr::PowK { .. } => BinOp::Pow,
        il::Instr::And { .. } | il::Instr::AndK { .. } => BinOp::And,
        il::Instr::Or { .. } | il::Instr::OrK { .. } => BinOp::Or,
        _ => panic!("instruction is not a binary operator"),
    }
}

/// Returns the unary operator encoded by an instruction.
const fn unop_for_instr(instr: il::Instr) -> UnOp {
    match instr {
        il::Instr::Not { .. } => UnOp::Not,
        il::Instr::Minus { .. } => UnOp::Minus,
        il::Instr::Length { .. } => UnOp::Length,
        _ => panic!("instruction is not a unary operator"),
    }
}

/// Resolves one value through the trivial-Phi alias map.
fn resolve_alias(mut value: ValueId, aliases: &IndexMap<ValueId, ValueId>) -> ValueId {
    while let Some(&alias) = aliases.get(value) {
        value = alias;
    }
    value
}

/// Adds each [`Phi`] to its block's params and passes its inputs along the
/// edges into that block.
///
/// Returns the function's entry edge, which carries the inputs that come from
/// the entry.
fn bind_phis(cfg: &mut ControlFlowGraph<Block>, phis: Vec<Phi>) -> Edge {
    let mut entry = Edge::empty(cfg.entry());

    for phi in phis {
        cfg[phi.block].params.push(phi.value);

        for input in phi.inputs {
            match input {
                Input::Predecessor(predecessor, value) => {
                    for edge in cfg[predecessor].exit.edges_mut() {
                        if edge.target == phi.block {
                            edge.params.push(value);
                        }
                    }
                }
                Input::Entry(value) => entry.params.push(value),
            }
        }
    }

    entry
}

/// Rewrites all block references to surviving SSA values.
///
/// Returns every value read by an instruction, a block exit, or an edge.
fn resolve_aliases(
    cfg: &mut ControlFlowGraph<Block>,
    values: &Arena<Value>,
    aliases: &IndexMap<ValueId, ValueId>,
) -> ArenaSet<Value> {
    let mut read = ArenaSet::new(values);
    for block in cfg.items_mut() {
        for instr in &mut block.instrs {
            resolve_instr(instr, aliases);
            read.extend(instr.used_values());
        }
        resolve_exit(&mut block.exit, aliases);
        read.extend(block.exit.used_values());
        for edge in block.exit.edges() {
            read.extend(edge.params.iter().copied());
        }
    }
    read
}

/// Rewrites the values an IR instruction reads.
fn resolve_instr(instr: &mut ir::Instr, aliases: &IndexMap<ValueId, ValueId>) {
    // Only phi values have aliases, so we don't need to resolve variables
    // defined by instructions.

    let resolve = |value: &mut ValueId| *value = resolve_alias(*value, aliases);
    match instr {
        ir::Instr::Const { .. }
        | ir::Instr::GetGlobal { .. }
        | ir::Instr::NewTable { .. }
        | ir::Instr::VarArgs { .. }
        | ir::Instr::Project { .. }
        | ir::Instr::LoadCell { .. } => {}
        ir::Instr::Copy { value, .. } | ir::Instr::Unary { value, .. } => resolve(value),
        ir::Instr::Closure { captures, .. } => {
            for capture in captures {
                if let Capture::Copy(value) = capture {
                    resolve(value);
                }
            }
        }
        ir::Instr::GetTable { table, key, .. } => {
            resolve(table);
            resolve(key);
        }
        ir::Instr::SetTable { table, key, value } => {
            resolve(table);
            resolve(key);
            resolve(value);
        }
        ir::Instr::SetGlobal { value, .. } => resolve(value),
        ir::Instr::Binary { lhs, rhs, .. } => {
            resolve(lhs);
            resolve(rhs);
        }
        ir::Instr::Concat { operands, .. } => operands.iter_mut().for_each(resolve),
        ir::Instr::Select {
            condition,
            then_value,
            else_value,
            ..
        } => {
            resolve(condition);
            resolve(then_value);
            resolve(else_value);
        }
        ir::Instr::MakePack { head, .. } => head.iter_mut().for_each(resolve),
        ir::Instr::Call { function, .. } => resolve(function),
        ir::Instr::MethodCall { object, .. } => resolve(object),
        ir::Instr::OpenCell { value, .. } | ir::Instr::StoreCell { value, .. } => resolve(value),
        ir::Instr::SetList { table, .. } => resolve(table),
    }
}

/// Rewrites value references in a block exit.
fn resolve_exit(exit: &mut BlockExit, aliases: &IndexMap<ValueId, ValueId>) {
    let resolve = |value: &mut ValueId| *value = resolve_alias(*value, aliases);
    match exit {
        BlockExit::Fallthrough(_)
        | BlockExit::Jump(_)
        | BlockExit::NumericForLoop { .. }
        | BlockExit::Return(_) => {}
        BlockExit::Branch { condition, .. } => resolve(condition),
        BlockExit::NumericFor {
            variable,
            start,
            end,
            step,
            ..
        } => {
            resolve(variable);
            resolve(start);
            resolve(end);
            resolve(step);
        }
        BlockExit::GenericFor {
            variables, values, ..
        } => {
            variables.iter_mut().for_each(resolve);
            values.iter_mut().for_each(resolve);
        }
        BlockExit::GenericForLoop { variables, .. } => {
            variables.iter_mut().for_each(resolve);
        }
    }
}

/// Returns the first target after a chain of empty unconditional blocks.
///
/// The chain stops before it reaches `end` or any later block. A cyclic chain
/// is left unchanged so threading cannot choose an arbitrary block from the
/// cycle.
fn bounded_threaded_target(blocks: &[RawBlock], target: usize, end: usize) -> usize {
    let mut current = target;
    let mut visited = IndexSet::default();

    while visited.insert(current) {
        let block = &blocks[current];
        if !block.instrs.is_empty() || !block.exit_writes.is_empty() {
            return current;
        }

        current = match block.exit {
            RawBlockExit::Jump(next) | RawBlockExit::Fallthrough(next)
                if next != current && next < end =>
            {
                next
            }
            _ => return current,
        };
    }

    target
}

/// Rewrites actual CFG successors through precomputed empty-block targets.
fn thread_raw_exit(blocks: &[RawBlock], exit: &mut RawBlockExit, targets: &[usize]) {
    let thread = |target: &mut usize| *target = targets[*target];

    match exit {
        RawBlockExit::Jump(target) | RawBlockExit::Fallthrough(target) => thread(target),
        RawBlockExit::CondJump {
            then_block,
            else_block,
            ..
        } => {
            thread(then_block);
            thread(else_block);
        }
        RawBlockExit::FornPrep {
            body_block,
            exit_block,
            ..
        }
        | RawBlockExit::FornLoop {
            body_block,
            exit_block,
            ..
        }
        | RawBlockExit::ForgPrep {
            body_block,
            exit_block,
            ..
        }
        | RawBlockExit::ForgLoop {
            body_block,
            exit_block,
            ..
        } => {
            // The body is not `thread`ed like regular jumps, as it could lead to
            // body blocks 'disappearing' therefore misstructuring.
            //
            // The simplest case is
            // ```luau
            // for i, v in t do
            //     break
            // end
            // ```
            //
            // The body looks like it could be threaded, as it only jumps to the exit.
            // Instead, body blocks are _still_ threaded, but bounded by the exit.
            *body_block = bounded_threaded_target(blocks, *body_block, *exit_block);
            thread(exit_block);
        }

        RawBlockExit::Return { .. } => {}
    }
}

/// Threads every raw CFG edge through empty unconditional blocks.
fn thread_raw_jumps(blocks: &mut [RawBlock]) {
    let targets: Vec<_> = (0..blocks.len())
        .map(|target| bounded_threaded_target(blocks, target, blocks.len()))
        .collect();

    let exits: Vec<_> = blocks
        .iter()
        .map(|block| {
            let mut exit = block.exit.clone();
            thread_raw_exit(blocks, &mut exit, &targets);
            exit
        })
        .collect();
    for (block, exit) in blocks.iter_mut().zip(exits) {
        block.exit = exit;
    }
}

/// Rewrites raw block targets after blocks are removed or merged.
fn remap_raw_exit(exit: &mut RawBlockExit, old_to_new: &[Option<usize>]) {
    for target in raw_exit_references_mut(exit) {
        *target = old_to_new[*target].expect("referenced raw block must have a dense index");
    }
}

/// Returns every block referenced by a raw exit.
fn raw_exit_references_mut(exit: &mut RawBlockExit) -> SmallVec<[&mut usize; 2]> {
    match exit {
        RawBlockExit::Jump(target) | RawBlockExit::Fallthrough(target) => smallvec![target],
        RawBlockExit::CondJump {
            then_block,
            else_block,
            ..
        }
        | RawBlockExit::FornPrep {
            body_block: then_block,
            exit_block: else_block,
            ..
        }
        | RawBlockExit::FornLoop {
            body_block: then_block,
            exit_block: else_block,
            ..
        }
        | RawBlockExit::ForgPrep {
            body_block: then_block,
            exit_block: else_block,
            ..
        }
        | RawBlockExit::ForgLoop {
            body_block: then_block,
            exit_block: else_block,
            ..
        } => smallvec![then_block, else_block],
        RawBlockExit::Return { .. } => SmallVec::new(),
    }
}

/// Merges each block into its predecessor when it has no other way in and
/// directly follows that predecessor in bytecode order.
///
/// The latch of a `for` loop stays its own block, which holds only the loop
/// instruction.
fn merge_raw_chains(blocks: &mut Vec<RawBlock<'_>>) {
    // luau-compile producing V5 bytecode will generate a jump when it inlines
    // a function, even though the two blocks could have been one block.

    // The entry is referenced by the function itself.
    let mut references = vec![0usize; blocks.len()];
    references[0] = 1;
    for block in blocks.iter_mut() {
        for target in raw_exit_references_mut(&mut block.exit) {
            references[*target] += 1;
        }
    }

    let mut write = 0;
    let mut old_to_new = vec![None; blocks.len()];
    for read in 0..blocks.len() {
        // We're avoiding borrow checking or allocs by splitting.
        let (kept, rest) = blocks.split_at_mut(read);
        let block = &mut rest[0];

        if let Some(previous) = kept[..write].last_mut()
            && let RawBlockExit::Jump(target) | RawBlockExit::Fallthrough(target) = previous.exit
            && target == read
            && previous.exit_writes.is_empty()
            && references[read] == 1
            && !matches!(
                block.exit,
                RawBlockExit::FornLoop { .. } | RawBlockExit::ForgLoop { .. }
            )
        {
            previous.instrs.to_mut().extend_from_slice(&block.instrs);
            // `block` is dead after this and gets truncated away, so swapping
            // avoids needing `Default` or `Clone` on these fields.
            std::mem::swap(&mut previous.exit_writes, &mut block.exit_writes);
            std::mem::swap(&mut previous.exit, &mut block.exit);
            previous.exit_pc = block.exit_pc;
        } else {
            old_to_new[read] = Some(write);
            blocks.swap(write, read);
            write += 1;
        }
    }
    blocks.truncate(write);

    for block in blocks.iter_mut() {
        remap_raw_exit(&mut block.exit, &old_to_new);
    }
}

/// Removes unreachable raw blocks and merges straight-line chains while retaining bytecode order.
fn reachable_raw_blocks<'p>(proto: &'p Proto) -> Result<Vec<RawBlock<'p>>> {
    let raw_blocks = build_raw_from_proto(proto)?;
    ensure!(!raw_blocks.is_empty(), "function contains no basic blocks");

    // The first reachable retain drops dead fallthroughs we created
    // earlier.
    let mut raw_blocks = retain_reachable(raw_blocks)?;
    thread_raw_jumps(&mut raw_blocks);
    let mut raw_blocks = retain_reachable(raw_blocks)?;

    merge_raw_chains(&mut raw_blocks);
    Ok(raw_blocks)
}

/// Keeps the raw blocks that the entry reaches, in bytecode order.
fn retain_reachable(raw_blocks: Vec<RawBlock<'_>>) -> Result<Vec<RawBlock<'_>>> {
    let mut reachable = IndexSet::default();
    let mut pending = VecDeque::from([0]);
    while let Some(block) = pending.pop_front() {
        if !reachable.insert(block) {
            continue;
        }
        for target in raw_blocks[block].exit.targets() {
            ensure!(
                target < raw_blocks.len(),
                "raw bb{block} targets invalid bb{target}"
            );
            pending.push_back(target);
        }
    }

    let mut old_to_new = vec![None; raw_blocks.len()];
    let mut next = 0;
    for (old, item) in old_to_new.iter_mut().enumerate() {
        if reachable.contains(old) {
            *item = Some(next);
            next += 1;
        }
    }

    Ok(raw_blocks
        .into_iter()
        .enumerate()
        .filter_map(|(old, mut block)| {
            reachable.contains(old).then(|| {
                remap_raw_exit(&mut block.exit, &old_to_new);
                block
            })
        })
        .collect())
}

/// Folds the diamond that Luau emits for a comparison used as a value into
/// one [Select](ir::Instr::Select) instruction.
///
/// Luau writes such a value with a conditional jump into the pair
/// `LOADB R false +1` and `LOADB R true`. After lifting, each `LOADB` is an
/// arm that holds one boolean constant and passes it to the same join.
/// That is the only shape this folds. Diamonds with any other arms, such as
/// if-expressions, stay as they are.
///
/// # The problem
/// Under normal circumstances such shapes are handled fine, through
/// the `folding` module. However, because LOADB can jump on its own,
/// it creates more blocks. Because `folding` does not work cross-block,
/// this effectively forces the region structurer to later (possibly)
/// miss some conditions or decisions and duplicate blocks as a result.
///
/// # Example
///
/// ```text
/// bb1(%v9, %v20):
///     %v7 = copy %v3
///     %v8 = const 5
///     %v10 = lt %v9, %v8
///     branch %v10, bb3, bb2
///
/// bb2:
///     %v11 = const false
///     jump bb4(%v11)
///
/// bb3:
///     %v12 = const true
///     fallthrough bb4(%v12)
///
/// bb4(%v13):
///     %q2 = pack [%v13]
///     %q3 = call %v7(%q2)
///     %v15 = project %q3, 0
///     branch %v15, bb5, bb9
/// ```
///
/// Above FIR snippet is somewhat equivalent to this:
///
/// ```luau
/// if v7(v9 < 5) then
/// ```
///
/// If this were to appear as a loop guard, it wouldn't be structured
/// prettily. The intended shape after this transformation is:
///
/// ```text
/// bb1(%v9, %v20):
///     %v7 = copy %v3
///     %v8 = const 5
///     %v10 = lt %v9, %v8
///     %v11 = const false
///     %v12 = const true
///     %v13 = select %v10, %v12, %v11
///     %q2 = pack [%v13]
///     %q3 = call %v7(%q2)
///     %v15 = project %q3, 0
///     branch %v15, bb5, bb9
/// ```
///
/// The diamond was replaced with a single select.
fn fold_select_diamonds(cfg: ControlFlowGraph<Block>) -> ControlFlowGraph<Block> {
    let mut predecessors: Vec<SmallVec<[usize; 2]>> = cfg
        .nodes()
        .map(|block| cfg.predecessors(block).collect())
        .collect();
    let mut blocks: Vec<Option<Block>> = cfg.into_items().map(Some).collect();

    for head in 0..blocks.len() {
        // The head takes over the exit of the join, which can branch into
        // another diamond, as in `f(a < b, c < d)`.
        while let Some(diamond) = SelectDiamond::find(&blocks, &predecessors, head) {
            diamond.fold(&mut blocks, &mut predecessors);
        }
    }

    // The folds leave the graph out of date in two ways.
    //
    // `ControlFlowGraph` computes its successor and predecessor lists once,
    // when it is built, and keeps them in dense, immutable storage (CSR) for
    // speed. Each fold gave its head the successors of the join, and those
    // successors are now reached from the head. Only a new graph has the
    // right lists.
    //
    // The folded arms and joins are unreachable now. The passes after
    // lifting expect every block to be reachable and every predecessor to
    // be a real way into its block. `Storage`, `Folding` and materialization
    // walk every block, and the region structurer reads every predecessor.
    // So the new graph holds only the kept blocks, renumbered.
    compact_blocks(blocks)
}

/// A `LOADB` diamond found by [`fold_select_diamonds`].
struct SelectDiamond {
    head: usize,
    then_arm: BoolArm,
    else_arm: BoolArm,
    join: usize,
}

impl SelectDiamond {
    /// Returns the diamond that `head` branches into, if there is one.
    fn find(
        blocks: &[Option<Block>],
        predecessors: &[SmallVec<[usize; 2]>],
        head: usize,
    ) -> Option<Self> {
        let BlockExit::Branch {
            then_edge,
            else_edge,
            ..
        } = &blocks[head].as_ref()?.exit
        else {
            return None;
        };
        let then_arm = BoolArm::find(blocks, predecessors, head, then_edge.target)?;
        let else_arm = BoolArm::find(blocks, predecessors, head, else_edge.target)?;

        let join = then_arm.join;
        let join_predecessors = &predecessors[join];
        let is_diamond = then_arm.block != else_arm.block
            && else_arm.join == join
            && then_arm.constant != else_arm.constant
            && join != head
            && blocks[join].as_ref()?.params.len() == 1
            && join_predecessors.len() == 2
            && join_predecessors.contains(&then_arm.block)
            && join_predecessors.contains(&else_arm.block);

        is_diamond.then_some(Self {
            head,
            then_arm,
            else_arm,
            join,
        })
    }

    /// Moves both arms and the join into the head, with the join param
    /// defined by a select over the two constants.
    fn fold(self, blocks: &mut [Option<Block>], predecessors: &mut [SmallVec<[usize; 2]>]) {
        let then_arm = blocks[self.then_arm.block].take().expect("found above");
        let else_arm = blocks[self.else_arm.block].take().expect("found above");
        let join = blocks[self.join].take().expect("found above");
        let head = blocks[self.head].as_mut().expect("found above");

        let BlockExit::Branch { condition, .. } = &head.exit else {
            unreachable!("the head of a diamond branches");
        };
        let select = ir::Instr::Select {
            out: join.params[0],
            condition: *condition,
            then_value: self.then_arm.out,
            else_value: self.else_arm.out,
        };

        head.instrs.extend(then_arm.instrs);
        head.instrs.extend(else_arm.instrs);
        head.instrs.push(select);
        head.instrs.extend(join.instrs);
        head.outputs.extend(join.outputs);
        head.exit = join.exit;

        for target in head.exit.targets() {
            for predecessor in &mut predecessors[target] {
                if *predecessor == self.join {
                    *predecessor = self.head;
                }
            }
        }
    }
}

/// An arm of a [`SelectDiamond`]. It is a lifted `LOADB`.
struct BoolArm {
    block: usize,
    out: ValueId,
    constant: bool,
    join: usize,
}

impl BoolArm {
    /// Returns the arm at `block` if it only loads one boolean constant and
    /// passes it on, and `head` is the only way into it.
    fn find(
        blocks: &[Option<Block>],
        predecessors: &[SmallVec<[usize; 2]>],
        head: usize,
        block: usize,
    ) -> Option<Self> {
        let arm = blocks[block].as_ref()?;
        let [
            ir::Instr::Const {
                out,
                value: ir::Constant::Bool(constant),
            },
        ] = arm.instrs.as_slice()
        else {
            return None;
        };
        let (BlockExit::Jump(edge) | BlockExit::Fallthrough(edge)) = &arm.exit else {
            return None;
        };

        let is_arm = predecessors[block].as_slice() == [head]
            && arm.params.is_empty()
            && arm.outputs.is_empty()
            && edge.params == [*out];

        is_arm.then_some(Self {
            block,
            out: *out,
            constant: *constant,
            join: edge.target,
        })
    }
}

/// Drops the folded blocks and renumbers the edges of the rest.
fn compact_blocks(blocks: Vec<Option<Block>>) -> ControlFlowGraph<Block> {
    let mut renumbered = vec![None; blocks.len()];
    let mut kept = Vec::with_capacity(blocks.len());
    for (old, block) in blocks.into_iter().enumerate() {
        if let Some(block) = block {
            renumbered[old] = Some(kept.len());
            kept.push(block);
        }
    }

    let renumber = |target: &mut usize| {
        *target = renumbered[*target].expect("edges only reach kept blocks");
    };
    for block in &mut kept {
        for edge in block.exit.edges_mut() {
            renumber(&mut edge.target);
        }
    }

    ControlFlowGraph::from_nodes_and_exits(kept.into_iter().map(|block| {
        let targets = block.exit.targets();
        (block, targets)
    }))
}

/// Resolves one proto's debug strings from its disassembled chunk.
fn resolve_debug(proto: &Proto, chunk: &Chunk) -> Result<Debug> {
    let name = proto
        .debug_name
        .map(|name| {
            chunk
                .get_string(name)
                .with_context(|| format!("missing debug name string {}", name.0))
        })
        .transpose()?;
    let locals = proto
        .locals
        .iter()
        .map(|local| {
            Ok(DebugLocal {
                name: chunk
                    .get_string(local.name)
                    .with_context(|| format!("missing local name string {}", local.name.0))?,
                register: local.register,
                start_pc: local.start_pc,
                end_pc: local.end_pc,
            })
        })
        .collect::<Result<_>>()?;
    let upvalues = proto
        .upvalue_names
        .iter()
        .map(|name| {
            name.map(|name| {
                chunk
                    .get_string(name)
                    .with_context(|| format!("missing upvalue name string {}", name.0))
            })
            .transpose()
        })
        .collect::<Result<_>>()?;

    Ok(Debug {
        name,
        locals,
        upvalues,
    })
}

/// Mutable state for lifting a [`Chunk`].
struct UnitLifter {
    chunk: Chunk,
}

impl UnitLifter {
    fn new(chunk: Chunk) -> Self {
        Self { chunk }
    }

    fn lift(mut self) -> Result<Unit<Function>> {
        let functions = self.lift_functions()?;
        let userdata_names = self.take_userdata_names();

        Ok(Unit::from_vec(
            self.chunk.entry_proto,
            functions,
            userdata_names,
        ))
    }

    fn lift_functions(&mut self) -> Result<Vec<Function>> {
        let mut functions = Vec::with_capacity(self.chunk.protos.len());
        for index in 0..self.chunk.protos.len() {
            let proto = &mut self.chunk.protos[index];
            let type_info = std::mem::take(&mut proto.type_info);
            functions.push(self.lift_function(index, type_info)?);
        }
        Ok(functions)
    }

    fn lift_function(&self, index: usize, type_info: ProtoTypeInfo) -> Result<Function> {
        let proto = &self.chunk.protos[index];
        let raw_blocks = reachable_raw_blocks(proto)?;
        let cfg = ControlFlowGraph::from_nodes_and_exits(raw_blocks.into_iter().map(|block| {
            let targets = block.exit.targets();
            (block, targets)
        }));
        FunctionLifter::new(proto, &self.chunk, cfg)?.lift(type_info)
    }

    fn take_userdata_names(&mut self) -> Option<Vec<UserdataTypeMapping>> {
        self.chunk.userdata_type_mappings.take().map(|names| {
            names
                .into_iter()
                .map(|mapping| UserdataTypeMapping {
                    index: mapping.index,
                    name: mapping.name.and_then(|id| self.chunk.get_string(id)),
                })
                .collect()
        })
    }
}

/// Lifts every proto in one disassembled chunk into a flat IR unit.
pub(crate) fn lift(chunk: Chunk) -> Result<Unit<Function>> {
    UnitLifter::new(chunk).lift()
}
