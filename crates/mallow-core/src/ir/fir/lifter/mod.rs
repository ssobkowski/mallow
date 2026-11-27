mod captures;
mod transform;

use anyhow::{Context, Result, bail, ensure};
use id_arena::Arena;
use smol_str::{SmolStr, ToSmolStr};

use super::cflow::{Cond, CondRhs, RawBlock, RawBlockExit};
use super::ssa::Ssa;
use super::{
    self as ir, Block, BlockExit, Capture, DebugBinding, Function, Pack, PackId, ParamCell, ValueId,
};
use crate::common::ByteString;
use crate::disasm::Chunk;
use crate::il::{
    self, ChildProtoId, ConstId, Count, DecodedInstr, ImportPath, Proto, ProtoId, ProtoTypeInfo,
    StringId, reg_add, reg_range,
};
use crate::ir::fir::lifter::captures::{
    CAPTURE_REF, CAPTURE_UPVAL, CAPTURE_VAL, CellOpen, FunctionCaptures,
};
use crate::ir::fir::{Cell, CellId, CellOrigin, ControlFlowGraph, Edge};
use crate::ir::graph::GraphView as _;
use crate::ir::{Debug, DebugLocal, Unit, UserdataTypeMapping};
use crate::operator::{BinOp, UnOp};

/// An open value pack waiting for a variadic consumer.
#[derive(Debug, Clone, Copy)]
struct PendingValues {
    /// First register the pack fills.
    base: u8,
    /// The open pack.
    pack: PackId,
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
    upvalues: Box<[CellId]>,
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

    /// Returns the cells that open with the function, each holding its parameter.
    fn param_cells(
        &self,
        params: &[ValueId],
        bindings: &mut [DebugBinding],
    ) -> Result<Box<[ParamCell]>> {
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
        let mut bindings =
            vec![DebugBinding::default(); self.proto.locals.len()].into_boxed_slice();
        let mut close_loads = Vec::new();

        let params: Box<_> = (0..self.proto.num_params)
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
        let (entry, rewrites) = transform::seal(&mut cfg, phis, &values, aliases, close_loads);
        rewrites.apply_to_bindings(&mut bindings);

        let cfg = transform::fold_select_diamonds(cfg);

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

    /// Makes the cell opened at `site` the register's active cell without initializing it.
    fn activate_cell(&mut self, reg: u8, site: CellOpen) -> Result<CellId> {
        let cell = self.function.captures.cell(site)?;
        self.active_cells[reg as usize] = Some(cell);
        Ok(cell)
    }

    /// Returns the register's active cell. A register without one gets the
    /// cell opened at `site`, initialized with the register's current value.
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
            let value = self.value();
            self.emitted.push(ir::Instr::LoadCell { out: value, cell });
            self.close_loads.push(value);
            self.record_debug_cell_read(reg, cell);
            self.record_debug_read(reg, value);
            self.ssa.write_reg(self.block, reg, value);
        }

        self.active_cells[from_reg as usize..].fill(None);
    }

    /// Records an open pack for the next variadic consumer.
    ///
    /// The values also land in registers from `base` upward. A register that is
    /// still backed by an open cell receives its value right away, because a
    /// closure may observe it. Luau 0.720 and older leave such cells open when
    /// `continue` in a `repeat` loop skips the `CLOSEUPVALS` of the body.
    fn open_results(&mut self, base: u8, pack: PackId) {
        for reg in base..self.function.proto.max_stack_size {
            if self.active_cell(reg).is_some() {
                let out = self.value();
                let index = (reg - base) as usize;
                self.emitted.push(ir::Instr::Project { out, pack, index });
                self.write_reg(reg, out);
            }
        }
        self.pending = Some(PendingValues { base, pack });
    }

    /// Drops the pending pack unless this instruction preserves or consumes it.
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
            Count::Variadic => self.open_results(dest, pack),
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
                    Count::Variadic => self.open_results(dest, pack),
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
        let cfg = transform::build_cfg(proto)?;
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
