use std::ops::{BitAnd, BitOr, Sub};

use anyhow::{Context as _, Result, bail};
use id_arena::Arena;

use crate::collections::{HashMap, IndexSet, RegSet};
use crate::il;
use crate::ir::fir::cflow::RawBlock;
use crate::ir::fir::{Cell, CellId, CellOrigin, ControlFlowGraph};
use crate::ir::graph::GraphView as _;

pub const CAPTURE_VAL: u8 = 0;
pub const CAPTURE_REF: u8 = 1;
pub const CAPTURE_UPVAL: u8 = 2;

/// A place that needs a captured register in a cell.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub(super) enum CellOpen {
    /// A reference `CAPTURE` instruction.
    Capture { block: usize, instr: usize },
    /// The end of a block, before the block's exit, where a hoist needs the cell.
    Hoisted { block: usize, reg: u8 },
    /// The start of the function, before the entry block runs.
    Entry { reg: u8 },
}

/// Cells of the registers that closures capture by reference.
pub(super) struct FunctionCaptures {
    /// Cell opened at each site.
    pub(super) open_cells: HashMap<CellOpen, CellId>,
    /// Cells active at each raw block entry, with the register each one backs.
    pub(super) entry_cells: Box<[Vec<(u8, CellId)>]>,
    /// Registers whose cell each raw block demands at its end.
    pub(super) block_hoists: Box<[RegSet]>,
    /// Registers whose cell opens with the function, before the entry block runs.
    pub(super) entry_hoists: RegSet,
}

impl FunctionCaptures {
    /// Finds which cell backs each captured register at every block entry.
    pub(super) fn analyze(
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

        let mut flow = CaptureFlow::new(slots, cfg);
        if flow.captured.is_empty() {
            return Ok(captures);
        }
        let CellPlacement { opens, entries } = flow.solve()?;

        // Allocation does not make a cell active. The lifter activates each
        // cell when it reaches the site that opens it.
        for reg in &flow.captured {
            for open_id in opens.of(reg) {
                let cell = cells.alloc(Cell {
                    origin: CellOrigin::CapturedRegister(reg),
                });
                captures.open_cells.insert(opens.site(open_id), cell);
            }
        }
        for (block, entry) in entries.into_iter().enumerate() {
            for (reg, open_id) in entry {
                captures.entry_cells[block].push((reg, captures.cell(opens.site(open_id))?));
            }
        }
        captures.block_hoists = flow.hoists;
        captures.entry_hoists = flow.entry_hoists;

        Ok(captures)
    }

    /// Returns the cell opened at one site.
    pub(super) fn cell(&self, site: CellOpen) -> Result<CellId> {
        self.open_cells
            .get(&site)
            .copied()
            .with_context(|| format!("no cell opens at {site:?}"))
    }
}

/// A cell related event.
#[derive(Debug, Clone, Copy)]
enum CellEvent {
    /// A reference capture or a hoist of `reg`. It gives opens a cell when
    /// the register has none, and shares the register's cell otherwise.
    Demand { reg: u8, site: CellOpen },
    /// A `CLOSEUPVALS` that covers these registers.
    Close(RegSet),
    /// A write to these registers.
    Write(RegSet),
}

impl CellEvent {
    /// Returns the effect of this event on a [`CellState`].
    fn transfer(self) -> CellTransfer {
        match self {
            Self::Demand { reg, .. } => {
                let regs = RegSet::from_iter([reg]);
                CellTransfer {
                    set: CellState {
                        live: regs,
                        celled: regs,
                    },
                    clear: CellState::default(),
                }
            }
            Self::Close(regs) => CellTransfer {
                set: CellState::default(),
                clear: CellState {
                    live: regs,
                    celled: regs,
                },
            },
            Self::Write(regs) => CellTransfer {
                set: CellState {
                    live: regs,
                    celled: RegSet::new(),
                },
                clear: CellState::default(),
            },
        }
    }
}

/// Where every captured register lives at one point of the function.
///
/// A register is in one of three states. It is ended when some path reaches
/// the point from a `CLOSEUPVALS` with no write or demand after it. The local
/// that owned the cell has ended there, so the point needs no cell. It is
/// celled when it is in a cell on every path. Otherwise it is plain.
///
/// | state  | `live` | `celled` |
/// |--------|--------|----------|
/// | ended  | 0      | 0        |
/// | plain  | 1      | 0        |
/// | celled | 1      | 1        |
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct CellState {
    /// Registers that are not ended.
    live: RegSet,
    /// Registers in a cell on every path. Each of them is live too.
    celled: RegSet,
}

impl CellState {
    /// Combines both bit sets of `self` and `other` with `op`.
    fn zip(self, other: Self, op: impl Fn(RegSet, RegSet) -> RegSet) -> Self {
        Self {
            live: op(self.live, other.live),
            celled: op(self.celled, other.celled),
        }
    }
}

impl BitAnd for CellState {
    type Output = Self;

    /// Returns the state where two paths meet.
    fn bitand(self, other: Self) -> Self {
        self.zip(other, BitAnd::bitand)
    }
}

impl BitOr for CellState {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        self.zip(other, BitOr::bitor)
    }
}

impl Sub for CellState {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        self.zip(other, Sub::sub)
    }
}

/// The effect of a run of [`CellEvent`]s on a [`CellState`].
///
/// Every event sets some bits, clears some bits, and keeps the rest. A run of
/// events does the same, so one transfer sums up a whole block.
#[derive(Debug, Clone, Copy, Default)]
struct CellTransfer {
    /// Bits that end up set.
    set: CellState,
    /// Bits that end up cleared.
    clear: CellState,
}

impl CellTransfer {
    /// Returns the effect of `self` followed by `next`.
    fn then(self, next: Self) -> Self {
        Self {
            set: (self.set - next.clear) | next.set,
            clear: (self.clear - next.set) | next.clear,
        }
    }

    /// Returns the state after this transfer.
    fn apply(self, state: CellState) -> CellState {
        (state - self.clear) | self.set
    }
}

/// The sites that open a cell in one round of [`CaptureFlow`].
///
/// Each opening has a dense open ID, so a set of openings is a bit set.
struct CellOpens {
    /// Register and site of each opening, in the order the analysis finds them.
    sites: Vec<(u8, CellOpen)>,
    /// Holds the indices into [Self::sites] of each cell opening, keyed by a register.
    by_reg: HashMap<u8, IndexSet<usize>>, // this is a hashmap because it's not worth to alloc for 200 registers
                                          // up front, most of them won't be a cell.
}

impl CellOpens {
    fn new() -> Self {
        Self {
            sites: Vec::new(),
            by_reg: HashMap::default(),
        }
    }

    /// Records an opening and returns its open ID.
    fn push(&mut self, reg: u8, site: CellOpen) -> usize {
        let open_id = self.sites.len();
        self.sites.push((reg, site));
        self.by_reg.entry(reg).or_default().insert(open_id);
        open_id
    }

    /// Returns the register whose cell one opening makes.
    fn reg(&self, open_id: usize) -> u8 {
        self.sites[open_id].0
    }

    /// Returns the site of one opening.
    fn site(&self, open_id: usize) -> CellOpen {
        self.sites[open_id].1
    }

    /// Returns the openings of one register.
    fn of(&self, reg: u8) -> &IndexSet<usize> {
        &self.by_reg[&reg]
    }

    /// Returns the registers that exactly one opening of `set` makes a cell
    /// for, and the registers that several openings make a cell for.
    fn count(&self, set: &IndexSet<usize>) -> (RegSet, RegSet) {
        let mut seen = RegSet::new();
        let mut several = RegSet::new();
        for open_id in set {
            let reg = self.reg(open_id);
            if !seen.insert(reg) {
                several.insert(reg);
            }
        }
        (seen - several, several)
    }
}

/// The cells of the captured registers once every join agrees.
struct CellPlacement {
    /// Every opening of the function.
    opens: CellOpens,
    /// The opening behind every celled register at every block entry.
    entries: Vec<Vec<(u8, usize)>>,
}

/// The outcome of one round of [`CaptureFlow`].
enum Round {
    /// Every join agrees.
    Solved(CellPlacement),
    /// Joins that break the single opening rule, each with the registers that
    /// break it there.
    Conflicts(Vec<(usize, RegSet)>),
}

/// The cell analysis of the registers that closures capture by reference.
struct CaptureFlow<'a, 'c> {
    /// Graph of the function's raw blocks.
    cfg: &'a ControlFlowGraph<RawBlock<'c>>,
    /// Registers that some reference `CAPTURE` shares.
    captured: RegSet,
    /// Events of each block body, in order.
    events: Box<[Vec<CellEvent>]>,
    /// The effect of each block body.
    bodies: Box<[CellTransfer]>,
    /// Registers whose cell each block demands at its end.
    hoists: Box<[RegSet]>,
    /// Registers whose cell opens with the function.
    entry_hoists: RegSet,
}

impl<'a, 'c> CaptureFlow<'a, 'c> {
    /// Collects the events and the effect of every block body.
    fn new(slots: u8, cfg: &'a ControlFlowGraph<RawBlock<'c>>) -> Self {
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

        let events: Box<[Vec<_>]> = cfg
            .nodes()
            .map(|block| {
                cfg[block]
                    .instrs
                    .iter()
                    .enumerate()
                    .filter_map(|(instr, decoded)| {
                        let event = match decoded.instr {
                            il::Instr::Capture {
                                capture_type: CAPTURE_REF,
                                reg,
                            } => CellEvent::Demand {
                                reg,
                                site: CellOpen::Capture { block, instr },
                            },
                            il::Instr::CloseUpvals { reg: from } => CellEvent::Close(
                                captured.iter().filter(|&reg| reg >= from).collect(),
                            ),
                            other => CellEvent::Write(
                                other.written_registers(slots).collect::<RegSet>() & captured,
                            ),
                        };
                        match event {
                            CellEvent::Close(regs) | CellEvent::Write(regs) if regs.is_empty() => {
                                None
                            }
                            event => Some(event),
                        }
                    })
                    .collect()
            })
            .collect();
        let bodies = events
            .iter()
            .map(|body| {
                body.iter().fold(CellTransfer::default(), |sum, event| {
                    sum.then(event.transfer())
                })
            })
            .collect();

        Self {
            cfg,
            captured,
            events,
            bodies,
            hoists: vec![RegSet::new(); cfg.len()].into_boxed_slice(),
            entry_hoists: RegSet::new(),
        }
    }

    /// Returns the events that follow the body of one block.
    fn tail_events(&self, block: usize) -> impl Iterator<Item = CellEvent> + '_ {
        let hoists = self.hoists[block].iter().map(move |reg| CellEvent::Demand {
            reg,
            site: CellOpen::Hoisted { block, reg },
        });
        let exit_writes = self.cfg[block].exit_writes.clone().collect::<RegSet>() & self.captured;
        hoists.chain((!exit_writes.is_empty()).then_some(CellEvent::Write(exit_writes)))
    }

    /// Returns every event of one block, in order.
    fn block_events(&self, block: usize) -> impl Iterator<Item = CellEvent> + '_ {
        self.events[block]
            .iter()
            .copied()
            .chain(self.tail_events(block))
    }

    /// Finds every opening, and the opening behind every celled register at
    /// every block entry.
    fn solve(&mut self) -> Result<CellPlacement> {
        let mut repaired = vec![RegSet::new(); self.cfg.len()];
        loop {
            let conflicts = match self.analyze()? {
                Round::Solved(placement) => return Ok(placement),
                Round::Conflicts(conflicts) => conflicts,
            };

            for (join, regs) in conflicts {
                if let Some(reg) = (regs & repaired[join]).iter().next() {
                    bail!("captured R{reg} still disagrees at bb{join} after hoisting its cell");
                }
                repaired[join] |= regs;

                // Only the entry block has no immediate dominator.
                match self.cfg.idoms().idom(join) {
                    Some(dominator) => self.hoists[dominator] |= regs,
                    None => self.entry_hoists |= regs,
                }
            }
        }
    }

    /// Runs the three steps once with the current hoists.
    fn analyze(&self) -> Result<Round> {
        // 1. State. Where each register lives at the start and the end of
        //    each block.
        let transfers: Vec<_> = self
            .cfg
            .nodes()
            .map(|block| {
                self.tail_events(block)
                    .fold(self.bodies[block], |sum, event| sum.then(event.transfer()))
            })
            .collect();
        let (state_in, state_out) = self.forward(
            CellState {
                live: self.captured,
                celled: self.captured,
            },
            CellState {
                live: self.captured,
                celled: self.entry_hoists,
            },
            |a, b| a & *b,
            |block, state| transfers[block].apply(state),
        );

        // 2. Openings. The demands that find their register without a cell.
        //    Each block keeps its last opening of every register. This matters
        //    because in a block, a cell can be opened, closed, and reopened.
        let mut opens = CellOpens::new();
        let mut entry_opens = IndexSet::new();
        for reg in &self.entry_hoists {
            entry_opens.insert(opens.push(reg, CellOpen::Entry { reg }));
        }
        let mut last_opens = vec![IndexSet::new(); self.cfg.len()];
        let mut opened = vec![RegSet::new(); self.cfg.len()];
        for &block in self.cfg.rpo() {
            let mut state = state_in[block];
            for event in self.block_events(block) {
                if let CellEvent::Demand { reg, site } = event
                    && !state.celled.contains(reg)
                {
                    let open_id = opens.push(reg, site);
                    let last = &mut last_opens[block];
                    *last = last.difference(opens.of(reg));
                    last.insert(open_id);
                    opened[block].insert(reg);
                }
                state = event.transfer().apply(state);
            }
        }

        // 3. Reaching openings. Which openings reach the start and the end of
        //    each block. An opening hides every other opening of its register.
        let hidden: Vec<_> = opened
            .iter()
            .map(|regs| {
                let mut hidden = IndexSet::new();
                for reg in regs {
                    hidden.union_with(opens.of(reg));
                }
                hidden
            })
            .collect();
        let (cells_in, cells_out) = self.forward(
            IndexSet::new(),
            entry_opens.clone(),
            |mut a, b| {
                a.union_with(b);
                a
            },
            |block, reaching| {
                let mut out = reaching.difference(&hidden[block]);
                out.union_with(&last_opens[block]);
                out
            },
        );

        let mut conflicts = Vec::new();
        for &block in self.cfg.rpo() {
            let function_entry =
                (block == self.cfg.entry()).then_some((self.entry_hoists, &entry_opens));
            let inputs = function_entry.into_iter().chain(
                self.cfg
                    .predecessors(block)
                    .map(|predecessor| (state_out[predecessor].celled, &cells_out[predecessor])),
            );

            // A register conflicts when only some inputs are celled, or when
            // the celled inputs bring different openings.
            //
            // An input that more than one opening of a register reaches lies
            // after a join that already conflicts, so it only counts for
            // being celled.
            let mut any_celled = RegSet::new();
            let mut all_celled = self.captured;

            // Contains the opens behind the celled registers of all inputs. Two
            // opens of one register mean that the inputs have different cells.
            let mut celled_opens = IndexSet::new();
            for (exit_celled, exit_opens) in inputs {
                any_celled |= exit_celled;
                all_celled &= exit_celled;

                // Contains registers that are celled in this input and have one
                // open there.
                let (single, _) = opens.count(exit_opens);
                let approved_regs = exit_celled & single;
                celled_opens.extend(
                    exit_opens
                        .iter()
                        .filter(|&open_id| approved_regs.contains(opens.reg(open_id))),
                );
            }
            let (_, disagreeing) = opens.count(&celled_opens);

            // AND'ed with .live as if a register is dead then nobody cares.
            let conflicting = ((any_celled - all_celled) | disagreeing) & state_in[block].live;
            if !conflicting.is_empty() {
                conflicts.push((block, conflicting));
            }
        }
        if !conflicts.is_empty() {
            return Ok(Round::Conflicts(conflicts));
        }

        // Without conflicts, exactly one opening reaches each celled register
        // at each block entry.
        let mut entries = vec![Vec::new(); self.cfg.len()];
        for &block in self.cfg.rpo() {
            let celled = state_in[block].celled;
            let (single, _) = opens.count(&cells_in[block]);
            if let Some(reg) = (celled - single).iter().next() {
                bail!("captured R{reg} has no single cell at bb{block}");
            }
            entries[block] = cells_in[block]
                .iter()
                .map(|open_id| (opens.reg(open_id), open_id))
                .filter(|&(reg, _)| celled.contains(reg))
                .collect();
        }
        Ok(Round::Solved(CellPlacement { opens, entries }))
    }

    /// Solves one forward dataflow problem to its fixed point.
    ///
    /// Every block exit starts at `top`, which must be the identity of
    /// `meet`. The function entry feeds `entry` into the entry block.
    /// `transfer` applies one whole block.
    ///
    /// Returns the value at every block entry and every block exit.
    fn forward<T: Clone + PartialEq>(
        &self,
        top: T,
        entry: T,
        meet: impl Fn(T, &T) -> T,
        transfer: impl Fn(usize, T) -> T,
    ) -> (Vec<T>, Vec<T>) {
        let mut ins = vec![top.clone(); self.cfg.len()];
        let mut outs = vec![top.clone(); self.cfg.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for &block in self.cfg.rpo() {
                let function_entry = (block == self.cfg.entry()).then_some(&entry);
                let merged = function_entry
                    .into_iter()
                    .chain(
                        self.cfg
                            .predecessors(block)
                            .map(|predecessor| &outs[predecessor]),
                    )
                    .fold(top.clone(), &meet);
                ins[block] = merged.clone();
                let out = transfer(block, merged);
                if outs[block] != out {
                    outs[block] = out;
                    changed = true;
                }
            }
        }
        (ins, outs)
    }
}
