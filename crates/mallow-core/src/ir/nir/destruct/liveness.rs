//! Liveness facts that decide which locals of one register may be joined.
//!
//! Two locals interfere when one of them is written while the other is still
//! live. Such locals need separate source locals, since the write would
//! replace a value that is read later.
//!
//! Liveness also shows which writes reassign a variable that already owns its
//! register. The Luau compiler gives registers to locals like a stack. A new
//! local takes the register right above every register in use, and keeps it
//! until its scope ends. A write to a register while a higher register is in
//! use therefore reassigns the variable that owns the register. A higher
//! register is in use when a local in it is live, or when the write sits in
//! the body of a `for` loop whose registers are higher.
//!
//! Liveness is computed backwards over the nested regions. A loop runs its body
//! again until the live set at its head stops growing. `break` and `continue`
//! take the live set of the place they jump to.

use crate::collections::{HashMap, HashSet, IndexSet};
use crate::ir::nir::visitor::Visitor;
use crate::ir::nir::{Function, LocalId, Place, Region, Stmt};

/// Locals that are live at one point of the function.
type Live = IndexSet<LocalId>;

/// Liveness facts about the locals that may share a source local.
pub(super) struct Liveness {
    /// Interfering pairs, each ordered by local index.
    pairs: HashSet<(usize, usize)>,
    /// Locals other than parameters which may be read before any write.
    live_on_entry: Live,
    /// Locals with a write that reassigns the variable owning their register.
    reassigned: Live,
}

impl Liveness {
    /// Finds the liveness facts for the locals of each register in `peers`.
    pub(super) fn build(function: &Function, peers: &HashMap<u8, Vec<LocalId>>) -> Self {
        let mut builder = Builder {
            registers: function
                .locals
                .iter()
                .map(|(_, local)| local.register)
                .collect(),
            peers,
            pairs: HashSet::default(),
            reassigned: Live::new(),
            loops: Vec::new(),
        };
        let live = builder.region(&function.body, Live::new());
        let mut live = builder.stmts(&function.prologue, live);

        // Parameters are written when the function starts.
        for &parameter in &function.params {
            builder.interfere(parameter, &live);
        }
        for &parameter in &function.params {
            live.remove(parameter);
        }

        Self {
            pairs: builder.pairs,
            live_on_entry: live,
            reassigned: builder.reassigned,
        }
    }

    /// Returns whether two locals interfere.
    pub(super) fn interferes(&self, lhs: LocalId, rhs: LocalId) -> bool {
        self.pairs.contains(&ordered(lhs, rhs))
    }

    /// Returns whether a local other than a parameter may be read before any write.
    ///
    /// Such a read sees `nil`. A shared source local would hand it the value of
    /// another local instead.
    pub(super) fn is_live_on_entry(&self, local: LocalId) -> bool {
        self.live_on_entry.contains(local)
    }

    /// Returns whether a write to the local reassigns the variable which owns
    /// its register.
    pub(super) fn is_reassignment(&self, local: LocalId) -> bool {
        self.reassigned.contains(local)
    }
}

/// Returns a pair of locals ordered by index.
fn ordered(lhs: LocalId, rhs: LocalId) -> (usize, usize) {
    let (lhs, rhs) = (lhs.index(), rhs.index());
    (lhs.min(rhs), lhs.max(rhs))
}

/// Live sets at the targets of the jumps out of one loop body.
struct LoopTargets {
    /// Live set after the loop, where `break` goes.
    exit: Live,
    /// Live set where the next iteration starts, where `continue` goes.
    next: Live,
    /// Lowest register of the loop variables of a `for` loop.
    ///
    /// The loop keeps its own state in the registers right below its
    /// variables, so every register from there up is in use in the body.
    floor: Option<u8>,
}

/// State of the backward liveness walk.
struct Builder<'a> {
    /// Register of every local, by local index.
    registers: Vec<Option<u8>>,
    /// Locals that may share a source local, grouped by register.
    peers: &'a HashMap<u8, Vec<LocalId>>,
    /// Interfering pairs found so far.
    pairs: HashSet<(usize, usize)>,
    /// Locals with a write found to reassign their register's variable so far.
    reassigned: Live,
    /// Jump targets of every loop around the current region, innermost last.
    loops: Vec<LoopTargets>,
}

impl Builder<'_> {
    /// Records that `local` is written while every local in `live` is live.
    ///
    /// Interference is only recorded between locals of the same register,
    /// since only those are ever considered for one source local.
    fn interfere(&mut self, local: LocalId, live: &Live) {
        let Some(peers) =
            self.registers[local.index()].and_then(|register| self.peers.get(&register))
        else {
            return;
        };
        for &peer in peers {
            if peer != local && live.contains(peer) {
                self.pairs.insert(ordered(local, peer));
            }
        }
    }

    /// Records whether a write to `local` reassigns its register's variable.
    ///
    /// `live` holds the locals live after the write, without the locals that
    /// the same statement writes. Those are placed together, so they say
    /// nothing about the registers in use before the statement.
    fn prove_reassignment(&mut self, local: LocalId, live: &Live) {
        let Some(register) = self.registers[local.index()] else {
            return;
        };
        let above_loop = self
            .loops
            .iter()
            .any(|targets| targets.floor.is_some_and(|floor| floor > register));
        let above_live = live
            .iter()
            .any(|index| self.registers[index].is_some_and(|other| other > register));
        if above_loop || above_live {
            self.reassigned.insert(local);
        }
    }

    /// Returns the live set before `region`, given the live set after it.
    fn region(&mut self, region: &Region, live: Live) -> Live {
        match region {
            Region::Block { stmts, .. } => self.stmts(stmts, live),
            Region::Sequence(nodes) => nodes
                .iter()
                .rev()
                .fold(live, |live, node| self.region(node, live)),
            Region::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let mut result = self.region(then_branch, live.clone());
                let otherwise = match else_branch {
                    Some(else_branch) => self.region(else_branch, live),
                    None => live,
                };
                result.union_with(&otherwise);
                add_reads(&mut result, |reads| reads.visit_expr(condition));
                result
            }
            Region::While { condition, body } => {
                let mut head = live.clone();
                add_reads(&mut head, |reads| reads.visit_expr(condition));
                loop {
                    let body_live = self.loop_body(body, &live, &head, None, head.clone());
                    let mut next = live.clone();
                    next.union_with(&body_live);
                    add_reads(&mut next, |reads| reads.visit_expr(condition));
                    if next.len() == head.len() {
                        return head;
                    }
                    head = next;
                }
            }
            Region::RepeatUntil { condition, body } => {
                let mut body_live = Live::new();
                loop {
                    let mut test = live.clone();
                    test.union_with(&body_live);
                    add_reads(&mut test, |reads| reads.visit_expr(condition));
                    let next = self.loop_body(body, &live, &test, None, test.clone());
                    if next.len() == body_live.len() {
                        return body_live;
                    }
                    body_live = next;
                }
            }
            Region::NumericFor {
                variable,
                start,
                end,
                step,
                body,
            } => {
                let mut head = self.for_head(std::slice::from_ref(variable), body, &live);
                add_reads(&mut head, |reads| {
                    reads.visit_expr(start);
                    reads.visit_expr(end);
                    reads.visit_expr(step);
                });
                head
            }
            Region::GenericFor {
                variables,
                values,
                body,
            } => {
                let mut head = self.for_head(variables, body, &live);
                add_reads(&mut head, |reads| {
                    for value in values {
                        reads.visit_expr(value);
                    }
                });
                head
            }
            Region::Continue => self
                .loops
                .last()
                .map_or_else(Live::new, |targets| targets.next.clone()),
            Region::Break => self
                .loops
                .last()
                .map_or_else(Live::new, |targets| targets.exit.clone()),
            Region::Return(values) => {
                let mut result = Live::new();
                add_reads(&mut result, |reads| reads.visit_pack_expr(values));
                result
            }
        }
    }

    /// Returns the live set before one pass of a loop body.
    ///
    /// `exit` is live after the loop and `next` where the next iteration
    /// starts. `floor` is the lowest register of the loop variables of a
    /// `for` loop. `live` is the live set after the body.
    fn loop_body(
        &mut self,
        body: &Region,
        exit: &Live,
        next: &Live,
        floor: Option<u8>,
        live: Live,
    ) -> Live {
        self.loops.push(LoopTargets {
            exit: exit.clone(),
            next: next.clone(),
            floor,
        });
        let result = self.region(body, live);
        self.loops.pop();
        result
    }

    /// Returns the live set where a `for` loop tests for its next iteration.
    ///
    /// Every iteration writes `variables` right before the body runs.
    fn for_head(&mut self, variables: &[LocalId], body: &Region, exit: &Live) -> Live {
        let floor = variables
            .iter()
            .filter_map(|variable| self.registers[variable.index()])
            .min();
        let mut head = exit.clone();
        loop {
            let mut body_live = self.loop_body(body, exit, &head, floor, head.clone());
            for &variable in variables {
                self.interfere(variable, &body_live);
            }
            for &variable in variables {
                body_live.remove(variable);
            }
            let mut next = exit.clone();
            next.union_with(&body_live);
            if next.len() == head.len() {
                return head;
            }
            head = next;
        }
    }

    /// Returns the live set before `stmts`, given the live set after them.
    fn stmts(&mut self, stmts: &[Stmt], live: Live) -> Live {
        stmts
            .iter()
            .rev()
            .fold(live, |live, stmt| self.stmt(stmt, live))
    }

    /// Returns the live set before `stmt`, given the live set after it.
    fn stmt(&mut self, stmt: &Stmt, mut live: Live) -> Live {
        match stmt {
            Stmt::Bind { target, value } => {
                self.write_places(std::slice::from_ref(target), &mut live);
                add_reads(&mut live, |reads| {
                    reads.place(target);
                    reads.visit_expr(value);
                });
            }
            Stmt::BindMany { targets, values } => {
                self.write_places(targets, &mut live);
                add_reads(&mut live, |reads| {
                    for target in targets {
                        reads.place(target);
                    }
                    reads.visit_pack_expr(values);
                });
            }
            Stmt::BindPack { value, .. } | Stmt::Eval { value } => {
                add_reads(&mut live, |reads| reads.visit_pack_expr(value));
            }
            Stmt::OpenCell { value, .. } => {
                add_reads(&mut live, |reads| reads.visit_expr(value));
            }
            Stmt::SetList { table, values, .. } => {
                add_reads(&mut live, |reads| {
                    reads.visit_expr(table);
                    reads.visit_pack_expr(values);
                });
            }
        }
        live
    }

    /// Writes every local among `places` at once and removes them from `live`.
    ///
    /// Locals written by one statement interfere with each other, since each
    /// receives its own value.
    fn write_places(&mut self, places: &[Place], live: &mut Live) {
        let written: Vec<LocalId> = places
            .iter()
            .filter_map(|place| match place {
                Place::Local(local) => Some(*local),
                _ => None,
            })
            .collect();
        let mut during = live.clone();
        during.extend(written.iter().copied());
        for &local in &written {
            self.interfere(local, &during);
        }
        for &local in &written {
            live.remove(local);
        }
        for &local in &written {
            self.prove_reassignment(local, live);
        }
    }
}

/// Adds the locals read by whatever `visit` walks to `live`.
fn add_reads(live: &mut Live, visit: impl FnOnce(&mut Reads<'_>)) {
    visit(&mut Reads { live });
}

/// Collects every local read by an expression.
struct Reads<'a> {
    live: &'a mut Live,
}

impl Reads<'_> {
    /// Collects the locals read to find a place, without the place itself.
    fn place(&mut self, place: &Place) {
        if let Place::Table { table, key } = place {
            self.visit_expr(table);
            self.visit_expr(key);
        }
    }
}

impl Visitor for Reads<'_> {
    fn visit_local(&mut self, local: LocalId) {
        self.live.insert(local);
    }
}
