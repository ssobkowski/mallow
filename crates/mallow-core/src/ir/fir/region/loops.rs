//! Loop discovery and classification.
//!
//! [`Loops::analyze`] finds every loop of the region graph and classifies it
//! once, before structuring starts.
//!
//! # Discovery
//!
//! A `for` loop comes from its prep block, which ends in a
//! [`BlockExit::NumericFor`] (`FORNPREP`) or [`BlockExit::GenericFor`]
//! (`FORGPREP`). Its header is the first block of the body. Its latch is the
//! block that ends in the matching [`BlockExit::NumericForLoop`] (`FORNLOOP`)
//! or [`BlockExit::GenericForLoop`] (`FORGLOOP`). A body that always breaks or
//! returns never reaches that block, so such a loop has no latch at all. The
//! prep block alone proves that the loop exists. See [`for_loops`].
//!
//! Every other backedge adds its latch and the blocks of its cycle to the
//! [`NaturalLoop`] of its header. Two such backedges to the same header give
//! one loop, so directly nested `repeat` loops that share a header become a
//! single loop. See [`natural_loops`].
//!
//! A `for` body can start with a `repeat` or `while` loop. Both loops then
//! share a header, and the `for` loop is the outer one. [`Loops::at`] returns
//! the loops of one header from the outermost to the innermost.
//!
//! Discovery expects a reducible graph, where any two natural loops are
//! either nested or disjoint. Luau source always compiles to such a graph,
//! because the language has no `goto`.
//!
//! # Classification
//!
//! The prep block fixes the kind of a `for` loop. Any other loop can fit more
//! than one [`LoopKind`], so the checks run in a fixed order and the first
//! match wins:
//!
//! 1. **`repeat`**: the single latch branches back to the header on one side
//!    and leaves the loop on the other, and
//!    [`Classifier::can_represent_as_repeat_until`] accepts the loop. The
//!    latch's test becomes the `until` condition.
//! 2. **`while`**: the header is condition-only, and its [`Decision`] enters
//!    the body on one side and leaves the loop on the other. That decision is
//!    the guard. See [`Classifier::guard`].
//! 3. **Infinite**: every loop that fits none of the kinds above.
//!
//! The kind fixes the rest of the loop:
//!
//! - The lexical exit. See [`Classifier::lexical_exit`].
//! - The lexical body. It grows from the natural body along every edge until
//!   it reaches the lexical exit or a block of an enclosing loop. The guard of
//!   a `while` loop is then taken out of it. See [`Classifier::lexical_body`].
//! - The break paths. These are the natural exits other than the lexical exit.
//! - The tails. See [`Classifier::tails`].

use std::cmp::Reverse;

use super::decision::{Decision, Reducer};
use super::{Predicate, RegionGraph, single_target};
use crate::collections::{IndexMap, IndexSet};
use crate::ir::fir::folding::Folding;
use crate::ir::fir::{BlockExit, ValueId};
use crate::ir::graph::{DominatorTree, GraphView, SeseGraphView};
use crate::logging::{Diagnostics, LogLevel, LogTarget};

/// The cycle of a loop, found from the graph alone.
#[derive(Debug, Clone)]
pub(super) struct NaturalLoop {
    /// The block every backedge jumps to.
    header: usize,
    /// The blocks that jump back to the header.
    latches: IndexSet<usize>,
    /// The header and every block that can reach a latch without passing
    /// through the header.
    pub(super) body: IndexSet<usize>,
    /// Blocks outside the body reached by an edge from inside it.
    exits: IndexSet<usize>,
}

impl NaturalLoop {
    /// Builds a natural loop from its body and finds its exits.
    fn new(
        graph: &RegionGraph,
        header: usize,
        latches: IndexSet<usize>,
        body: IndexSet<usize>,
    ) -> Self {
        let exits = body
            .iter()
            .flat_map(|block| graph.successors(block))
            .filter(|target| !body.contains(*target))
            .collect();
        Self {
            header,
            latches,
            body,
            exits,
        }
    }

    /// Returns the latch if the loop has exactly one.
    fn single_latch(&self) -> Option<usize> {
        single_target(&self.latches)
    }
}

/// A loop as written in the source: its natural loop, its kind, and the
/// blocks the loop syntax covers.
#[derive(Debug, Clone)]
pub(super) struct Loop {
    /// The cycle that proves the loop exists.
    pub(super) natural: NaturalLoop,
    /// Which source loop it is, and where its condition lives.
    pub(super) kind: LoopKind,
    /// Blocks emitted inside the loop: the natural body and every block
    /// reachable from it without crossing the lexical exit, minus the guard
    /// of a `while` loop.
    pub(super) lexical_body: IndexSet<usize>,
    /// The block that runs right after the loop, which is where a `break`
    /// jumps. An infinite loop that only ends through `return` has none.
    pub(super) lexical_exit: Option<usize>,
    /// Natural exits other than the lexical exit. They are emitted inside the
    /// loop, followed by a `break` or a `return`.
    pub(super) break_paths: IndexSet<usize>,
    /// Blocks that end an iteration and still hold body statements.
    ///
    /// See [`Classifier::tails`].
    pub(super) tails: IndexSet<usize>,
}

impl Loop {
    /// Returns the block every backedge jumps to.
    pub(super) const fn header(&self) -> usize {
        self.natural.header
    }

    /// Returns the first block of the body: the guard's then target for
    /// `while`, the header otherwise.
    pub(super) const fn body_entry(&self) -> usize {
        match &self.kind {
            LoopKind::While { guard } => guard.then_target,
            _ => self.header(),
        }
    }

    /// Returns the block that a `continue` jumps to.
    ///
    /// This is the header of a pre-test loop and the latch of a post-test loop.
    /// A `for` loop whose body never reaches its latch has none, because
    /// every `continue` would reach the latch.
    pub(super) fn continue_point(&self) -> Option<usize> {
        match self.kind {
            LoopKind::While { .. } | LoopKind::Infinite => Some(self.header()),
            LoopKind::RepeatUntil { .. }
            | LoopKind::NumericFor { .. }
            | LoopKind::GenericFor { .. } => self.natural.single_latch(),
        }
    }

    /// Returns whether an edge to `target` is a `continue`.
    pub(super) fn is_continue(&self, target: usize) -> bool {
        self.continue_point() == Some(target)
    }

    /// Returns the latch whose test is the `until` condition, for `repeat` loops.
    pub(super) fn until_latch(&self) -> Option<usize> {
        match self.kind {
            LoopKind::RepeatUntil { .. } => self.natural.single_latch(),
            _ => None,
        }
    }
}

/// Which source loop a natural loop is, and what its syntax needs.
#[derive(Debug, Clone)]
pub(super) enum LoopKind {
    /// `while condition do`: the guard at the header tests the condition.
    While {
        /// The decision at the header. Its then target is the first body
        /// block and its else target is the loop exit.
        guard: Decision,
    },
    /// `repeat ... until condition`: the single latch tests the condition.
    RepeatUntil { condition: Predicate },
    /// `for variable = start, end, step do`
    NumericFor {
        variable: ValueId,
        start: ValueId,
        end: ValueId,
        step: ValueId,
        /// Exit target of the prep block, which is the lexical exit.
        ///
        /// On O1 and O2 Luau can duplicate a return-only exit block, so the
        /// latch may leave to a copy of it. The copy is then a break path that
        /// no statement reaches. Dedicated test case: controlflow37.luau
        exit: usize,
    },
    /// `for variables in values do`
    GenericFor {
        variables: Vec<ValueId>,
        values: [ValueId; 3],
        /// Exit target of the prep block, which is the lexical exit.
        exit: usize,
    },
    /// `while true do`
    Infinite,
}

/// Every loop of a graph, keyed by header.
///
/// The loops of one header are ordered from the outermost to the innermost.
#[derive(Debug)]
pub(super) struct Loops(IndexMap<usize, Vec<Loop>>);

impl Loops {
    /// Finds and classifies every loop of the graph.
    pub(super) fn analyze(
        graph: &RegionGraph,
        ipdoms: &DominatorTree<usize>,
        folding: &Folding,
        diagnostics: &Diagnostics,
    ) -> Self {
        let idoms = graph.build_idoms();
        let reachable: IndexSet<_> = graph.reverse_post_order().collect();

        let naturals = natural_loops(graph, &idoms, &reachable);
        let fors = for_loops(graph, &reachable, &naturals);

        let classifier = Classifier {
            graph,
            idoms: &idoms,
            ipdoms,
            folding,
            diagnostics,
            headers: fors
                .iter()
                .map(|(natural, _)| natural.header)
                .chain(naturals.keys().copied())
                .collect(),
        };

        // A `for` loop is always the outer one of the loops at its header,
        // so it goes in first.
        let mut loops: IndexMap<_, Vec<_>> = IndexMap::default();
        for (natural, kind) in fors {
            loops
                .entry(natural.header)
                .or_default()
                .push(classifier.classify(natural, kind));
        }
        for (header, natural) in naturals {
            let kind = classifier.loop_kind(&natural);
            loops
                .entry(header)
                .or_default()
                .push(classifier.classify(natural, kind));
        }

        debug_assert!(
            loops
                .values()
                .flatten()
                .all(|a| loops.values().flatten().all(|b| {
                    let (a, b) = (&a.natural.body, &b.natural.body);
                    a.is_disjoint(b) || a.is_subset(b) || b.is_subset(a)
                })),
            "loops must be nested or disjoint. is the CFG reducible?"
        );

        Self(loops)
    }

    /// Returns the loops headed at `header`, from the outermost to the innermost.
    pub(super) fn at(&self, header: usize) -> &[Loop] {
        self.0.get(header).map_or(&[], Vec::as_slice)
    }

    /// Returns whether any loop is headed at `block`.
    pub(super) fn is_header(&self, block: usize) -> bool {
        self.0.contains_key(block)
    }
}

/// Finds every `for` loop from its prep block.
///
/// The header is the body target of the prep block. The latch is the
/// predecessor of the header that ends in the matching loop instruction, if
/// it is reachable.
///
/// A walk back from the latch stops at the header, so it misses the body of
/// an inner loop that shares the header. The `for` loop is the outer one, so
/// its body also takes in the natural loop of its header from `naturals`.
fn for_loops(
    graph: &RegionGraph,
    reachable: &IndexSet<usize>,
    naturals: &IndexMap<usize, NaturalLoop>,
) -> Vec<(NaturalLoop, LoopKind)> {
    let mut loops = Vec::new();
    for prep in reachable.iter().filter(|&block| block != graph.exit()) {
        let (header, kind) = match &graph[prep].exit {
            BlockExit::NumericFor {
                body_edge,
                exit_edge,
                variable,
                start,
                end,
                step,
            } => (
                body_edge.target,
                LoopKind::NumericFor {
                    variable: *variable,
                    start: *start,
                    end: *end,
                    step: *step,
                    exit: exit_edge.target,
                },
            ),
            BlockExit::GenericFor {
                body_edge,
                exit_edge,
                variables,
                values,
            } => (
                body_edge.target,
                LoopKind::GenericFor {
                    variables: variables.to_vec(),
                    values: *values,
                    exit: exit_edge.target,
                },
            ),
            _ => continue,
        };

        let latch = graph
            .predecessors(header)
            .find(|&pred| reachable.contains(pred) && is_for_latch(&graph[pred].exit, header));
        let mut body = latch.map_or_else(
            || [header].into_iter().collect(),
            |latch| natural_loop_body(graph, header, latch, reachable),
        );
        if let Some(inner) = naturals.get(header) {
            body.extend(inner.body.iter());
        }
        let natural = NaturalLoop::new(graph, header, latch.into_iter().collect(), body);
        loops.push((natural, kind));
    }

    loops
}

/// Finds every natural loop from the backedges of the graph, keyed by header.
///
/// All backedges to one header form a single loop, so loops that share a
/// header, such as directly nested `repeat` loops, are merged into one. The
/// backedge of a `for` loop belongs to [`for_loops`] and is skipped here.
///
/// The loops of a reducible graph are either disjoint or nested, so the
/// natural body of an outer loop already contains every inner loop body.
fn natural_loops(
    graph: &RegionGraph,
    idoms: &DominatorTree<usize>,
    reachable: &IndexSet<usize>,
) -> IndexMap<usize, NaturalLoop> {
    let mut backedges: IndexMap<_, IndexSet<_>> = IndexMap::default();
    for latch in reachable {
        for header in graph.successors(latch) {
            if !reachable.contains(header)
                || !idoms.dominates(header, latch)
                || is_for_latch(&graph[latch].exit, header)
            {
                continue;
            }
            backedges.entry(header).or_default().insert(latch);
        }
    }

    backedges
        .into_iter()
        .map(|(header, latches)| {
            let body = latches
                .iter()
                .flat_map(|latch| natural_loop_body(graph, header, latch, reachable))
                .collect();
            (header, NaturalLoop::new(graph, header, latches, body))
        })
        .collect()
}

/// Returns whether `exit` is the loop instruction of a `for` loop headed at `header`.
fn is_for_latch(exit: &BlockExit, header: usize) -> bool {
    matches!(
        exit,
        BlockExit::NumericForLoop { body_edge, .. } | BlockExit::GenericForLoop { body_edge, .. }
            if body_edge.target == header
    )
}

/// Read-only view over the analyses that loop classification needs.
struct Classifier<'a> {
    graph: &'a RegionGraph<'a>,
    idoms: &'a DominatorTree<usize>,
    ipdoms: &'a DominatorTree<usize>,
    folding: &'a Folding,
    diagnostics: &'a Diagnostics,
    /// The header of every loop in the graph.
    headers: IndexSet<usize>,
}

impl Classifier<'_> {
    /// Works out what the source syntax of a loop covers.
    fn classify(&self, natural: NaturalLoop, kind: LoopKind) -> Loop {
        let lexical_exit = self.lexical_exit(&natural, &kind);
        let mut lexical_body = self.lexical_body(&natural, lexical_exit);
        if let LoopKind::While { guard } = &kind {
            for block in &guard.blocks {
                lexical_body.remove(block);
            }
        }

        let lp = Loop {
            break_paths: natural
                .exits
                .iter()
                .filter(|exit| lexical_exit != Some(*exit))
                .collect(),
            tails: self.tails(&natural, &kind),
            natural,
            kind,
            lexical_body,
            lexical_exit,
        };

        let trace = self.diagnostics.at(LogLevel::Trace, LogTarget::Region);
        trace.block("loop:", |trace| {
            trace.line(1, format_args!("header = {}", lp.header()));
            trace.line(1, format_args!("natural_body = {:?}", lp.natural.body));
            trace.line(1, format_args!("lexical_body = {:?}", lp.lexical_body));
            trace.line(1, format_args!("lexical_exit = {:?}", lp.lexical_exit));
            trace.line(1, format_args!("break_paths = {:?}", lp.break_paths));
            trace.line(
                1,
                format_args!("continue_point = {:?}", lp.continue_point()),
            );
            trace.line(1, format_args!("tails = {:?}", lp.tails));
            trace.line(1, format_args!("body_entry = {}", lp.body_entry()));
            trace.line(1, format_args!("until_latch = {:?}", lp.until_latch()));
        });

        lp
    }

    /// Returns the lexical loop body, given the lexical exit.
    ///
    /// The _natural_ body (from [`natural_loop_body`]) proves the cycle exists.
    /// The _lexical_ body is what the source loop actually owns. It starts from
    /// the natural body and expands to include any block reachable from inside
    /// without crossing the lexical exit. This matters when a branch inside the
    /// loop jumps forward to a block that is not part of the cycle but still
    /// executes before the loop exits.
    ///
    /// A block outside the natural body that can reach the header again
    /// without crossing the lexical exit belongs to an enclosing loop, so it
    /// is never part of the body. The virtual exit holds no code, so it is
    /// never part of the body either.
    fn lexical_body(&self, natural: &NaturalLoop, exit: Option<usize>) -> IndexSet<usize> {
        let virtual_exit = self.graph.exit();
        let mut reaches_header = IndexSet::default();
        let mut stack = vec![natural.header];
        while let Some(node) = stack.pop() {
            if exit != Some(node) && reaches_header.insert(node) {
                stack.extend(self.graph.predecessors(node));
            }
        }

        let mut body = natural.body.clone();
        let mut stack: Vec<_> = body
            .iter()
            .flat_map(|block| self.graph.successors(block))
            .collect();

        while let Some(node) = stack.pop() {
            if node == virtual_exit
                || exit == Some(node)
                || reaches_header.contains(node)
                || !body.insert(node)
            {
                continue;
            }
            stack.extend(self.graph.successors(node));
        }

        body
    }

    /// Returns the block that runs right after the loop, if there is one.
    ///
    /// - For `NumericFor` and `GenericFor` it is the exit of the prep block.
    /// - For `RepeatUntil` it is the non-header successor of the single latch.
    /// - For `While` it is the else target of the guard.
    /// - For `Infinite` it is the block from [`Classifier::infinite_exit`].
    fn lexical_exit(&self, natural: &NaturalLoop, kind: &LoopKind) -> Option<usize> {
        match kind {
            LoopKind::NumericFor { exit, .. } | LoopKind::GenericFor { exit, .. } => Some(*exit),
            LoopKind::RepeatUntil { .. } => {
                let latch = natural
                    .single_latch()
                    .expect("`repeat` loops have a single latch");
                self.graph
                    .successors(latch)
                    .find(|target| *target != natural.header)
            }
            LoopKind::While { guard } => Some(guard.else_target),
            LoopKind::Infinite => self.infinite_exit(natural),
        }
    }

    /// Returns the tails of the loop.
    ///
    /// A tail ends an iteration and still holds body statements, so it is
    /// emitted as part of the body. The tails of a `while` or infinite loop
    /// are its latches other than the header. A `repeat` loop has none,
    /// because its latch is the `until` latch. A `for` loop has none either,
    /// because its latch holds only the loop instruction.
    fn tails(&self, natural: &NaturalLoop, kind: &LoopKind) -> IndexSet<usize> {
        match kind {
            LoopKind::While { .. } | LoopKind::Infinite => natural
                .latches
                .iter()
                .filter(|latch| *latch != natural.header)
                .collect(),
            LoopKind::NumericFor { .. } | LoopKind::GenericFor { .. } => {
                debug_assert!(
                    natural
                        .single_latch()
                        .is_none_or(|latch| self.graph[latch].instrs.is_empty()),
                    "the latch of a `for` loop holds only the loop instruction"
                );
                IndexSet::default()
            }
            LoopKind::RepeatUntil { .. } => IndexSet::default(),
        }
    }

    /// Returns the source syntax of a loop that no prep block starts, judged
    /// by its branch placement.
    fn loop_kind(&self, natural: &NaturalLoop) -> LoopKind {
        let trace = self.diagnostics.at(LogLevel::Trace, LogTarget::Region);
        trace.line(0, format_args!("loop_kind: natural = {:?}", natural));

        // If the latch condition has one edge back to the header and one edge out,
        // this is a post-test loop. The latch owns the condition.
        if let Some(latch) = natural.single_latch()
            && let BlockExit::Branch {
                condition,
                then_edge,
                else_edge,
            } = &self.graph[latch].exit
            && (then_edge.target == natural.header) ^ (else_edge.target == natural.header)
        {
            let condition = Predicate::Value {
                value: *condition,
                block: latch,
            };
            let condition = if then_edge.target == natural.header {
                condition.invert()
            } else {
                condition
            };

            let loop_exit = if then_edge.target == natural.header {
                else_edge.target
            } else {
                then_edge.target
            };

            if self.can_represent_as_repeat_until(natural, loop_exit) {
                trace.line(1, format_args!("kind = RepeatUntil({})", condition));
                return LoopKind::RepeatUntil { condition };
            }
        }

        if let Some(guard) = self.guard(natural) {
            trace.line(1, format_args!("kind = While({})", guard.predicate));
            return LoopKind::While { guard };
        }

        trace.line(1, format_args!("kind = Infinite"));
        LoopKind::Infinite
    }

    /// Returns the guard of a `while` loop, if the loop has one.
    ///
    /// The guard is the [`Decision`] at the header when the header is
    /// condition-only and the decision enters the body on one side and leaves
    /// the loop on the other. It may only hold blocks of the natural body
    /// that are neither a loop header nor a latch. The returned guard enters
    /// the body at its then target.
    fn guard(&self, natural: &NaturalLoop) -> Option<Decision> {
        if !self.folding.is_condition_only(natural.header) {
            return None;
        }

        let reducer = Reducer {
            graph: self.graph,
            folding: self.folding,
            can_merge: |block| {
                natural.body.contains(block)
                    && !self.headers.contains(block)
                    && !natural.latches.contains(block)
            },
        };
        let guard = reducer.build(natural.header)?;

        match (
            natural.body.contains(guard.then_target),
            natural.body.contains(guard.else_target),
        ) {
            (true, false) => Some(guard),
            (false, true) => Some(guard.inverted()),
            _ => None,
        }
    }

    /// Returns whether the loop can be represented as a `repeat until` loop.
    ///
    /// `loop_exit` is the target of the latch that leaves the loop. The loop
    /// can be a `repeat` loop when all of these hold:
    /// 1. It has exactly one latch.
    /// 2. Every successor of the header lies in the natural body. A header
    ///    that is also the latch skips this check, because its exit is the
    ///    `until` test itself.
    /// 3. It has exactly one natural exit, or `loop_exit` holds no
    ///    instructions.
    fn can_represent_as_repeat_until(&self, natural: &NaturalLoop, loop_exit: usize) -> bool {
        let Some(latch) = natural.single_latch() else {
            return false;
        };

        if natural.header != latch
            && self
                .graph
                .successors(natural.header)
                .any(|target| !natural.body.contains(target))
        {
            return false;
        }

        if natural.exits.len() == 1 {
            return true;
        }

        self.graph[loop_exit].instrs.is_empty()
    }

    /// Returns the block that a `break` of an infinite loop jumps to, if the
    /// loop has one.
    ///
    /// An infinite loop has no condition that names its exit, so the layout
    /// decides. Luau emits the code that follows a loop right after the loop
    /// body. A `return` inside the body, and any statements before a `break`,
    /// lie within the body. When the loop is the last statement in the body
    /// of a `while` or infinite loop, a `break` jumps back to the header of
    /// that outer loop, which comes before the body.
    ///
    /// The exit is one of these blocks that the natural exits reach and that
    /// leaves the lexical body closed. The body is closed when every edge out
    /// of it goes to the exit or to the virtual exit. Among those blocks the
    /// exit is the one that post-dominates the most natural exits, because
    /// every `break` and the end of the loop jump to it. When several blocks
    /// tie, the exit is the nearest one, which lies deepest in the
    /// post-dominator tree. The layout settles any tie after that. When no
    /// block qualifies, every way out of the loop is a `return`.
    fn infinite_exit(&self, natural: &NaturalLoop) -> Option<usize> {
        let virtual_exit = self.graph.exit();
        let last = natural.body.iter().max()?;

        let mut reached = IndexSet::default();
        let mut stack: Vec<_> = natural.exits.iter().collect();
        while let Some(node) = stack.pop() {
            if node == virtual_exit || natural.body.contains(node) || !reached.insert(node) {
                continue;
            }
            stack.extend(self.graph.successors(node));
        }

        let mut candidates: Vec<_> = reached
            .into_iter()
            .filter(|&block| {
                block > last
                    || (self.headers.contains(block) && self.idoms.dominates(block, natural.header))
            })
            .collect();
        candidates.sort_unstable_by_key(|&block| {
            let reached_by = natural
                .exits
                .iter()
                .filter(|&exit| self.ipdoms.dominates(block, exit))
                .count();
            let depth = std::iter::successors(Some(block), |&node| self.ipdoms.idom(node)).count();
            (Reverse(reached_by), Reverse(depth), block)
        });
        candidates.into_iter().find(|&exit| {
            let body = self.lexical_body(natural, Some(exit));
            body.iter()
                .flat_map(|block| self.graph.successors(block))
                .all(|target| target == exit || target == virtual_exit || body.contains(target))
        })
    }
}

/// Returns the natural loop body of one backedge, including `header`.
///
/// The body is found by walking predecessors back from `latch` until
/// `header` is reached.
fn natural_loop_body(
    graph: &RegionGraph,
    header: usize,
    latch: usize,
    reachable: &IndexSet<usize>,
) -> IndexSet<usize> {
    let mut body = IndexSet::default();
    body.insert(header);

    let mut stack = vec![latch];
    while let Some(node) = stack.pop() {
        if !reachable.contains(node) {
            continue;
        }

        if body.insert(node) {
            for pred in graph.predecessors(node) {
                if reachable.contains(pred) {
                    stack.push(pred);
                }
            }
        }
    }

    body
}
