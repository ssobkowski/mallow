//! SSA destruction of NIR functions.
//!
//! Materialization gives every FIR value its own local. Destruction decides
//! which of those locals share one source local, in two steps.
//!
//! First, locals with the same [`Local::source`] become one local. A source
//! joins the values which FIR block parameters merge where control flow meets.
//!
//! Second, locals of one register become one local, as described in
//! [`coalesce`]. The Luau compiler keeps a variable in one register for its
//! whole scope, and an assignment such as `a = f(a)` writes the new value into
//! that register. SSA keeps such versions apart until control flow meets, so
//! this step joins the versions written in straight-line code.
//!
//! [`Local::source`]: super::Local::source

mod liveness;

use liveness::Liveness;

use super::visitor::{Visitor, VisitorMut};
use super::{Capture, Function, LocalId, Place, Region, Stmt};
use crate::collections::{HashMap, IndexMap, IndexSet};

/// Maps every local onto the source local that stores it.
pub(crate) fn destroy_ssa(function: &mut Function) {
    unify_sources(function);
    coalesce(function);
}

/// Makes the locals of one source storage use a single local.
fn unify_sources(function: &mut Function) {
    let mut locals_by_source = HashMap::default();
    let replacements: IndexMap<_, _> = function
        .locals
        .iter()
        .map(|(local, data)| {
            let replacement = *locals_by_source.entry(data.source).or_insert(local);
            (local, replacement)
        })
        .collect();

    // The joined local keeps a register only when every version agrees on it.
    for (local, replacement) in &replacements {
        if function.locals[*local].register != function.locals[*replacement].register {
            function.locals[*replacement].register = None;
        }
    }

    replace_locals(function, &replacements);
}

/// Joins locals of one register into one source local.
///
/// Locals are visited in the order the emitted source first touches them. Each
/// local joins the latest group of its register that accepts it, or starts a
/// new group. A group accepts a local when:
///
/// - the local is written as a reassignment, or the group holds a parameter,
/// - no local of the group is written while the new local is live, or the
///   other way around,
/// - the scope that holds every access of the group also holds every access
///   of the new local, so the group keeps its declaration where it was, and
/// - both come from the same debug local, when debug information names one.
///
/// A write is a reassignment when it changes the variable that owns the
/// register, as [`Liveness`] describes. A register also holds new variables
/// once the scope of its variable ends, and those stay separate locals. A
/// parameter owns its register for the whole function, so every write to it
/// is a reassignment.
///
/// Some locals always keep their own source local. Loop variables are
/// declared by the loop itself. A local copied into a closure would let the
/// closure see later writes, and a local which stores a cell has accesses that
/// do not appear as local reads and writes. A local read before any write
/// reads `nil`, which a shared local would replace with another value.
fn coalesce(function: &mut Function) {
    let usage = Usage::collect(function);
    let peers = usage.peers(function);
    if peers.is_empty() {
        return;
    }
    let liveness = Liveness::build(function, &peers);

    let mut declarations: HashMap<LocalId, Vec<usize>> = HashMap::default();
    for (index, binding) in function.bindings.iter().enumerate() {
        for &local in &binding.locals {
            let indices = declarations.entry(local).or_default();
            if !indices.contains(&index) {
                indices.push(index);
            }
        }
    }

    let mut replacements: IndexMap<_, _> = function
        .locals
        .iter()
        .map(|(local, _)| (local, local))
        .collect();
    let mut changed = false;
    for locals in peers.values() {
        let mut groups: Vec<Group> = Vec::new();
        for &local in locals {
            if liveness.is_live_on_entry(local) {
                continue;
            }
            let scope = usage.accesses[local].scope;
            let declaration = declarations.get(&local).map_or(&[][..], Vec::as_slice);
            let is_reassignment = liveness.is_reassignment(local);
            let group = groups.iter_mut().rev().find(|group| {
                (is_reassignment || function.params.contains(&group.members[0]))
                    && usage.scopes.common(group.scope, scope) == group.scope
                    && same_declaration(&group.declaration, declaration)
                    && group
                        .members
                        .iter()
                        .all(|member| !liveness.interferes(*member, local))
            });
            match group {
                Some(group) => {
                    group.members.push(local);
                    if group.declaration.is_empty() {
                        group.declaration = declaration.to_vec();
                    }
                    replacements.insert(local, group.members[0]);
                    changed = true;
                }
                None => groups.push(Group {
                    members: vec![local],
                    scope,
                    declaration: declaration.to_vec(),
                }),
            }
        }
    }

    if changed {
        replace_locals(function, &replacements);
    }
}

/// Returns whether two lists of debug locals may share one source local.
///
/// An empty list means debug information names no local.
fn same_declaration(lhs: &[usize], rhs: &[usize]) -> bool {
    lhs.is_empty() || rhs.is_empty() || (lhs.len() == 1 && lhs == rhs)
}

/// Locals of one register that share one source local.
struct Group {
    /// Locals of the group in order of first access. The first one stays.
    members: Vec<LocalId>,
    /// Scope that holds every access of the group.
    scope: usize,
    /// Debug locals that the members come from.
    declaration: Vec<usize>,
}

/// Rewrites every reference to a local through `replacements`.
fn replace_locals(function: &mut Function, replacements: &IndexMap<LocalId, LocalId>) {
    let mut rewriter = LocalRewriter { replacements };
    for parameter in &mut function.params {
        rewriter.visit_local(parameter);
    }
    for local in function.cell_locals.values_mut() {
        rewriter.visit_local(local);
    }
    for binding in &mut function.bindings {
        for local in &mut binding.locals {
            rewriter.visit_local(local);
        }
        binding.locals.sort_unstable_by_key(|local| local.index());
        binding.locals.dedup();
    }
    rewriter.visit_stmts(&mut function.prologue);
    rewriter.visit_region(&mut function.body);
}

/// Rewrites local references to their replacements.
struct LocalRewriter<'a> {
    /// Replacement for every local.
    replacements: &'a IndexMap<LocalId, LocalId>,
}

impl VisitorMut for LocalRewriter<'_> {
    fn visit_local(&mut self, local: &mut LocalId) {
        *local = self.replacements[*local];
    }
}

/// Lexical scopes of the emitted source.
///
/// Scopes follow the emitter. Every branch of an `if` and every loop body
/// opens a scope, and the condition of a `repeat` loop belongs to its body.
/// Scope 0 is the function itself.
struct Scopes {
    /// Parent of every scope. The function scope has none.
    parents: Vec<Option<usize>>,
}

impl Scopes {
    /// Opens a new scope inside `parent`.
    fn push(&mut self, parent: usize) -> usize {
        self.parents.push(Some(parent));
        self.parents.len() - 1
    }

    /// Returns the innermost scope that holds both scopes.
    fn common(&self, lhs: usize, rhs: usize) -> usize {
        let mut ancestors = IndexSet::<usize>::new();
        let mut scope = Some(lhs);
        while let Some(current) = scope {
            ancestors.insert(current);
            scope = self.parents[current];
        }
        let mut scope = rhs;
        while !ancestors.contains(scope) {
            scope = self.parents[scope].expect("the function scope holds every scope");
        }
        scope
    }
}

/// How the emitted source first touches one local.
#[derive(Debug, Clone, Copy)]
struct Access {
    /// Position of the first access among all accesses.
    first: usize,
    /// Scope that holds every access.
    scope: usize,
}

/// Where the emitted source touches each local.
struct Usage {
    /// Lexical scopes of the function.
    scopes: Scopes,
    /// Accesses of every touched local.
    accesses: IndexMap<LocalId, Access>,
    /// Locals which always keep their own source local.
    pinned: IndexSet<LocalId>,
    /// Position of the next access.
    next: usize,
}

impl Usage {
    /// Walks the function in the order the emitter does.
    fn collect(function: &Function) -> Self {
        let mut usage = Self {
            scopes: Scopes {
                parents: vec![None],
            },
            accesses: IndexMap::default(),
            pinned: IndexSet::new(),
            next: 0,
        };
        for &parameter in &function.params {
            usage.touch(parameter, 0);
        }
        usage.pinned.extend(function.cell_locals.values().copied());
        usage.stmts(&function.prologue, 0);
        usage.region(&function.body, 0);
        usage
    }

    /// Groups the locals which may share a source local by register.
    ///
    /// Each list is in order of first access. Registers with a single such
    /// local are left out.
    fn peers(&self, function: &Function) -> HashMap<u8, Vec<LocalId>> {
        let mut peers: HashMap<u8, Vec<LocalId>> = HashMap::default();
        for (local, _) in &self.accesses {
            if self.pinned.contains(*local) {
                continue;
            }
            if let Some(register) = function.locals[*local].register {
                peers.entry(register).or_default().push(*local);
            }
        }
        peers.retain(|_, locals| locals.len() > 1);
        for locals in peers.values_mut() {
            locals.sort_unstable_by_key(|local| self.accesses[*local].first);
        }
        peers
    }

    /// Records one access to `local` from `scope`.
    fn touch(&mut self, local: LocalId, scope: usize) {
        let first = self.next;
        self.next += 1;
        match self.accesses.get_mut(local) {
            Some(access) => access.scope = self.scopes.common(access.scope, scope),
            None => {
                self.accesses.insert(local, Access { first, scope });
            }
        }
    }

    /// Records a loop variable, which the loop itself declares.
    fn loop_variable(&mut self, local: LocalId, scope: usize) {
        self.pinned.insert(local);
        self.touch(local, scope);
    }

    /// Records the accesses of one region.
    fn region(&mut self, region: &Region, scope: usize) {
        match region {
            Region::Block { stmts, .. } => self.stmts(stmts, scope),
            Region::Sequence(nodes) => {
                for node in nodes {
                    self.region(node, scope);
                }
            }
            Region::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.reads(scope, |reads| reads.visit_expr(condition));
                let then_scope = self.scopes.push(scope);
                self.region(then_branch, then_scope);
                if let Some(else_branch) = else_branch {
                    let else_scope = self.scopes.push(scope);
                    self.region(else_branch, else_scope);
                }
            }
            Region::While { condition, body } => {
                self.reads(scope, |reads| reads.visit_expr(condition));
                let body_scope = self.scopes.push(scope);
                self.region(body, body_scope);
            }
            Region::RepeatUntil { condition, body } => {
                let body_scope = self.scopes.push(scope);
                self.region(body, body_scope);
                self.reads(body_scope, |reads| reads.visit_expr(condition));
            }
            Region::NumericFor {
                variable,
                start,
                end,
                step,
                body,
            } => {
                self.reads(scope, |reads| {
                    reads.visit_expr(start);
                    reads.visit_expr(end);
                    reads.visit_expr(step);
                });
                let body_scope = self.scopes.push(scope);
                self.loop_variable(*variable, body_scope);
                self.region(body, body_scope);
            }
            Region::GenericFor {
                variables,
                values,
                body,
            } => {
                self.reads(scope, |reads| {
                    for value in values {
                        reads.visit_expr(value);
                    }
                });
                let body_scope = self.scopes.push(scope);
                for &variable in variables {
                    self.loop_variable(variable, body_scope);
                }
                self.region(body, body_scope);
            }
            Region::Return(values) => self.reads(scope, |reads| reads.visit_pack_expr(values)),
            Region::Continue | Region::Break => {}
        }
    }

    /// Records the accesses of statements.
    ///
    /// The value of a statement is read before its targets are written.
    fn stmts(&mut self, stmts: &[Stmt], scope: usize) {
        for stmt in stmts {
            match stmt {
                Stmt::Bind { target, value } => {
                    self.reads(scope, |reads| {
                        reads.place(target);
                        reads.visit_expr(value);
                    });
                    self.write(target, scope);
                }
                Stmt::BindMany { targets, values } => {
                    self.reads(scope, |reads| {
                        for target in targets {
                            reads.place(target);
                        }
                        reads.visit_pack_expr(values);
                    });
                    for target in targets {
                        self.write(target, scope);
                    }
                }
                Stmt::BindPack { value, .. } | Stmt::Eval { value } => {
                    self.reads(scope, |reads| reads.visit_pack_expr(value));
                }
                Stmt::OpenCell { value, .. } => {
                    self.reads(scope, |reads| reads.visit_expr(value));
                }
                Stmt::SetList { table, values, .. } => {
                    self.reads(scope, |reads| {
                        reads.visit_expr(table);
                        reads.visit_pack_expr(values);
                    });
                }
            }
        }
    }

    /// Records a write to a place when the place is a local.
    fn write(&mut self, place: &Place, scope: usize) {
        if let Place::Local(local) = place {
            self.touch(*local, scope);
        }
    }

    /// Records the locals read by whatever `visit` walks.
    fn reads(&mut self, scope: usize, visit: impl FnOnce(&mut Reads<'_>)) {
        visit(&mut Reads { usage: self, scope });
    }
}

/// Records the locals read by expressions in one scope.
struct Reads<'a> {
    usage: &'a mut Usage,
    scope: usize,
}

impl Reads<'_> {
    /// Records the locals read to find a place, without the place itself.
    fn place(&mut self, place: &Place) {
        if let Place::Table { table, key } = place {
            self.visit_expr(table);
            self.visit_expr(key);
        }
    }
}

impl Visitor for Reads<'_> {
    fn visit_capture(&mut self, _index: usize, capture: Capture) {
        if let Capture::Copy(local) = capture {
            self.usage.pinned.insert(local);
            self.visit_local(local);
        }
    }

    fn visit_local(&mut self, local: LocalId) {
        self.usage.touch(local, self.scope);
    }
}

#[cfg(test)]
mod tests {
    use id_arena::Arena;

    use super::*;
    use crate::il::ProtoId;
    use crate::ir::Debug;
    use crate::ir::fir::{self, Constant};
    use crate::ir::nir::{DebugBinding, Expr, Local, PackExpr};
    use crate::operator::BinOp;

    /// Builds one NIR function by hand.
    struct Fixture {
        /// FIR values that give every local its own source.
        values: Arena<fir::Value>,
        function: Function,
    }

    impl Fixture {
        fn new() -> Self {
            Self {
                values: Arena::new(),
                function: Function {
                    id: ProtoId(0),
                    debug: Debug::default(),
                    bindings: Box::default(),
                    locals: Arena::new(),
                    packs: Arena::new(),
                    params: Vec::new(),
                    is_vararg: false,
                    upvalues: Vec::new(),
                    cell_locals: IndexMap::default(),
                    prologue: Vec::new(),
                    body: Region::Sequence(Vec::new()),
                },
            }
        }

        /// Adds a local with its own source, held by `register`.
        fn local(&mut self, register: u8) -> LocalId {
            let source = self.values.alloc(fir::Value::default());
            self.function.locals.alloc(Local {
                source,
                register: Some(register),
            })
        }

        /// Adds a parameter held by `register`.
        fn param(&mut self, register: u8) -> LocalId {
            let local = self.local(register);
            self.function.params.push(local);
            local
        }

        /// Runs SSA destruction on `body` and returns the resulting body.
        fn destroy(mut self, body: Region) -> Region {
            self.function.body = body;
            destroy_ssa(&mut self.function);
            self.function.body
        }
    }

    fn read(local: LocalId) -> Expr {
        Expr::Local(local)
    }

    fn number(value: i64) -> Expr {
        Expr::Constant(Constant::Integer(value))
    }

    fn add(lhs: Expr, rhs: Expr) -> Expr {
        Expr::Binary {
            lhs: Box::new(lhs),
            op: BinOp::Add,
            rhs: Box::new(rhs),
        }
    }

    fn bind(local: LocalId, value: Expr) -> Stmt {
        Stmt::Bind {
            target: Place::Local(local),
            value,
        }
    }

    fn block(stmts: Vec<Stmt>) -> Region {
        Region::Block { origin: 0, stmts }
    }

    fn ret(values: Vec<Expr>) -> Region {
        Region::Return(PackExpr::Values {
            head: values,
            tail: None,
        })
    }

    fn sequence(regions: Vec<Region>) -> Region {
        Region::Sequence(regions)
    }

    /// `a = a + b` while `b` still lives in a higher register reuses `a`.
    #[test]
    fn reassignment_below_live_register_joins() {
        let mut fixture = Fixture::new();
        let a0 = fixture.local(0);
        let b = fixture.local(1);
        let a1 = fixture.local(0);
        let body = fixture.destroy(sequence(vec![
            block(vec![
                bind(a0, number(1)),
                bind(b, number(2)),
                bind(a1, add(read(a0), read(b))),
            ]),
            ret(vec![read(a1), read(b)]),
        ]));

        let expected = sequence(vec![
            block(vec![
                bind(a0, number(1)),
                bind(b, number(2)),
                bind(a0, add(read(a0), read(b))),
            ]),
            ret(vec![read(a0), read(b)]),
        ]);
        assert_eq!(body, expected);
    }

    /// A write to the topmost register may start a new variable once the old
    /// one went out of scope, so both stay separate.
    #[test]
    fn topmost_register_keeps_new_local() {
        let mut fixture = Fixture::new();
        let a = fixture.local(0);
        let b = fixture.local(0);
        let input = sequence(vec![
            block(vec![bind(a, number(1)), bind(b, read(a))]),
            ret(vec![read(b)]),
        ]);
        assert_eq!(fixture.destroy(input.clone()), input);
    }

    /// Every write to a parameter reassigns it.
    #[test]
    fn parameter_absorbs_its_register() {
        let mut fixture = Fixture::new();
        let p = fixture.param(0);
        let p1 = fixture.local(0);
        let body = fixture.destroy(sequence(vec![
            block(vec![bind(p1, add(read(p), number(1)))]),
            ret(vec![read(p1)]),
        ]));

        let expected = sequence(vec![
            block(vec![bind(p, add(read(p), number(1)))]),
            ret(vec![read(p)]),
        ]);
        assert_eq!(body, expected);
    }

    /// A local that is still read after the other is written keeps its own
    /// storage, even when the write is a proven reassignment.
    #[test]
    fn overlapping_lifetimes_stay_apart() {
        let mut fixture = Fixture::new();
        let a0 = fixture.local(0);
        let b = fixture.local(1);
        let a1 = fixture.local(0);
        let input = sequence(vec![
            block(vec![
                bind(a0, number(1)),
                bind(b, number(2)),
                bind(a1, read(b)),
            ]),
            ret(vec![read(a0), read(a1), read(b)]),
        ]);
        assert_eq!(fixture.destroy(input.clone()), input);
    }

    /// A local declared inside a branch never takes in a later local outside
    /// of it, since that would move its declaration out of the branch.
    #[test]
    fn inner_scope_does_not_take_outer_local() {
        let mut fixture = Fixture::new();
        let b = fixture.local(1);
        let a0 = fixture.local(0);
        let a1 = fixture.local(0);
        let input = sequence(vec![
            block(vec![bind(b, number(1))]),
            Region::If {
                condition: read(b),
                then_branch: Box::new(block(vec![bind(a0, read(b))])),
                else_branch: None,
            },
            block(vec![bind(a1, read(b))]),
            ret(vec![read(a1), read(b)]),
        ]);
        assert_eq!(fixture.destroy(input.clone()), input);
    }

    /// Locals named by different debug locals stay apart.
    #[test]
    fn different_debug_locals_stay_apart() {
        let mut fixture = Fixture::new();
        let a0 = fixture.local(0);
        let b = fixture.local(1);
        let a1 = fixture.local(0);
        fixture.function.bindings = vec![
            DebugBinding {
                locals: vec![a0],
                cells: Vec::new(),
            },
            DebugBinding {
                locals: vec![a1],
                cells: Vec::new(),
            },
        ]
        .into_boxed_slice();
        let input = sequence(vec![
            block(vec![
                bind(a0, number(1)),
                bind(b, number(2)),
                bind(a1, add(read(a0), read(b))),
            ]),
            ret(vec![read(a1), read(b)]),
        ]);
        assert_eq!(fixture.destroy(input.clone()), input);
    }

    /// A local copied into a closure keeps its own storage, since the closure
    /// would otherwise see later writes.
    #[test]
    fn captured_local_stays_apart() {
        let mut fixture = Fixture::new();
        let a0 = fixture.local(0);
        let b = fixture.local(1);
        let a1 = fixture.local(0);
        let input = sequence(vec![
            block(vec![
                bind(a0, number(1)),
                bind(b, number(2)),
                Stmt::Bind {
                    target: Place::Global("f".into()),
                    value: Expr::Closure {
                        proto: ProtoId(1),
                        captures: vec![Capture::Copy(a0)],
                    },
                },
                bind(a1, read(b)),
            ]),
            ret(vec![read(a1), read(b)]),
        ]);
        assert_eq!(fixture.destroy(input.clone()), input);
    }

    /// A write inside a `for` body to a register below the loop reassigns an
    /// outer variable, even when nothing above it is live.
    #[test]
    fn write_below_for_loop_joins() {
        let mut fixture = Fixture::new();
        let tag0 = fixture.local(0);
        let i = fixture.local(4);
        let tag1 = fixture.local(0);
        let loop_over = |tag: LocalId, read_tag: LocalId| Region::NumericFor {
            variable: i,
            start: number(1),
            end: number(3),
            step: number(1),
            body: Box::new(block(vec![
                bind(tag, read(i)),
                Stmt::Bind {
                    target: Place::Global("out".into()),
                    value: read(read_tag),
                },
            ])),
        };
        let body = fixture.destroy(sequence(vec![
            block(vec![bind(tag0, number(0))]),
            loop_over(tag1, tag1),
            ret(Vec::new()),
        ]));

        // `tag0` is dead once the loop starts, so the loop reuses it.
        let expected = sequence(vec![
            block(vec![bind(tag0, number(0))]),
            loop_over(tag0, tag0),
            ret(Vec::new()),
        ]);
        assert_eq!(body, expected);
    }
}
