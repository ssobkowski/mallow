use std::collections::VecDeque;

use anyhow::{Result, ensure};
use id_arena::Arena;
use smallvec::{SmallVec, smallvec};

use crate::collections::{ArenaSet, IndexMap, IndexSet};
use crate::il::Proto;
use crate::ir::fir::cflow::{RawBlock, RawBlockExit, build_raw_from_proto};
use crate::ir::fir::ssa::{Input, Phi};
use crate::ir::fir::{
    self as ir, Block, BlockExit, Capture, ControlFlowGraph, DebugBinding, Edge, Value, ValueId,
};
use crate::ir::graph::{GraphView as _, GraphViewMut as _};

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

/// Folds a diamond whose arms only compute a value into one
/// [Select](ir::Instr::Select) instruction.
pub(super) fn fold_select_diamonds(cfg: ControlFlowGraph<Block>) -> ControlFlowGraph<Block> {
    // Luau writes a comparison used as a value with a conditional jump into
    // the pair `LOADB R false +1` and `LOADB R true`. It writes an
    // if-expression such as `if c then {} else not x` with the same shape.
    // After lifting, each arm computes one value and passes it to the same
    // join. This folds the diamond when both arms are side-effect free, as
    // described in [`ir::Instr::is_side_effect_free`]. Running such an arm on
    // the path that did not take it changes nothing the program can see, so
    // the head can run both arms.
    //
    // Under normal circumstances such shapes are handled fine, through
    // the `folding` module. However, because LOADB can jump on its own,
    // it creates more blocks. Because `folding` does not work cross-block,
    // this effectively forces the region structurer to later (possibly)
    // miss some conditions or decisions and duplicate blocks as a result.
    //
    // ```text
    // bb1(%v9, %v20):
    //     %v7 = copy %v3
    //     %v8 = const 5
    //     %v10 = lt %v9, %v8
    //     branch %v10, bb3, bb2
    //
    // bb2:
    //     %v11 = const false
    //     jump bb4(%v11)
    //
    // bb3:
    //     %v12 = const true
    //     fallthrough bb4(%v12)
    //
    // bb4(%v13):
    //     %q2 = pack [%v13]
    //     %q3 = call %v7(%q2)
    //     %v15 = project %q3, 0
    //     branch %v15, bb5, bb9
    // ```
    //
    // Above FIR snippet is somewhat equivalent to this:
    //
    // ```luau
    // if v7(v9 < 5) then
    // ```
    //
    // If this were to appear as a loop guard, it wouldn't be structured
    // prettily. The intended shape after this transformation is:
    //
    // ```text
    // bb1(%v9, %v20):
    //     %v7 = copy %v3
    //     %v8 = const 5
    //     %v10 = lt %v9, %v8
    //     %v11 = const false
    //     %v12 = const true
    //     %v13 = select %v10, %v12, %v11
    //     %q2 = pack [%v13]
    //     %q3 = call %v7(%q2)
    //     %v15 = project %q3, 0
    //     branch %v15, bb5, bb9
    // ```
    //
    // The diamond was replaced with a single select.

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

/// A diamond found by [`fold_select_diamonds`].
struct SelectDiamond {
    head: usize,
    then_arm: SelectArm,
    else_arm: SelectArm,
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
        let then_arm = SelectArm::find(blocks, predecessors, head, then_edge.target)?;
        let else_arm = SelectArm::find(blocks, predecessors, head, else_edge.target)?;

        let join = then_arm.join;
        let join_predecessors = &predecessors[join];
        let is_diamond = then_arm.block != else_arm.block
            && else_arm.join == join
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
    /// defined by a select over the values of the two arms.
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

/// An arm of a [`SelectDiamond`]. It computes the value it passes to the
/// join, such as a lifted `LOADB`.
struct SelectArm {
    block: usize,
    out: ValueId,
    join: usize,
}

impl SelectArm {
    /// Returns the arm at `block` if it only runs side-effect free
    /// instructions and passes one value on, and `head` is the only way
    /// into it.
    fn find(
        blocks: &[Option<Block>],
        predecessors: &[SmallVec<[usize; 2]>],
        head: usize,
        block: usize,
    ) -> Option<Self> {
        let arm = blocks[block].as_ref()?;
        let (BlockExit::Jump(edge) | BlockExit::Fallthrough(edge)) = &arm.exit else {
            return None;
        };
        let [out] = edge.params.as_slice() else {
            return None;
        };

        let is_arm = predecessors[block].as_slice() == [head]
            && arm.params.is_empty()
            && arm.outputs.is_empty()
            && arm.instrs.iter().all(ir::Instr::is_side_effect_free);

        is_arm.then_some(Self {
            block,
            out: *out,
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

/// Builds a control flow graph of raw blocks of a Proto.
pub(super) fn build_cfg(proto: &Proto) -> Result<ControlFlowGraph<RawBlock<'_>>> {
    let raw_blocks = reachable_raw_blocks(proto)?;
    Ok(ControlFlowGraph::from_nodes_and_exits(
        raw_blocks.into_iter().map(|block| {
            let targets = block.exit.targets();
            (block, targets)
        }),
    ))
}

/// Where each [`Value`] ended up after SSA is sealed. A value either forwards
/// to the value it aliases, or it was removed along with a dead close load.
pub(super) struct Rewrites {
    /// Trivial Phis and the values they stand for.
    aliases: IndexMap<ValueId, ValueId>,
    /// Close loads that no one reads.
    removed: ArenaSet<Value>,
}

impl Rewrites {
    /// Returns the value that stands in for `value`, or `None` when it was removed.
    fn resolve(&self, value: ValueId) -> Option<ValueId> {
        let value = resolve_alias(value, &self.aliases);
        (!self.removed.contains(value)).then_some(value)
    }

    /// Points every binding at the values that survived, in index order.
    pub(super) fn apply_to_bindings(&self, bindings: &mut [DebugBinding]) {
        for binding in bindings {
            binding.values = binding
                .values
                .iter()
                .filter_map(|&value| self.resolve(value))
                .collect();
            binding.values.sort_unstable_by_key(|value| value.index());
            binding.values.dedup();
            binding.cells.sort_unstable_by_key(|cell| cell.index());
            binding.cells.dedup();
        }
    }
}

/// Binds each [`Phi`] to edge params, resolves aliases, and drops the close
/// loads that no one reads.
///
/// Returns the entry edge and where each value ended up.
pub(super) fn seal(
    cfg: &mut ControlFlowGraph<Block>,
    phis: Vec<Phi>,
    values: &Arena<Value>,
    aliases: IndexMap<ValueId, ValueId>,
    close_loads: Vec<ValueId>,
) -> (Edge, Rewrites) {
    let entry = bind_phis(cfg, phis);
    let read = resolve_aliases(cfg, values, &aliases);

    // Closing a cell loads its value back into the register. That load is dead
    // when the register is never read again, as at the end of a scope.
    let mut removed = ArenaSet::new(values);
    removed.extend(
        close_loads
            .into_iter()
            .filter(|value| !read.contains(*value)),
    );
    for block in cfg.items_mut() {
        block.instrs.retain(
            |instr| !matches!(instr, ir::Instr::LoadCell { out, .. } if removed.contains(*out)),
        );
    }

    (entry, Rewrites { aliases, removed })
}
