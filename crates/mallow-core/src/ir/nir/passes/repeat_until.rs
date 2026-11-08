//! Turns an infinite loop that ends in its exit test into a `repeat` loop.
//!
//! The region structurer emits every post-test loop other than a `for` loop
//! as an infinite loop, because that form is valid for every shape of exits.
//! This pass turns the following loop:
//!
//! ```text
//! while true do
//!     S
//!     if c then
//!         break
//!     end
//! end
//! ```
//!
//! into:
//!
//! ```text
//! repeat
//!     S
//! until c
//! ```
//!
//! The two loops only behave the same when `S` holds no `continue` of this
//! loop. A `continue` in the first loop skips `c`, and a `continue` in a
//! `repeat` loop runs it. Luau also rejects a `repeat` loop where a
//! `continue` jumps over a local that the `until` condition uses. A
//! `continue` inside a nested loop belongs to that loop, so it does not
//! count.

use crate::ir::nir::visitor::{VisitorMut, walk_region_mut};
use crate::ir::nir::{Constant, Expr, Function, Region};

pub(super) fn run(function: &mut Function) -> bool {
    let mut rewriter = Rewriter::default();
    rewriter.visit_function(function);
    rewriter.changed
}

#[derive(Default)]
struct Rewriter {
    changed: bool,
}

impl VisitorMut for Rewriter {
    fn visit_region(&mut self, region: &mut Region) {
        walk_region_mut(self, region);

        let Region::While { condition, body } = region else {
            return;
        };
        if !matches!(condition, Expr::Constant(Constant::Bool(true))) || has_continue(body) {
            return;
        }
        let Some(condition) = take_exit_test(body) else {
            return;
        };

        let body = std::mem::replace(body.as_mut(), Region::Sequence(Vec::new()));
        *region = Region::RepeatUntil {
            condition,
            body: Box::new(body),
        };
        self.changed = true;
    }
}

/// Removes the `if c then break end` that ends `body` and returns `c`.
/// Returns `None` and leaves `body` unchanged when `body` ends in anything
/// else.
fn take_exit_test(body: &mut Region) -> Option<Expr> {
    match body {
        Region::If {
            condition,
            then_branch,
            else_branch: None,
        } if matches!(then_branch.as_ref(), Region::Break) => {
            let condition = condition.clone();
            *body = Region::Sequence(Vec::new());
            Some(condition)
        }
        Region::Sequence(nodes) => nodes.last_mut().and_then(take_exit_test),
        _ => None,
    }
}

/// Returns whether `region` holds a `continue` of the loop whose body it is.
fn has_continue(region: &Region) -> bool {
    match region {
        Region::Continue => true,
        Region::Sequence(nodes) => nodes.iter().any(has_continue),
        Region::If {
            then_branch,
            else_branch,
            ..
        } => has_continue(then_branch) || else_branch.as_deref().is_some_and(has_continue),
        Region::Block { .. }
        | Region::While { .. }
        | Region::RepeatUntil { .. }
        | Region::NumericFor { .. }
        | Region::GenericFor { .. }
        | Region::Break
        | Region::Return(_) => false,
    }
}
