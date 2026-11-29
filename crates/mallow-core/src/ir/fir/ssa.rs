use std::collections::BTreeSet;

use id_arena::Arena;

use super::{Value, ValueId};
use crate::collections::{IndexMap, IndexSet};
use crate::ir::graph::GraphView;

/// One value flowing into a [`Phi`].
pub enum Input {
    /// This value comes from the entry block (e.g. from a function param).
    Entry(ValueId),
    /// This value comes from a predecessor block.
    Predecessor(usize, ValueId),
}

/// A value that merges one register across the edges into its block.
pub struct Phi {
    /// Block that takes the value as a parameter.
    pub block: usize,
    /// The merged value.
    pub value: ValueId,
    /// Values the edges into the block pass for it.
    pub inputs: Vec<Input>,
}

impl Input {
    fn value(&self) -> ValueId {
        match self {
            Input::Entry(value) => *value,
            Input::Predecessor(_, value) => *value,
        }
    }
}

/// How far the inputs of a Phi have been read.
enum Inputs {
    /// The register to read from every predecessor once they are all filled.
    Pending(u8),
    /// The values read from the edges into the block.
    Read(Vec<Input>),
}

/// A Phi while SSA is under construction.
struct PendingPhi {
    /// Block that takes the Phi as a parameter.
    block: usize,
    /// The inputs of the Phi.
    inputs: Inputs,
}

/// Builds immutable value versions for physical registers.
pub struct Ssa<'g, G> {
    /// Register versions stored as contiguous block rows.
    registers: Box<[Option<ValueId>]>,
    /// Registers allocated at the entry.
    entry_registers: Box<[Option<ValueId>]>,
    /// Number of register slots in each block row.
    register_count: usize,
    /// Control-flow graph that owns the block indices.
    graph: &'g G,
    /// Values allocated while constructing SSA.
    values: Arena<Value>,
    /// Trivial Phi values mapped to their surviving values.
    aliases: IndexMap<ValueId, ValueId>,
    /// Every Phi that has not been removed as trivial.
    phis: IndexMap<ValueId, PendingPhi>,
    /// Phi values that read each value.
    phi_uses: IndexMap<ValueId, BTreeSet<ValueId>>,
    /// Whether each block has received all local writes.
    filled_blocks: IndexSet<usize>,
}

impl<'g, G: GraphView<Node = usize>> Ssa<'g, G> {
    /// Creates empty SSA state sized to the function's declared registers.
    pub fn new(graph: &'g G, register_count: u8) -> Self {
        let block_count = graph.len();
        let register_count = register_count as usize;
        let register_slots = block_count
            .checked_mul(register_count)
            .expect("SSA register state size overflow");

        Self {
            registers: vec![None; register_slots].into_boxed_slice(),
            entry_registers: vec![None; register_count].into_boxed_slice(),
            register_count,
            graph,
            values: Arena::new(),
            aliases: IndexMap::default(),
            phis: IndexMap::default(),
            phi_uses: IndexMap::default(),
            filled_blocks: IndexSet::with_capacity(block_count),
        }
    }

    /// Allocates an immutable value identity.
    #[must_use]
    pub fn alloc(&mut self) -> ValueId {
        self.values.alloc(Value::default())
    }

    /// Stores a register value at the entry block, without creating
    /// a "SSA Identity" for it yet.
    pub fn write_entry(&mut self, reg: u8, value: ValueId) {
        self.record_register(reg, value);
        self.entry_registers[reg as usize] = Some(value);
    }

    /// Writes one register version in one block.
    pub fn write_reg(&mut self, block: usize, reg: u8, value: ValueId) {
        self.record_register(reg, value);
        let index = self.register_index(block, reg);
        self.registers[index] = Some(value);
    }

    /// Records the register that first held a value.
    ///
    /// A version read from a predecessor is written again into the same
    /// register of the reading block, so only the first write is kept.
    fn record_register(&mut self, reg: u8, value: ValueId) {
        self.values[value].register.get_or_insert(reg);
    }

    /// Reads one register version in one block.
    #[must_use]
    pub fn read_reg(&mut self, block: usize, reg: u8) -> ValueId {
        let index = self.register_index(block, reg);
        if let Some(value) = self.registers[index] {
            value
        } else {
            self.read_reg_recursive(block, reg)
        }
    }

    /// Marks one block complete for sealed SSA construction.
    pub fn mark_filled(&mut self, block: usize) {
        self.filled_blocks.insert(block);
    }

    /// Completes SSA.
    ///
    /// # Returns
    ///
    /// Returns a tuple of:
    /// - The values allocated during SSA construction.
    /// - The Phi value aliases.
    /// - The surviving Phi values, ordered by block and then by value. Their
    ///   inputs are resolved through the aliases.
    #[must_use]
    pub fn finish(mut self) -> (Arena<Value>, IndexMap<ValueId, ValueId>, Vec<Phi>) {
        self.seal_blocks();
        self.remove_remaining_trivial_phis();
        let mut phis: Vec<_> = std::mem::take(&mut self.phis)
            .into_iter()
            .map(|(value, state)| {
                let Inputs::Read(inputs) = state.inputs else {
                    unreachable!("every Phi is sealed");
                };
                Phi {
                    block: state.block,
                    value,
                    inputs: inputs
                        .into_iter()
                        .map(|input| match input {
                            Input::Entry(input) => Input::Entry(self.resolve(input)),
                            Input::Predecessor(predecessor, input) => {
                                Input::Predecessor(predecessor, self.resolve(input))
                            }
                        })
                        .collect(),
                }
            })
            .collect();
        phis.sort_by_key(|phi| (phi.block, phi.value));

        (self.values, self.aliases, phis)
    }

    /// Returns the flat state index for one register in one block.
    fn register_index(&self, block: usize, reg: u8) -> usize {
        assert!(block < self.graph.len(), "SSA block index out of range");
        let reg = reg as usize;
        assert!(
            reg < self.register_count,
            "register R{reg} exceeds max stack size {}",
            self.register_count
        );
        block * self.register_count + reg
    }

    /// Resolves one value through trivial Phi aliases.
    fn resolve(&self, mut value: ValueId) -> ValueId {
        while let Some(&alias) = self.aliases.get(value) {
            value = alias;
        }
        value
    }

    /// Recursively reads one register and creates a Phi when needed.
    #[must_use]
    fn read_reg_recursive(&mut self, block: usize, reg: u8) -> ValueId {
        let predecessors: Vec<_> = self.graph.predecessors(block).collect();
        if predecessors.is_empty() {
            // No predecessors = MIGHT be the entry block.
            if let Some(value) = self.entry_registers[reg as usize] {
                return value;
            }
            return self.alloc();
        }

        if predecessors
            .iter()
            .any(|&predecessor| !self.filled_blocks.contains(predecessor))
        {
            // The Phi stays pending until `seal_blocks` reads its inputs.
            return self.alloc_phi(block, reg);
        }

        // The entry block is also entered by the function itself. When it
        // heads a loop with one latch, that latch is its only predecessor, and
        // every block of the loop has one predecessor. Reading through the
        // latch would walk that cycle forever, so the entry block always gets
        // a Phi, which also takes the entry value as an input.
        if predecessors.len() == 1 && block != self.graph.entry() {
            let value = self.read_reg(predecessors[0], reg);
            self.write_reg(block, reg, value);
            return value;
        }

        let phi = self.alloc_phi(block, reg);
        self.seal_phi(phi, block, reg)
    }

    /// Allocates a Phi for one register in one block, with its inputs pending.
    fn alloc_phi(&mut self, block: usize, reg: u8) -> ValueId {
        let phi = self.alloc();
        self.write_reg(block, reg, phi);
        self.phis.insert(
            phi,
            PendingPhi {
                block,
                inputs: Inputs::Pending(reg),
            },
        );
        phi
    }

    /// Reads the inputs of one pending Phi and removes the Phi when it is
    /// trivial.
    ///
    /// Returns the surviving value.
    fn seal_phi(&mut self, phi: ValueId, block: usize, reg: u8) -> ValueId {
        let inputs = self.read_inputs(block, reg);
        self.record_inputs(phi, inputs);
        self.remove_trivial_phi(phi)
    }

    /// Reads one register from every predecessor.
    fn read_inputs(&mut self, block: usize, reg: u8) -> Vec<Input> {
        let mut inputs = Vec::new();

        if block == self.graph.entry()
            && let Some(value) = self.entry_registers[reg as usize]
        {
            inputs.push(Input::Entry(value));
        }
        inputs.extend(
            self.graph.predecessors(block).map(|predecessor| {
                Input::Predecessor(predecessor, self.read_reg(predecessor, reg))
            }),
        );

        inputs
    }

    /// Records the inputs and reverse uses of one Phi.
    fn record_inputs(&mut self, phi: ValueId, inputs: Vec<Input>) {
        for input in &inputs {
            self.phi_uses
                .entry(self.resolve(input.value()))
                .or_default()
                .insert(phi);
        }
        self.phis.get_mut(phi).expect("Phi is allocated").inputs = Inputs::Read(inputs);
    }

    /// Removes one trivial Phi and revisits dependent Phi values.
    fn remove_trivial_phi(&mut self, phi: ValueId) -> ValueId {
        // A pending Phi stays until its inputs are read. A removed Phi
        // resolves to its replacement.
        let Some(PendingPhi {
            inputs: Inputs::Read(inputs),
            ..
        }) = self.phis.get(phi)
        else {
            return self.resolve(phi);
        };

        let mut same = None;
        for input in inputs {
            let input = self.resolve(input.value());
            if input == phi || Some(input) == same {
                continue;
            }
            if same.is_some() {
                return phi;
            }
            same = Some(input);
        }

        let replacement = same.unwrap_or_else(|| self.alloc());
        self.phis.remove(phi);
        self.aliases.insert(phi, replacement);

        if let Some(uses) = self.phi_uses.remove(phi) {
            let active_uses: Vec<_> = uses
                .into_iter()
                .filter(|use_value| !self.aliases.contains_key(use_value))
                .collect();
            self.phi_uses
                .entry(replacement)
                .or_default()
                .extend(active_uses.iter().copied());
            for use_value in active_uses {
                self.remove_trivial_phi(use_value);
            }
        }
        replacement
    }

    /// Revisits every surviving Phi after incomplete Phi values are sealed.
    fn remove_remaining_trivial_phis(&mut self) {
        let phis: Vec<_> = self.phis.keys().copied().collect();
        for phi in phis {
            if !self.aliases.contains_key(phi) {
                self.remove_trivial_phi(phi);
            }
        }
    }

    /// Completes Phi values created before all predecessors were filled.
    fn seal_blocks(&mut self) {
        let pending: Vec<_> = self
            .phis
            .iter()
            .filter_map(|(&phi, state)| match state.inputs {
                Inputs::Pending(reg) => Some((phi, state.block, reg)),
                Inputs::Read(_) => None,
            })
            .collect();

        for (phi, block, reg) in pending {
            self.seal_phi(phi, block, reg);
        }
    }
}
