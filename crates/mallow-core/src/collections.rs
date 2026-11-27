//! Hash collections using the Fx hasher, plus a bitset for dense integer keys.

use std::borrow::Borrow;
use std::fmt;
use std::iter::FusedIterator;
use std::marker::PhantomData;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Sub};

use id_arena::{Arena, ArenaBehavior, DefaultArenaBehavior, Id};
pub(crate) use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

/// A key that maps to a small dense integer.
pub trait Index: Copy {
    fn index(self) -> usize;
}

macro_rules! impl_index {
    ($($t:ty),*) => {$(
        impl Index for $t {
            fn index(self) -> usize { self.into() }
        }

        impl Index for &$t {
            fn index(self) -> usize { (*self).into() }
        }
    )*};
}
impl_index!(u8, usize);

impl<T> Index for Id<T> {
    fn index(self) -> usize {
        Id::index(&self)
    }
}

impl<T> Index for &Id<T> {
    fn index(self) -> usize {
        Id::index(self)
    }
}

/// A set of integer-like keys backed by a growable bitset.
///
/// Iteration yields the index of each key as a `usize`, in ascending order.
pub struct IndexSet<K> {
    words: Vec<u64>,
    _key: PhantomData<fn() -> K>,
}

impl<K> Clone for IndexSet<K> {
    fn clone(&self) -> Self {
        Self {
            words: self.words.clone(),
            _key: PhantomData,
        }
    }
}

impl<K> Default for IndexSet<K> {
    fn default() -> Self {
        Self {
            words: Vec::new(),
            _key: PhantomData,
        }
    }
}

impl<K> PartialEq for IndexSet<K> {
    fn eq(&self, other: &Self) -> bool {
        let (short, long) = if self.words.len() <= other.words.len() {
            (&self.words, &other.words)
        } else {
            (&other.words, &self.words)
        };
        short == &long[..short.len()] && long[short.len()..].iter().all(|&w| w == 0)
    }
}

impl<K> Eq for IndexSet<K> {}

impl<K: Index> IndexSet<K> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            words: Vec::with_capacity(cap.div_ceil(64)),
            _key: PhantomData,
        }
    }

    /// Adds `key`, returning whether it was newly inserted.
    pub fn insert(&mut self, key: K) -> bool {
        let i = key.index();
        let (word, bit) = (i / 64, 1u64 << (i % 64));
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        let new = self.words[word] & bit == 0;
        self.words[word] |= bit;
        new
    }

    /// Removes `key`, returning whether it was present.
    pub fn remove(&mut self, key: impl Index) -> bool {
        let i = key.index();
        match self.words.get_mut(i / 64) {
            Some(word) => {
                let bit = 1u64 << (i % 64);
                let had = *word & bit != 0;
                *word &= !bit;
                had
            }
            None => false,
        }
    }

    pub fn contains(&self, key: impl Index) -> bool {
        let i = key.index();
        self.words
            .get(i / 64)
            .is_some_and(|word| word & (1u64 << (i % 64)) != 0)
    }

    pub fn len(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Adds every key of `other`.
    pub fn union_with(&mut self, other: &Self) {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        for (a, b) in self.words.iter_mut().zip(&other.words) {
            *a |= b;
        }
    }

    /// Returns the keys of `self` that are not in `other`.
    pub fn difference(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (a, b) in out.words.iter_mut().zip(&other.words) {
            *a &= !b;
        }
        out
    }

    /// Returns whether every key of `self` is also in `other`.
    pub fn is_subset(&self, other: &Self) -> bool {
        let (head, tail) = self.words.split_at(self.words.len().min(other.words.len()));
        head.iter().zip(&other.words).all(|(&a, &b)| a & !b == 0) && tail.iter().all(|&w| w == 0)
    }

    /// Returns whether `self` and `other` have no key in common.
    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.words.iter().zip(&other.words).all(|(a, b)| a & b == 0)
    }

    /// Returns an iterator over the set bits.
    pub fn iter(&self) -> IndexSetIter<'_> {
        IndexSetIter::new(&self.words)
    }
}

impl<K> IntoIterator for IndexSet<K> {
    type Item = <IndexSetIntoIter as IntoIterator>::Item;
    type IntoIter = IndexSetIntoIter;

    fn into_iter(self) -> Self::IntoIter {
        IndexSetIntoIter::new(self.words)
    }
}

impl<'a, K> IntoIterator for &'a IndexSet<K> {
    type Item = <IndexSetIter<'a> as IntoIterator>::Item;
    type IntoIter = IndexSetIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        IndexSetIter::new(&self.words)
    }
}

pub struct IndexSetIter<'a> {
    words: &'a [u64],
    idx: usize,
    cur: u64,
}

impl<'a> IndexSetIter<'a> {
    fn new(words: &'a [u64]) -> Self {
        Self {
            words,
            idx: 0,
            cur: words.first().copied().unwrap_or(0),
        }
    }
}

impl Iterator for IndexSetIter<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<Self::Item> {
        while self.cur == 0 {
            self.idx += 1;
            self.cur = *self.words.get(self.idx)?;
        }
        let bit = self.cur.trailing_zeros() as usize;
        self.cur &= self.cur - 1;
        Some(self.idx * 64 + bit)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let rest: usize = self
            .words
            .get(self.idx + 1..)
            .unwrap_or(&[])
            .iter()
            .map(|w| w.count_ones() as usize)
            .sum();
        let n = self.cur.count_ones() as usize + rest;
        (n, Some(n))
    }
}

impl ExactSizeIterator for IndexSetIter<'_> {}
impl FusedIterator for IndexSetIter<'_> {}

pub struct IndexSetIntoIter {
    words: Box<[u64]>,
    idx: usize,
    cur: u64,
}

impl IndexSetIntoIter {
    fn new(words: Vec<u64>) -> Self {
        let cur = words.first().copied().unwrap_or(0);
        Self {
            words: words.into_boxed_slice(),
            idx: 0,
            cur,
        }
    }
}

impl Iterator for IndexSetIntoIter {
    type Item = usize;

    fn next(&mut self) -> Option<Self::Item> {
        while self.cur == 0 {
            self.idx += 1;
            self.cur = *self.words.get(self.idx)?;
        }
        let bit = self.cur.trailing_zeros() as usize;
        self.cur &= self.cur - 1;
        Some(self.idx * 64 + bit)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let rest: usize = self
            .words
            .get(self.idx + 1..)
            .unwrap_or(&[])
            .iter()
            .map(|w| w.count_ones() as usize)
            .sum();
        let n = self.cur.count_ones() as usize + rest;
        (n, Some(n))
    }
}

impl FusedIterator for IndexSetIntoIter {}

impl<K: Index> Extend<K> for IndexSet<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, iter: I) {
        for key in iter {
            self.insert(key);
        }
    }
}

impl<'a, K: Index + 'a> Extend<&'a K> for IndexSet<K> {
    fn extend<I: IntoIterator<Item = &'a K>>(&mut self, iter: I) {
        self.extend(iter.into_iter().copied());
    }
}

impl<K: Index> FromIterator<K> for IndexSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let mut set = Self::new();
        set.extend(iter);
        set
    }
}

impl<K: Index> fmt::Debug for IndexSet<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// A set of registers, stored inline as a 256 bit bitset.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct RegSet([u64; 4]);

impl RegSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the word that holds `reg` and the bit for `reg` in that word.
    fn locate(reg: u8) -> (usize, u64) {
        (usize::from(reg / 64), 1u64 << (reg % 64))
    }

    /// Adds `reg`, returning whether it was newly inserted.
    pub fn insert(&mut self, reg: u8) -> bool {
        let (word, bit) = Self::locate(reg);
        let new = self.0[word] & bit == 0;
        self.0[word] |= bit;
        new
    }

    /// Removes `reg`, returning whether it was present.
    pub fn remove(&mut self, reg: u8) -> bool {
        let (word, bit) = Self::locate(reg);
        let had = self.0[word] & bit != 0;
        self.0[word] &= !bit;
        had
    }

    pub fn contains(&self, reg: u8) -> bool {
        let (word, bit) = Self::locate(reg);
        self.0[word] & bit != 0
    }

    pub fn len(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.0 == [0; 4]
    }

    /// Adds every register of `other`.
    pub fn union_with(&mut self, other: &Self) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a |= b;
        }
    }

    /// Returns the registers of `self` that are not in `other`.
    pub fn difference(&self, other: &Self) -> Self {
        let mut out = *self;
        for (a, b) in out.0.iter_mut().zip(other.0) {
            *a &= !b;
        }
        out
    }

    /// Returns whether every register of `self` is also in `other`.
    pub fn is_subset(&self, other: &Self) -> bool {
        self.0.iter().zip(other.0).all(|(a, b)| a & !b == 0)
    }

    /// Returns whether `self` and `other` have no register in common.
    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.0.iter().zip(other.0).all(|(a, b)| a & b == 0)
    }

    pub fn iter(&self) -> RegSetIter<'_> {
        RegSetIter(IndexSetIter::new(&self.0))
    }
}

impl BitOr for RegSet {
    type Output = Self;

    /// Returns the registers in either set.
    fn bitor(mut self, other: Self) -> Self {
        self |= other;
        self
    }
}

impl BitOrAssign for RegSet {
    fn bitor_assign(&mut self, other: Self) {
        self.union_with(&other);
    }
}

impl BitAnd for RegSet {
    type Output = Self;

    /// Returns the registers in both sets.
    fn bitand(mut self, other: Self) -> Self {
        self &= other;
        self
    }
}

impl BitAndAssign for RegSet {
    fn bitand_assign(&mut self, other: Self) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a &= b;
        }
    }
}

impl Sub for RegSet {
    type Output = Self;

    /// Returns the registers of `self` that are not in `other`.
    fn sub(self, other: Self) -> Self {
        self.difference(&other)
    }
}

/// Iterator over the registers of a [`RegSet`] in ascending order.
pub struct RegSetIter<'a>(IndexSetIter<'a>);

impl Iterator for RegSetIter<'_> {
    type Item = u8;

    fn next(&mut self) -> Option<Self::Item> {
        // The set only has 256 bits, so every index fits in a `u8`.
        self.0.next().map(|index| index as u8)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl ExactSizeIterator for RegSetIter<'_> {}
impl FusedIterator for RegSetIter<'_> {}

impl<'a> IntoIterator for &'a RegSet {
    type Item = u8;
    type IntoIter = RegSetIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl Extend<u8> for RegSet {
    fn extend<I: IntoIterator<Item = u8>>(&mut self, iter: I) {
        for reg in iter {
            self.insert(reg);
        }
    }
}

impl<'a> Extend<&'a u8> for RegSet {
    fn extend<I: IntoIterator<Item = &'a u8>>(&mut self, iter: I) {
        self.extend(iter.into_iter().copied());
    }
}

impl FromIterator<u8> for RegSet {
    fn from_iter<I: IntoIterator<Item = u8>>(iter: I) -> Self {
        let mut set = Self::new();
        set.extend(iter);
        set
    }
}

impl fmt::Debug for RegSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// A set of arena ids, backed by an [`IndexSet`] of their indices.
///
/// Unlike `IndexSet<Id<T>>`, the set remembers the arena it belongs to, so
/// iteration yields the original ids back. Iteration is in ascending index
/// order. All ids must come from the arena the set was created for.
pub(crate) struct ArenaSet<T, A: ArenaBehavior = DefaultArenaBehavior<T>> {
    set: IndexSet<usize>,
    arena_id: u32,
    _arena: PhantomData<fn() -> (T, A)>,
}

impl<T, A: ArenaBehavior> Clone for ArenaSet<T, A> {
    fn clone(&self) -> Self {
        Self {
            set: self.set.clone(),
            arena_id: self.arena_id,
            _arena: PhantomData,
        }
    }
}

impl<T, A: ArenaBehavior> PartialEq for ArenaSet<T, A> {
    fn eq(&self, other: &Self) -> bool {
        self.set == other.set
    }
}

impl<T, A: ArenaBehavior> Eq for ArenaSet<T, A> {}

impl<T, A: ArenaBehavior> ArenaSet<T, A> {
    /// Creates an empty set for ids of `arena`.
    pub(crate) fn new(arena: &Arena<T, A>) -> Self {
        Self {
            set: IndexSet::new(),
            arena_id: A::arena_id(arena.next_id()),
            _arena: PhantomData,
        }
    }

    /// Adds `id`, returning whether it was newly inserted.
    ///
    /// # Panics
    ///
    /// Panics if `id` belongs to a different arena than the set.
    pub(crate) fn insert(&mut self, id: impl Borrow<A::Id>) -> bool {
        let id = *id.borrow();
        assert_eq!(A::arena_id(id), self.arena_id, "id from a different arena");
        self.set.insert(A::index(id))
    }

    pub(crate) fn contains(&self, id: impl Borrow<A::Id>) -> bool {
        let id = *id.borrow();
        debug_assert_eq!(A::arena_id(id), self.arena_id, "id from a different arena");
        self.set.contains(A::index(id))
    }

    pub(crate) fn len(&self) -> usize {
        self.set.len()
    }

    /// Adds every id of `other`.
    pub(crate) fn union_with(&mut self, other: &Self) {
        debug_assert_eq!(self.arena_id, other.arena_id, "sets from different arenas");
        self.set.union_with(&other.set);
    }

    /// Returns an iterator over the ids in the set.
    pub(crate) fn iter(&self) -> ArenaSetIter<'_, A> {
        ArenaSetIter {
            inner: self.set.iter(),
            arena_id: self.arena_id,
            _arena: PhantomData,
        }
    }
}

/// Iterator over the ids of an [`ArenaSet`] in ascending index order.
pub(crate) struct ArenaSetIter<'a, A> {
    inner: IndexSetIter<'a>,
    arena_id: u32,
    _arena: PhantomData<fn() -> A>,
}

impl<A: ArenaBehavior> Iterator for ArenaSetIter<'_, A> {
    type Item = A::Id;

    fn next(&mut self) -> Option<Self::Item> {
        self.inner
            .next()
            .map(|index| A::new_id(self.arena_id, index))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<A: ArenaBehavior> ExactSizeIterator for ArenaSetIter<'_, A> {}
impl<A: ArenaBehavior> FusedIterator for ArenaSetIter<'_, A> {}

impl<'a, T, A: ArenaBehavior> IntoIterator for &'a ArenaSet<T, A> {
    type Item = A::Id;
    type IntoIter = ArenaSetIter<'a, A>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T, A: ArenaBehavior> Extend<A::Id> for ArenaSet<T, A> {
    fn extend<I: IntoIterator<Item = A::Id>>(&mut self, iter: I) {
        for id in iter {
            self.insert(id);
        }
    }
}

impl<T, A: ArenaBehavior> FromIterator<A::Id> for ArenaSet<T, A> {
    /// Takes the arena from the first id.
    ///
    /// # Panics
    ///
    /// Panics if the iterator is empty, or yields ids from different arenas.
    /// Use [`ArenaSet::new`] and [`Extend`] when the iterator may be empty.
    fn from_iter<I: IntoIterator<Item = A::Id>>(iter: I) -> Self {
        let mut iter = iter.into_iter();
        let first = iter.next().expect("cannot infer the arena of an empty set");
        let mut set = Self {
            set: IndexSet::new(),
            arena_id: A::arena_id(first),
            _arena: PhantomData,
        };
        set.insert(first);
        set.extend(iter);
        set
    }
}

impl<T, A: ArenaBehavior<Id: fmt::Debug>> fmt::Debug for ArenaSet<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// A map from integer-like keys to values, stored in a vector indexed by key.
///
/// Intended for arena ids, whose indices are small and dense. Iteration is in
/// ascending key order.
pub(crate) struct IndexMap<K, V> {
    slots: Vec<Option<(K, V)>>,
    len: usize,
}

impl<K, V> Default for IndexMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<K: Clone, V: Clone> Clone for IndexMap<K, V> {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            len: self.len,
        }
    }
}

impl<K: Index + fmt::Debug, V: fmt::Debug> fmt::Debug for IndexMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: Index, V> IndexMap<K, V> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Creates an empty map with room for keys below `capacity`.
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            slots: Vec::with_capacity(capacity),
            len: 0,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn slot_mut(&mut self, index: usize) -> &mut Option<(K, V)> {
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        &mut self.slots[index]
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        let slot = self.slot_mut(key.index());
        let old = slot.replace((key, value));
        if old.is_none() {
            self.len += 1;
        }
        old.map(|(_, value)| value)
    }

    pub(crate) fn get(&self, key: impl Index) -> Option<&V> {
        self.slots
            .get(key.index())?
            .as_ref()
            .map(|(_, value)| value)
    }

    pub(crate) fn get_mut(&mut self, key: impl Index) -> Option<&mut V> {
        self.slots
            .get_mut(key.index())?
            .as_mut()
            .map(|(_, value)| value)
    }

    pub(crate) fn contains_key(&self, key: impl Index) -> bool {
        self.get(key).is_some()
    }

    pub(crate) fn remove(&mut self, key: impl Index) -> Option<V> {
        let old = self.slots.get_mut(key.index())?.take();
        if old.is_some() {
            self.len -= 1;
        }
        old.map(|(_, value)| value)
    }

    pub(crate) fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        Entry { map: self, key }
    }

    pub(crate) fn iter(&self) -> IndexMapIter<'_, K, V> {
        IndexMapIter {
            slots: self.slots.iter(),
        }
    }

    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.slots
            .iter_mut()
            .flatten()
            .map(|(key, value)| (&*key, value))
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(key, _)| key)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }

    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.iter_mut().map(|(_, value)| value)
    }
}

/// A view into a single [`IndexMap`] slot.
pub(crate) struct Entry<'a, K, V> {
    map: &'a mut IndexMap<K, V>,
    key: K,
}

impl<'a, K: Index, V> Entry<'a, K, V> {
    pub(crate) fn or_insert_with(self, make: impl FnOnce() -> V) -> &'a mut V {
        let IndexMap { slots, len } = self.map;
        let index = self.key.index();
        if index >= slots.len() {
            slots.resize_with(index + 1, || None);
        }
        let slot = &mut slots[index];
        if slot.is_none() {
            *len += 1;
        }
        &mut slot.get_or_insert_with(|| (self.key, make())).1
    }

    pub(crate) fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }
}

impl<K: Index, V, I: Index> std::ops::Index<I> for IndexMap<K, V> {
    type Output = V;

    fn index(&self, key: I) -> &V {
        self.get(key).expect("key present in map")
    }
}

/// Iterator over the entries of an [`IndexMap`] in ascending key order.
pub(crate) struct IndexMapIter<'a, K, V> {
    slots: std::slice::Iter<'a, Option<(K, V)>>,
}

impl<'a, K, V> Iterator for IndexMapIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        self.slots
            .find_map(|slot| slot.as_ref().map(|(key, value)| (key, value)))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, self.slots.size_hint().1)
    }
}

impl<K, V> FusedIterator for IndexMapIter<'_, K, V> {}

impl<'a, K: Index, V> IntoIterator for &'a IndexMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = IndexMapIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K, V> IntoIterator for IndexMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::iter::Flatten<std::vec::IntoIter<Option<(K, V)>>>;

    fn into_iter(self) -> Self::IntoIter {
        self.slots.into_iter().flatten()
    }
}

impl<K: Index, V> Extend<(K, V)> for IndexMap<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl<K: Index, V> FromIterator<(K, V)> for IndexMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut map = Self::new();
        map.extend(iter);
        map
    }
}
