import Problem
import Coding
import DescriptiveComplexity

/-!
# LearningTreeTransformations (`s = 3`, `r = 2`) on finite structures

The statement of Theorem 4.2 of Neider, Sabellek, Schmidt, Vehlken, Zeume,
*Learning Tree Pattern Transformations*, for the decision version of
`LearningTreeTransformations` with `s = 3` and `r = 2` (see `Problem.lean`), in the
vocabulary of the `DescriptiveComplexity` library.

An instance (a list of pairs of `ℕ`-labelled ordered trees) is encoded as a finite
structure with one element per pair, one element per tree node, and one element per bit
of the binary representation of each node label, so that the universe has exactly
`Problem.size` elements. The trees are given by first-child and next-sibling pointers, the
labels by chains of bits (least significant bit first, no leading zeros).

* `L` is the vocabulary, `encoding` the encoding, `encoding_size` its size;
* `problem` reads, from each pair element, the trees represented at its `src` and `tgt`
  roots (`RepRoot`, `RepT`, `RepNat`) and asks for at most two well-formed transformations
  explaining every pair in at most three steps;
* `wfSentence` is the first-order well-formedness condition and `wellFormed` the
  corresponding problem;
* `faithful` relates `Problem.IsYes` with `wellFormed ⊓ problem` on encoded instances;
* `decoding` reads the instance back from a presented well-formed structure.

The recursions over trees of the encoder (`stackElems`) and of the decoder (`decChain`)
run on a budget (`Coding.Budget.fix`), with the budgets `2 * Problem.size i` and
`2 * S.card + 1` respectively.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of lists of pairs of labelled ordered trees, the labels
written in binary. -/
fo_language treePairs with ltt where
  /-- `pair p`: `p` is an example pair `(t, t⋆)`. -/
  pair : 1
  /-- `node v`: `v` is a node of a tree. -/
  node : 1
  /-- `bit b`: `b` is a bit of the binary representation of the label of a node. -/
  bit : 1
  /-- `src p r`: `r` is the root of the input tree `t` of the pair `p`. -/
  src : 2
  /-- `tgt p r`: `r` is the root of the output tree `t⋆` of the pair `p`. -/
  tgt : 2
  /-- `firstChild v c`: `c` is the first (leftmost) child of the node `v`. -/
  firstChild : 2
  /-- `nextSibling c c'`: `c'` is the sibling immediately to the right of `c`. -/
  nextSibling : 2
  /-- `firstBit v b`: `b` is the least significant bit of the label of the node `v`. -/
  firstBit : 2
  /-- `nextBit b b'`: `b'` is the bit immediately more significant than `b`. -/
  nextBit : 2
  /-- `one b`: the bit `b` is `1` (bits not marked are `0`). -/
  one : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem
open Problem renaming Tree → PTree

/-- The vocabulary: pairs, nodes and bits, with the pointers `src`, `tgt`,
`firstChild`, `nextSibling`, `firstBit`, `nextBit` and the bit values `one`. -/
abbrev L : Language := Language.treePairs

/-! ### Elements of encoded instances -/

/-- Descriptors of the elements of an encoded instance. `node k s a` is the node of the
input tree (`s = false`) or of the output tree (`s = true`) of the `k`-th pair whose
position, read from the node up to the root, is `a` (so the node at position `p ∈ ℕ*` of
`Problem.Tree.subtree?` has `a = p.reverse`); `bit k s a j` is the `j`-th least
significant bit of its label. -/
inductive Elem where
  | pair (k : ℕ)
  | node (k : ℕ) (s : Bool) (a : List ℕ)
  | bit (k : ℕ) (s : Bool) (a : List ℕ) (j : ℕ)
  deriving DecidableEq

/-- The input tree (`false`) or the output tree (`true`) of a pair. -/
def side (pr : PTree ℕ × PTree ℕ) : Bool → PTree ℕ
  | false => pr.1
  | true => pr.2

/-- The subtree at reversed position `a` of the tree of side `s` of the `k`-th pair. -/
def nodeAt (i : Instance) (k : ℕ) (s : Bool) (a : List ℕ) : Option (PTree ℕ) :=
  (i.pairs[k]?).bind fun pr => (side pr s).subtree? a.reverse

/-- The label of the node `node k s a` (`0` if there is no such node). -/
def labelAt (i : Instance) (k : ℕ) (s : Bool) (a : List ℕ) : ℕ :=
  ((nodeAt i k s a).map PTree.label).getD 0

/-- Which descriptors are elements of the encoding of an instance: one per pair, one per
node of each tree, and `Nat.size ℓ` bits for a node labelled `ℓ`. -/
def mem (i : Instance) : Elem → Bool
  | .pair k => decide (k < i.pairs.length)
  | .node k s a => (nodeAt i k s a).isSome
  | .bit k s a j =>
    match nodeAt i k s a with
    | some u => decide (j < u.label.size)
    | none => false

/-! The lists below describe, by structural recursion on the trees, the descriptors of an
encoded instance in the order in which the encoder enumerates them (`enumElems`, which is
equal to `allElems` by `enumElems_eq`). The encoder itself does not use them. -/

mutual
/-- The descriptors of the nodes and bits of the subtree `t` at reversed position `a`. -/
def treeElems (k : ℕ) (s : Bool) : List ℕ → PTree ℕ → List Elem
  | a, .node l cs =>
    .node k s a :: ((List.range l.size).map (.bit k s a) ++ childElems k s a 0 cs)
/-- The descriptors of the subtrees `cs`, the `j`-th children (and the next ones) of the
node at reversed position `a`. -/
def childElems (k : ℕ) (s : Bool) : List ℕ → ℕ → List (PTree ℕ) → List Elem
  | _, _, [] => []
  | a, j, c :: cs => treeElems k s (j :: a) c ++ childElems k s a (j + 1) cs
end

/-- The descriptors of the elements of the pairs `prs`, numbered from `k`. -/
def pairsElems : ℕ → List (PTree ℕ × PTree ℕ) → List Elem
  | _, [] => []
  | k, pr :: prs =>
    (.pair k :: (treeElems k false [] pr.1 ++ treeElems k true [] pr.2)) ++
      pairsElems (k + 1) prs

/-- All descriptors of the elements of the encoding of an instance. -/
def allElems (i : Instance) : List Elem := pairsElems 0 i.pairs

/-! ### Enumeration lemmas -/

section Enumeration

/-- Membership of a descriptor in the subtree `t` placed at reversed position `a`. -/
def InTree (k : ℕ) (s : Bool) (a : List ℕ) (t : PTree ℕ) : Elem → Prop
  | .pair _ => False
  | .node k' s' a' => k' = k ∧ s' = s ∧ ∃ b, a' = b ++ a ∧ (t.subtree? b.reverse).isSome
  | .bit k' s' a' j => k' = k ∧ s' = s ∧
      ∃ b u, a' = b ++ a ∧ t.subtree? b.reverse = some u ∧ j < u.label.size

theorem subtree?_cons (l : ℕ) (cs : List (PTree ℕ)) (m : ℕ) (p : List ℕ) :
    (PTree.node l cs).subtree? (m :: p) = (cs[m]?).bind fun c => c.subtree? p := by
  simp only [PTree.subtree?]
  cases cs[m]? <;> rfl

theorem inTree_node (k : ℕ) (s : Bool) (a : List ℕ) (l : ℕ) (cs : List (PTree ℕ)) (x : Elem) :
    InTree k s a (.node l cs) x ↔
      x = .node k s a ∨ (∃ j, j < l.size ∧ x = .bit k s a j) ∨
        ∃ m c, cs[m]? = some c ∧ InTree k s (m :: a) c x := by
  cases x with
  | pair k' => simp [InTree]
  | node k' s' a' =>
    simp only [InTree, Elem.node.injEq, reduceCtorEq]
    constructor
    · rintro ⟨rfl, rfl, b, rfl, hb⟩
      rcases List.eq_nil_or_concat' b with rfl | ⟨b', m, rfl⟩
      · left; simp
      · right; right
        rw [List.reverse_concat', subtree?_cons] at hb
        cases hc : cs[m]? with
        | none => simp [hc] at hb
        | some c =>
          rw [hc] at hb
          exact ⟨m, c, hc, rfl, rfl, b', by simp, hb⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨j, -, h⟩ | ⟨m, c, hc, rfl, rfl, b, rfl, hb⟩)
      · exact ⟨rfl, rfl, [], by simp, rfl⟩
      · exact h.elim
      · refine ⟨rfl, rfl, b ++ [m], by simp, ?_⟩
        rw [List.reverse_concat', subtree?_cons, hc]
        exact hb
  | bit k' s' a' j =>
    simp only [InTree, reduceCtorEq, false_or, Elem.bit.injEq]
    constructor
    · rintro ⟨rfl, rfl, b, u, rfl, hb, hj⟩
      rcases List.eq_nil_or_concat' b with rfl | ⟨b', m, rfl⟩
      · left
        simp only [List.reverse_nil, PTree.subtree?, Option.some.injEq] at hb
        subst hb
        exact ⟨j, hj, rfl, rfl, by simp, rfl⟩
      · right
        rw [List.reverse_concat', subtree?_cons] at hb
        cases hc : cs[m]? with
        | none => simp [hc] at hb
        | some c =>
          rw [hc] at hb
          exact ⟨m, c, hc, rfl, rfl, b', u, by simp, hb, hj⟩
    · rintro (⟨j', hj', rfl, rfl, rfl, rfl⟩ | ⟨m, c, hc, rfl, rfl, b, u, rfl, hb, hj⟩)
      · exact ⟨rfl, rfl, [], .node l cs, by simp, rfl, hj'⟩
      · refine ⟨rfl, rfl, b ++ [m], u, by simp, ?_, hj⟩
        rw [List.reverse_concat', subtree?_cons, hc]
        exact hb

theorem getElem?_cons_add {α : Type} (c : α) (cs : List α) (m : ℕ) :
    (c :: cs)[m + 1]? = cs[m]? := rfl

mutual
theorem mem_treeElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (t : PTree ℕ) (x : Elem),
    x ∈ treeElems k s a t ↔ InTree k s a t x
  | a, .node l cs, x => by
    rw [inTree_node, treeElems, List.mem_cons, List.mem_append, mem_childElems k s a 0 cs x]
    simp only [List.mem_map, List.mem_range, zero_add]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr h)
    · rintro (h | ⟨j, hj, rfl⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr h)
theorem mem_childElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (j : ℕ) (cs : List (PTree ℕ))
    (x : Elem), x ∈ childElems k s a j cs ↔ ∃ m c, cs[m]? = some c ∧ InTree k s ((j + m) :: a) c x
  | a, j, [], x => by simp [childElems]
  | a, j, c :: cs, x => by
    rw [childElems, List.mem_append, mem_treeElems k s (j :: a) c x,
      mem_childElems k s a (j + 1) cs x]
    constructor
    · rintro (h | ⟨m, c', hc', h⟩)
      · exact ⟨0, c, rfl, by simpa using h⟩
      · exact ⟨m + 1, c', hc', by rw [show j + (m + 1) = j + 1 + m by omega]; exact h⟩
    · rintro ⟨m, c', hc', h⟩
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        exact Or.inl (by simpa using h)
      | succ m =>
        rw [getElem?_cons_add] at hc'
        exact Or.inr ⟨m, c', hc', by rw [show j + 1 + m = j + (m + 1) by omega]; exact h⟩
end

/-- The address of a node or bit descriptor (`[]` for a pair). -/
def Elem.addr : Elem → List ℕ
  | .pair _ => []
  | .node _ _ a => a
  | .bit _ _ a _ => a

/-- The pair index of a descriptor. -/
def Elem.idx : Elem → ℕ
  | .pair k => k
  | .node k _ _ => k
  | .bit k _ _ _ => k

theorem inTree_addr {k : ℕ} {s : Bool} {a : List ℕ} {t : PTree ℕ} {x : Elem}
    (h : InTree k s a t x) : x.idx = k ∧ ∃ b, x.addr = b ++ a := by
  cases x with
  | pair => exact h.elim
  | node k' s' a' => obtain ⟨rfl, rfl, b, rfl, -⟩ := h; exact ⟨rfl, b, rfl⟩
  | bit k' s' a' j => obtain ⟨rfl, rfl, b, u, rfl, -⟩ := h; exact ⟨rfl, b, rfl⟩

theorem append_cons_ne {b b' a : List ℕ} {j j' : ℕ} (h : j ≠ j') :
    b ++ j :: a ≠ b' ++ j' :: a := by
  intro he
  have h1 : (b ++ [j]) ++ a = (b' ++ [j']) ++ a := by simpa using he
  have h2 := List.append_cancel_right h1
  have h3 := congrArg List.getLast? h2
  simp at h3
  exact h h3

theorem append_cons_ne_self {b a : List ℕ} {j : ℕ} : b ++ j :: a ≠ a := by
  intro he
  have := congrArg List.length he
  simp at this
  omega

mutual
theorem nodup_treeElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (t : PTree ℕ),
    (treeElems k s a t).Nodup
  | a, .node l cs => by
    rw [treeElems, List.nodup_cons, List.nodup_append]
    have hch := nodup_childElems k s a 0 cs
    refine ⟨?_, ?_, hch, ?_⟩
    · rw [List.mem_append, not_or]
      refine ⟨by simp, fun h => ?_⟩
      obtain ⟨m, c, -, hx⟩ := (mem_childElems k s a 0 cs _).mp h
      obtain ⟨-, b, hb⟩ := inTree_addr hx
      exact append_cons_ne_self hb.symm
    · exact (List.nodup_range).map (fun _ _ h => by injection h)
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m, c, -, hx⟩ := (mem_childElems k s a 0 cs _).mp hy
      obtain ⟨-, b, hb⟩ := inTree_addr hx
      exact append_cons_ne_self hb.symm
theorem nodup_childElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (j : ℕ) (cs : List (PTree ℕ)),
    (childElems k s a j cs).Nodup
  | a, j, [] => by simp [childElems]
  | a, j, c :: cs => by
    rw [childElems, List.nodup_append]
    refine ⟨nodup_treeElems k s (j :: a) c, nodup_childElems k s a (j + 1) cs, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨-, b, hb⟩ := inTree_addr ((mem_treeElems k s _ c x).mp hx)
    obtain ⟨m, c', -, hy⟩ := (mem_childElems k s a (j + 1) cs x).mp hy
    obtain ⟨-, b', hb'⟩ := inTree_addr hy
    exact append_cons_ne (show j ≠ j + 1 + m by omega) (hb.symm.trans hb')
end

mutual
theorem length_treeElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (t : PTree ℕ),
    (treeElems k s a t).length = t.weight Nat.size
  | a, .node l cs => by
    rw [treeElems, PTree.weight, List.length_cons, List.length_append, List.length_map,
      List.length_range, length_childElems k s a 0 cs]
    omega
theorem length_childElems (k : ℕ) (s : Bool) : ∀ (a : List ℕ) (j : ℕ) (cs : List (PTree ℕ)),
    (childElems k s a j cs).length = PTree.weightList Nat.size cs
  | a, j, [] => by simp [childElems, PTree.weightList]
  | a, j, c :: cs => by
    rw [childElems, PTree.weightList, List.length_append, length_treeElems k s (j :: a) c,
      length_childElems k s a (j + 1) cs]
end

theorem mem_pairsElems : ∀ (k0 : ℕ) (prs : List (PTree ℕ × PTree ℕ)) (x : Elem),
    x ∈ pairsElems k0 prs ↔ ∃ m pr, prs[m]? = some pr ∧
      (x = .pair (k0 + m) ∨ InTree (k0 + m) false [] pr.1 x ∨ InTree (k0 + m) true [] pr.2 x)
  | k0, [], x => by simp [pairsElems]
  | k0, pr :: prs, x => by
    rw [pairsElems, List.mem_append, List.mem_cons, List.mem_append,
      mem_treeElems, mem_treeElems, mem_pairsElems (k0 + 1) prs x]
    constructor
    · rintro ((h | h | h) | ⟨m, pr', hpr', h⟩)
      · exact ⟨0, pr, rfl, Or.inl (by simpa using h)⟩
      · exact ⟨0, pr, rfl, Or.inr (Or.inl (by simpa using h))⟩
      · exact ⟨0, pr, rfl, Or.inr (Or.inr (by simpa using h))⟩
      · exact ⟨m + 1, pr', hpr', by rw [show k0 + (m + 1) = k0 + 1 + m by omega]; exact h⟩
    · rintro ⟨m, pr', hpr', h⟩
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hpr'
        subst hpr'
        simp only [add_zero] at h
        exact Or.inl h
      | succ m =>
        rw [getElem?_cons_add] at hpr'
        exact Or.inr ⟨m, pr', hpr', by rw [show k0 + 1 + m = k0 + (m + 1) by omega]; exact h⟩

theorem not_inTree_pair {k k' : ℕ} {s : Bool} {a : List ℕ} {t : PTree ℕ} :
    ¬ InTree k s a t (.pair k') := id

theorem mem_allElems (i : Instance) (x : Elem) : x ∈ allElems i ↔ mem i x = true := by
  rw [allElems, mem_pairsElems]
  simp only [zero_add]
  cases x with
  | pair k =>
    simp only [mem, decide_eq_true_eq, Elem.pair.injEq]
    constructor
    · rintro ⟨m, pr, h, rfl | h' | h'⟩
      · exact (List.getElem?_eq_some_iff.mp h).1
      · exact h'.elim
      · exact h'.elim
    · intro hk
      exact ⟨k, _, List.getElem?_eq_getElem hk, Or.inl rfl⟩
  | node k s a =>
    simp only [mem, InTree, reduceCtorEq, false_or, List.append_nil, exists_eq_left']
    constructor
    · rintro ⟨m, pr, h, ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩⟩
      · simp [nodeAt, h, side, h']
      · simp [nodeAt, h, side, h']
    · intro h
      simp only [nodeAt, Option.isSome_bind] at h
      cases hk : i.pairs[k]? with
      | none => simp [hk] at h
      | some pr =>
        rw [hk] at h
        cases s with
        | false => exact ⟨k, pr, hk, Or.inl ⟨rfl, rfl, by simpa [side] using h⟩⟩
        | true => exact ⟨k, pr, hk, Or.inr ⟨rfl, rfl, by simpa [side] using h⟩⟩
  | bit k s a j =>
    simp only [mem, InTree, reduceCtorEq, false_or, List.append_nil]
    have key : ∀ (s : Bool) (pr : PTree ℕ × PTree ℕ), i.pairs[k]? = some pr →
        ((∃ b u, a = b ∧ (side pr s).subtree? b.reverse = some u ∧ j < u.label.size) ↔
        (match nodeAt i k s a with
          | some u => decide (j < u.label.size)
          | none => false) = true) := by
      intro s pr hk
      simp only [nodeAt, hk, Option.bind_some]
      constructor
      · rintro ⟨b, u, rfl, h1, h2⟩
        simp [h1, h2]
      · intro h
        cases hu : (side pr s).subtree? a.reverse with
        | none => simp [hu] at h
        | some u => rw [hu] at h; exact ⟨a, u, rfl, hu, by simpa using h⟩
    constructor
    · rintro ⟨m, pr, h, ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩⟩
      · exact (key false pr h).mp h'
      · exact (key true pr h).mp h'
    · intro h
      cases hk : i.pairs[k]? with
      | none => simp [nodeAt, hk] at h
      | some pr =>
        cases s with
        | false => exact ⟨k, pr, hk, Or.inl ⟨rfl, rfl, (key false pr hk).mpr h⟩⟩
        | true => exact ⟨k, pr, hk, Or.inr ⟨rfl, rfl, (key true pr hk).mpr h⟩⟩

theorem inTree_idx {k : ℕ} {s : Bool} {a : List ℕ} {t : PTree ℕ} {x : Elem}
    (h : InTree k s a t x) : x.idx = k := (inTree_addr h).1

theorem pairsElems_idx : ∀ (k0 : ℕ) (prs : List (PTree ℕ × PTree ℕ)) (x : Elem),
    x ∈ pairsElems k0 prs → k0 ≤ x.idx := by
  intro k0 prs x h
  obtain ⟨m, pr, -, h | h | h⟩ := (mem_pairsElems k0 prs x).mp h
  · subst h; simp [Elem.idx]
  · rw [inTree_idx h]; omega
  · rw [inTree_idx h]; omega

theorem nodup_pairsElems : ∀ (k0 : ℕ) (prs : List (PTree ℕ × PTree ℕ)),
    (pairsElems k0 prs).Nodup
  | k0, [] => by simp [pairsElems]
  | k0, pr :: prs => by
    rw [pairsElems, List.nodup_append, List.nodup_cons, List.nodup_append]
    refine ⟨⟨?_, nodup_treeElems _ _ _ _, nodup_treeElems _ _ _ _, ?_⟩,
      nodup_pairsElems (k0 + 1) prs, ?_⟩
    · rw [List.mem_append, mem_treeElems, mem_treeElems]
      exact fun h => h.elim id id
    · intro x hx y hy hxy
      subst hxy
      rw [mem_treeElems] at hx hy
      cases x with
      | pair => exact hx
      | node => exact absurd (hx.2.1.symm.trans hy.2.1) (by decide)
      | bit => exact absurd (hx.2.1.symm.trans hy.2.1) (by decide)
    · intro x hx y hy hxy
      subst hxy
      have h1 : x.idx = k0 := by
        rw [List.mem_cons, List.mem_append, mem_treeElems, mem_treeElems] at hx
        rcases hx with rfl | h | h
        · rfl
        · exact inTree_idx h
        · exact inTree_idx h
      have h2 := pairsElems_idx _ _ _ hy
      omega

theorem length_pairsElems : ∀ (k0 : ℕ) (prs : List (PTree ℕ × PTree ℕ)),
    (pairsElems k0 prs).length =
      (prs.map (fun pr => 1 + pr.1.weight Nat.size + pr.2.weight Nat.size)).sum
  | k0, [] => by simp [pairsElems]
  | k0, pr :: prs => by
    rw [pairsElems, List.length_append, List.length_cons, List.length_append,
      length_treeElems, length_treeElems, length_pairsElems (k0 + 1) prs]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem length_allElems (i : Instance) : (allElems i).length = Problem.size i :=
  length_pairsElems 0 i.pairs

end Enumeration

/-! ### The enumeration computed by the encoder -/

section Enumerate

/-- The descriptors of the nodes, and of the bits of their labels, of the trees on a stack
of sibling chains of side `s` of the `k`-th pair. An entry `(n, ts)` holds the trees `ts`
still to be enumerated at its level, the first of which is the `n`-th child of its parent;
each entry below it holds the index of the next child at the level of an ancestor, so that
the reversed position of the parent is `rest.map (·.1 - 1)`. The recursion runs on a
budget, one unit per call. -/
def stackElems (k : ℕ) (s : Bool) :
    List (ℕ × List (PTree ℕ)) → Coding.Budget (List Elem) :=
  Coding.Budget.fix fun rec st =>
    match st with
    | [] => pure []
    | (_, []) :: rest => rec rest
    | (n, .node l cs :: sibs) :: rest => do
      let r ← rec ((0, cs) :: (n + 1, sibs) :: rest)
      pure (.node k s (n :: rest.map fun f => f.1 - 1) ::
        ((List.range l.size).map (.bit k s (n :: rest.map fun f => f.1 - 1)) ++ r))

/-- The descriptors of the nodes and bits of the tree of side `s` of the `k`-th pair: its
root, the bits of the root label, then the nodes below the root, enumerated by
`stackElems` with the budget `b`. -/
def rootElems (k : ℕ) (s : Bool) (b : ℕ) : PTree ℕ → List Elem
  | .node l cs => .node k s [] :: ((List.range l.size).map (.bit k s []) ++
      ((stackElems k s [(0, cs)]).run b).getD [])

/-- The descriptors of the elements of the pairs `prs`, numbered from `k`, the trees being
enumerated with the budget `b`. -/
def listElems (b : ℕ) : ℕ → List (PTree ℕ × PTree ℕ) → List Elem
  | _, [] => []
  | k, pr :: prs =>
    (.pair k :: (rootElems k false b pr.1 ++ rootElems k true b pr.2)) ++ listElems b (k + 1) prs

/-- The size of an instance, `Problem.size`. -/
def instSize : Instance → ℕ := Problem.size

/-- The descriptors of the elements of the encoding of an instance, as the encoder
enumerates them, with the budget `2 * Problem.size i`. -/
def enumElems (i : Instance) : List Elem := listElems (2 * instSize i) 0 i.pairs

/-- The step of the recursion of `stackElems`. -/
def stackStep (k : ℕ) (s : Bool)
    (rec : List (ℕ × List (PTree ℕ)) → Coding.Budget (List Elem)) :
    List (ℕ × List (PTree ℕ)) → Coding.Budget (List Elem)
  | [] => pure []
  | (_, []) :: rest => rec rest
  | (n, .node l cs :: sibs) :: rest => do
    let r ← rec ((0, cs) :: (n + 1, sibs) :: rest)
    pure (.node k s (n :: rest.map fun f => f.1 - 1) ::
      ((List.range l.size).map (.bit k s (n :: rest.map fun f => f.1 - 1)) ++ r))

theorem stackElems_eq (k : ℕ) (s : Bool) :
    stackElems k s = Coding.Budget.fix (stackStep k s) := rfl

/-- The reversed position of the parent of the nodes of the top entry of a stack. -/
def addrOf (rest : List (ℕ × List (PTree ℕ))) : List ℕ := rest.map fun f => f.1 - 1

/-- The descriptors enumerated from a stack. -/
def stackOut (k : ℕ) (s : Bool) : List (ℕ × List (PTree ℕ)) → List Elem
  | [] => []
  | (n, ts) :: rest => childElems k s (addrOf rest) n ts ++ stackOut k s rest

mutual
/-- The number of calls of the recursion of `stackElems` spent on a tree. -/
def costT : PTree ℕ → ℕ
  | .node _ cs => 1 + costL cs
/-- The number of calls of the recursion of `stackElems` spent on a sibling chain. -/
def costL : List (PTree ℕ) → ℕ
  | [] => 1
  | t :: ts => costT t + costL ts
end

/-- The number of calls of the recursion of `stackElems` on a stack. -/
def stackCost : List (ℕ × List (PTree ℕ)) → ℕ
  | [] => 1
  | (_, ts) :: rest => costL ts + stackCost rest

theorem stackCost_pos : ∀ st, 0 < stackCost st
  | [] => by simp [stackCost]
  | (_, ts) :: rest => by have := stackCost_pos rest; simp only [stackCost]; omega

theorem stackStep_run (k : ℕ) (s : Bool) : ∀ (d : ℕ) (st : List (ℕ × List (PTree ℕ))) (b : ℕ),
    stackCost st ≤ d → stackCost st ≤ b →
      (Coding.Budget.fixAux (stackStep k s) d st).raw b =
        some (stackOut k s st, b - stackCost st)
  | 0, st, b, hd, _ => by have := stackCost_pos st; omega
  | d + 1, st, 0, _, hb => by have := stackCost_pos st; omega
  | d + 1, [], b + 1, _, _ => by
    simp [stackStep, stackOut, stackCost]
  | d + 1, (n, []) :: rest, b + 1, hd, hb => by
    simp only [stackCost, costL] at hd hb
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [stackStep]
    rw [stackStep_run k s d rest b (by omega) (by omega)]
    simp only [stackOut, childElems, List.nil_append, stackCost, costL]
    congr 2
    omega
  | d + 1, (n, .node l cs :: sibs) :: rest, b + 1, hd, hb => by
    simp only [stackCost, costL, costT] at hd hb
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [stackStep, Coding.Budget.raw_bind]
    rw [stackStep_run k s d _ b (by simp only [stackCost]; omega)
      (by simp only [stackCost]; omega)]
    simp only [Coding.Budget.raw_pure, stackOut, childElems, treeElems, stackCost, costL, costT,
      addrOf, List.map_cons, Nat.add_sub_cancel, List.append_assoc, List.cons_append,
      Option.some.injEq, Prod.mk.injEq, true_and]
    omega

mutual
theorem costT_le : ∀ t : PTree ℕ, costT t ≤ 2 * t.weight Nat.size
  | .node l cs => by
    have := costL_le cs
    simp only [costT, PTree.weight]
    omega
theorem costL_le : ∀ ts : List (PTree ℕ), costL ts ≤ 2 * PTree.weightList Nat.size ts + 1
  | [] => by simp [costL, PTree.weightList]
  | t :: ts => by
    have := costT_le t
    have := costL_le ts
    simp only [costL, PTree.weightList]
    omega
end

theorem rootElems_eq (k : ℕ) (s : Bool) (b : ℕ) (t : PTree ℕ)
    (hb : 2 * t.weight Nat.size ≤ b) : rootElems k s b t = treeElems k s [] t := by
  obtain ⟨l, cs⟩ := t
  have hc := costL_le cs
  simp only [PTree.weight] at hb
  have hrun : (stackElems k s [(0, cs)]).run b = some (stackOut k s [(0, cs)]) := by
    rw [stackElems_eq, Coding.Budget.run, Coding.Budget.raw_fix,
      stackStep_run k s b _ b (by simp only [stackCost]; omega)
        (by simp only [stackCost]; omega)]
    rfl
  rw [rootElems, hrun, treeElems]
  simp [stackOut, addrOf]

theorem listElems_eq (b : ℕ) : ∀ (k : ℕ) (prs : List (PTree ℕ × PTree ℕ)),
    (∀ pr ∈ prs, 2 * pr.1.weight Nat.size ≤ b ∧ 2 * pr.2.weight Nat.size ≤ b) →
      listElems b k prs = pairsElems k prs
  | _, [], _ => rfl
  | k, pr :: prs, h => by
    obtain ⟨h1, h2⟩ := h pr List.mem_cons_self
    rw [listElems, pairsElems, rootElems_eq k false b pr.1 h1, rootElems_eq k true b pr.2 h2,
      listElems_eq b (k + 1) prs fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem enumElems_eq (i : Instance) : enumElems i = allElems i := by
  refine listElems_eq _ 0 i.pairs fun pr hpr => ?_
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun pr : PTree ℕ × PTree ℕ => 1 + pr.1.weight Nat.size + pr.2.weight Nat.size) hpr)
  change _ ≤ Problem.size i at this
  change _ ≤ 2 * Problem.size i ∧ _ ≤ 2 * Problem.size i
  omega

end Enumerate

/-! ### The encoding -/

/-- The universe of the encoding of an instance: one element per pair, per node, and per
bit of a node label. -/
abbrev U (i : Instance) : Type := {x : Elem // mem i x = true}

/-- The universe of an encoding is enumerated by `enumElems`. -/
instance univFintype (i : Instance) : Fintype (U i) :=
  Fintype.subtype (enumElems i).toFinset fun x => by
    rw [List.mem_toFinset, enumElems_eq, mem_allElems]

theorem card_univ (i : Instance) : Nat.card (U i) = Problem.size i := by
  rw [Nat.card_eq_fintype_card]
  refine (@Fintype.card_of_subtype Elem (fun x => mem i x = true) (allElems i).toFinset
    (fun x => by rw [List.mem_toFinset, mem_allElems]) (univFintype i)).trans ?_
  have hnd : (allElems i).Nodup := nodup_pairsElems 0 i.pairs
  rw [List.toFinset_card_of_nodup hnd, length_allElems]

/-- `src`: from the `k`-th pair to the root of its input tree. -/
def dSrc : Elem → Elem → Bool
  | .pair k, .node k' s a => decide (k' = k ∧ s = false ∧ a = [])
  | _, _ => false

/-- `tgt`: from the `k`-th pair to the root of its output tree. -/
def dTgt : Elem → Elem → Bool
  | .pair k, .node k' s a => decide (k' = k ∧ s = true ∧ a = [])
  | _, _ => false

/-- `firstChild`: from the node at reversed position `a` to the one at `0 :: a`. -/
def dFirstChild : Elem → Elem → Bool
  | .node k s a, .node k' s' a' => decide (k' = k ∧ s' = s ∧ a' = 0 :: a)
  | _, _ => false

/-- `nextSibling`: from the node at reversed position `j :: a` to the one at
`(j + 1) :: a`. -/
def dNextSibling : Elem → Elem → Bool
  | .node k s (j :: a), .node k' s' a' => decide (k' = k ∧ s' = s ∧ a' = (j + 1) :: a)
  | _, _ => false

/-- `firstBit`: from a node to the bit `0` of its label. -/
def dFirstBit : Elem → Elem → Bool
  | .node k s a, .bit k' s' a' j => decide (k' = k ∧ s' = s ∧ a' = a ∧ j = 0)
  | _, _ => false

/-- `nextBit`: from the bit `j` of the label of a node to its bit `j + 1`. -/
def dNextBit : Elem → Elem → Bool
  | .bit k s a j, .bit k' s' a' j' => decide (k' = k ∧ s' = s ∧ a' = a ∧ j' = j + 1)
  | _, _ => false

/-- The encoder: the relations of the encoding of an instance, computed on descriptors.
Bit `j` of the node `node k s a` is set when bit `j` of its label is `1`. -/
def encRel (i : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → U i) : Bool :=
  match n, R with
  | _, .pair => match (x 0).1 with | .pair _ => true | _ => false
  | _, .node => match (x 0).1 with | .node _ _ _ => true | _ => false
  | _, .bit => match (x 0).1 with | .bit _ _ _ _ => true | _ => false
  | _, .src => dSrc (x 0).1 (x 1).1
  | _, .tgt => dTgt (x 0).1 (x 1).1
  | _, .firstChild => dFirstChild (x 0).1 (x 1).1
  | _, .nextSibling => dNextSibling (x 0).1 (x 1).1
  | _, .firstBit => dFirstBit (x 0).1 (x 1).1
  | _, .nextBit => dNextBit (x 0).1 (x 1).1
  | _, .one => match (x 0).1 with | .bit k s a j => (labelAt i k s a).testBit j | _ => false

/-- The encoding of instances: pairs, nodes and label bits as elements, the trees as
first-child/next-sibling pointers, the labels in binary. The universe has exactly
`Problem.size i` elements. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := U
  deceq := fun _ => inferInstance
  fintype := univFintype
  relBool := fun i {_} R x => encRel i R x
  card_le := Encoding.linear_bound (c := 1) fun i => by rw [card_univ]; omega
  le_card := Encoding.linear_bound (c := 1) fun i => by rw [card_univ]; omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure of the encoding of an instance. -/
instance encStr (i : Instance) : L.Structure (U i) := encoding.str i

/-! ### Structures: representation of numbers and trees -/

section Semantics

variable {A : Type} [L.Structure A]

/-- `IsPair p`: `p` is a pair. -/
def IsPair (x : A) : Prop := RelMap lttPair ![x]
/-- `IsNode v`: `v` is a node. -/
def IsNode (x : A) : Prop := RelMap lttNode ![x]
/-- `IsBit b`: `b` is a bit. -/
def IsBit (x : A) : Prop := RelMap lttBit ![x]
/-- `Src p r`. -/
def Src (x y : A) : Prop := RelMap lttSrc ![x, y]
/-- `Tgt p r`. -/
def Tgt (x y : A) : Prop := RelMap lttTgt ![x, y]
/-- `FirstChild v c`. -/
def FirstChild (x y : A) : Prop := RelMap lttFirstChild ![x, y]
/-- `NextSibling c c'`. -/
def NextSibling (x y : A) : Prop := RelMap lttNextSibling ![x, y]
/-- `FirstBit v b`. -/
def FirstBit (x y : A) : Prop := RelMap lttFirstBit ![x, y]
/-- `NextBit b b'`. -/
def NextBit (x y : A) : Prop := RelMap lttNextBit ![x, y]
/-- `One b`. -/
def One (x : A) : Prop := RelMap lttOne ![x]

/-- `RepNat n S`: the chain of bits starting at the unique element satisfying `S` and
following `nextBit` writes `n` in binary, least significant bit first, without leading
zeros (for `n = 0`: no element satisfies `S`). -/
def RepNat : ℕ → (A → Prop) → Prop
  | 0, S => ∀ b, ¬ S b
  | n + 1, S => ∃ b, S b ∧ (∀ b', S b' → b' = b) ∧ (One b ↔ (n + 1) % 2 = 1) ∧
      RepNat ((n + 1) / 2) (NextBit b)
termination_by n => n
decreasing_by omega

mutual
/-- `RepT t v`: the node `v` is the root of a copy of the tree `t`: its label is written by
the bits starting at `firstBit v`, and its children, read along `firstChild v` and then
`nextSibling`, represent the children of `t`. -/
def RepT : PTree ℕ → A → Prop
  | .node l cs, v => RepNat l (FirstBit v) ∧ RepL cs (FirstChild v)
/-- `RepL ts S`: the sibling chain starting at the unique element satisfying `S` and
following `nextSibling` represents the list of trees `ts` (for `ts = []`: no element
satisfies `S`). -/
def RepL : List (PTree ℕ) → (A → Prop) → Prop
  | [], S => ∀ c, ¬ S c
  | t :: ts, S => ∃ c, S c ∧ (∀ c', S c' → c' = c) ∧ RepT t c ∧ RepL ts (NextSibling c)
end

/-- `RepRoot t S`: exactly one element satisfies `S`, and it represents the tree `t`. -/
def RepRoot (t : PTree ℕ) (S : A → Prop) : Prop :=
  ∃ r, S r ∧ (∀ r', S r' → r' = r) ∧ RepT t r

variable (A) in
/-- The problem on structures: there is a list `Γ` of at most `r = 2` well-formed tree
pattern transformations such that, for every pair element `p`, the trees `t` and `t⋆`
represented at the roots `src p` and `tgt p` satisfy `t ⇝^s_Γ t⋆` with `s = 3`. -/
def Holds : Prop :=
  ∃ Γ : List Transformation, Γ.length ≤ numTransformations ∧ (∀ ρ ∈ Γ, ρ.WellFormed) ∧
    ∀ p : A, IsPair p → ∃ t tstar : PTree ℕ,
      RepRoot t (Src p) ∧ RepRoot tstar (Tgt p) ∧ ExplainsIn Γ numSteps t tstar

end Semantics

/-! ### Isomorphism invariance -/

section Iso

theorem unique_transport {A B : Type} (e : A ≃ B) {S Q : A → Prop} {S' Q' : B → Prop}
    (hS : ∀ x, S x ↔ S' (e x)) (hQ : ∀ x, Q x ↔ Q' (e x)) :
    (∃ b, S b ∧ (∀ b', S b' → b' = b) ∧ Q b) ↔ (∃ b, S' b ∧ (∀ b', S' b' → b' = b) ∧ Q' b) := by
  constructor
  · rintro ⟨b, h1, h2, h3⟩
    refine ⟨e b, (hS b).mp h1, fun b' hb' => ?_, (hQ b).mp h3⟩
    have := h2 (e.symm b') ((hS _).mpr (by simpa using hb'))
    rw [← this]; simp
  · rintro ⟨b, h1, h2, h3⟩
    refine ⟨e.symm b, (hS _).mpr (by simpa using h1), fun b' hb' => ?_,
      (hQ _).mpr (by simpa using h3)⟩
    have := h2 (e b') ((hS b').mp hb')
    rw [← this]; simp

theorem none_transport {A B : Type} (e : A ≃ B) {S : A → Prop} {S' : B → Prop}
    (hS : ∀ x, S x ↔ S' (e x)) : (∀ b, ¬ S b) ↔ (∀ b, ¬ S' b) := by
  constructor
  · intro h b hb
    exact h (e.symm b) ((hS _).mpr (by simpa using hb))
  · intro h b hb
    exact h (e b) ((hS b).mp hb)

variable {A B : Type} [L.Structure A] [L.Structure B]

theorem repNat_equiv (e : A ≃[L] B) (n : ℕ) : ∀ (S : A → Prop) (S' : B → Prop),
    (∀ x, S x ↔ S' (e x)) → (RepNat n S ↔ RepNat n S') := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S S' hS
    cases n with
    | zero => rw [RepNat, RepNat]; exact none_transport e.toEquiv hS
    | succ n =>
      rw [RepNat, RepNat]
      refine unique_transport e.toEquiv hS fun x => ?_
      refine and_congr ?_ (ih _ (by omega) _ _ fun y => relMap_equiv₂ e _ x y)
      exact iff_congr (relMap_equiv₁ e _ x) Iff.rfl

mutual
theorem repT_equiv (e : A ≃[L] B) : ∀ (t : PTree ℕ) (v : A), RepT t v ↔ RepT t (e v)
  | .node l cs, v => by
    rw [RepT, RepT]
    exact and_congr (repNat_equiv e l _ _ fun y => relMap_equiv₂ e _ v y)
      (repL_equiv e cs _ _ fun y => relMap_equiv₂ e _ v y)
theorem repL_equiv (e : A ≃[L] B) : ∀ (ts : List (PTree ℕ)) (S : A → Prop) (S' : B → Prop),
    (∀ x, S x ↔ S' (e x)) → (RepL ts S ↔ RepL ts S')
  | [], S, S', hS => by rw [RepL, RepL]; exact none_transport e.toEquiv hS
  | t :: ts, S, S', hS => by
    rw [RepL, RepL]
    exact unique_transport e.toEquiv hS fun x =>
      and_congr (repT_equiv e t x) (repL_equiv e ts _ _ fun y => relMap_equiv₂ e _ x y)
end

theorem repRoot_equiv (e : A ≃[L] B) (t : PTree ℕ) (S : A → Prop) (S' : B → Prop)
    (hS : ∀ x, S x ↔ S' (e x)) : RepRoot t S ↔ RepRoot t S' :=
  unique_transport e.toEquiv hS fun x => repT_equiv e t x

theorem holds_equiv (e : A ≃[L] B) : Holds A ↔ Holds B := by
  unfold Holds
  refine exists_congr fun Γ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h p hp
    obtain ⟨t, t', h1, h2, h3⟩ := h (e.symm p) ((relMap_equiv₁ e _ _).mpr (by simpa [IsPair] using hp))
    refine ⟨t, t', (repRoot_equiv e t _ _ fun y => ?_).mp h1,
      (repRoot_equiv e t' _ _ fun y => ?_).mp h2, h3⟩
    · have := relMap_equiv₂ e lttSrc (e.symm p) y; simpa [Src] using this
    · have := relMap_equiv₂ e lttTgt (e.symm p) y; simpa [Tgt] using this
  · intro h p hp
    obtain ⟨t, t', h1, h2, h3⟩ := h (e p) ((relMap_equiv₁ e _ _).mp hp)
    exact ⟨t, t', (repRoot_equiv e t _ _ fun y => relMap_equiv₂ e _ p y).mpr h1,
      (repRoot_equiv e t' _ _ fun y => relMap_equiv₂ e _ p y).mpr h2, h3⟩

end Iso

/-! ### Uniqueness of representations -/

section Unique

variable {A : Type} [L.Structure A]

theorem repNat_unique (n : ℕ) : ∀ (m : ℕ) (S : A → Prop), RepNat n S → RepNat m S → n = m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m S hn hm
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [RepNat] at hn; rw [RepNat] at hm
        obtain ⟨b, hb, -⟩ := hm
        exact (hn b hb).elim
    | succ n =>
      cases m with
      | zero =>
        rw [RepNat] at hn; rw [RepNat] at hm
        obtain ⟨b, hb, -⟩ := hn
        exact (hm b hb).elim
      | succ m =>
        rw [RepNat] at hn hm
        obtain ⟨b, hb, hbu, hb1, hbr⟩ := hn
        obtain ⟨b', hb', -, hb1', hbr'⟩ := hm
        obtain rfl := hbu b' hb'
        have h2 := ih _ (by omega) _ _ hbr hbr'
        have h3 : (n + 1) % 2 = (m + 1) % 2 := by
          by_cases h : One b'
          · have := hb1.mp h; have := hb1'.mp h; omega
          · have := mt hb1.mpr h; have := mt hb1'.mpr h; omega
        omega

mutual
theorem repT_unique : ∀ (t t' : PTree ℕ) (v : A), RepT t v → RepT t' v → t = t'
  | .node l cs, .node l' cs', v, h, h' => by
    rw [RepT] at h h'
    rw [repNat_unique l l' _ h.1 h'.1, repL_unique cs cs' _ h.2 h'.2]
theorem repL_unique : ∀ (ts ts' : List (PTree ℕ)) (S : A → Prop), RepL ts S → RepL ts' S → ts = ts'
  | [], [], _, _, _ => rfl
  | [], _ :: _, S, h, h' => by
    rw [RepL] at h; rw [RepL] at h'
    obtain ⟨c, hc, -⟩ := h'
    exact (h c hc).elim
  | _ :: _, [], S, h, h' => by
    rw [RepL] at h; rw [RepL] at h'
    obtain ⟨c, hc, -⟩ := h
    exact (h' c hc).elim
  | t :: ts, t' :: ts', S, h, h' => by
    rw [RepL] at h h'
    obtain ⟨c, hc, hcu, hct, hcs⟩ := h
    obtain ⟨c', hc', -, hct', hcs'⟩ := h'
    obtain rfl := hcu c' hc'
    rw [repT_unique t t' c' hct hct', repL_unique ts ts' _ hcs hcs']
end

theorem repRoot_unique {t t' : PTree ℕ} {S : A → Prop} (h : RepRoot t S) (h' : RepRoot t' S) :
    t = t' := by
  obtain ⟨r, hr, hru, hrt⟩ := h
  obtain ⟨r', hr', -, hrt'⟩ := h'
  obtain rfl := hru r' hr'
  exact repT_unique t t' r' hrt hrt'

end Unique

/-! ### Encoded instances represent their trees -/

section EncodedRep

variable (i : Instance)

theorem subtree?_append : ∀ (t : PTree ℕ) (p : List ℕ) (j : ℕ),
    t.subtree? (p ++ [j]) = (t.subtree? p).bind fun u => u.children[j]?
  | .node l cs, [], j => by
    simp only [List.nil_append, subtree?_cons, PTree.subtree?, Option.bind_some, PTree.children]
    cases cs[j]? <;> rfl
  | .node l cs, m :: p, j => by
    rw [List.cons_append, subtree?_cons, subtree?_cons]
    cases cs[m]? with
    | none => rfl
    | some c => exact subtree?_append c p j

theorem nodeAt_cons (k : ℕ) (s : Bool) (a : List ℕ) (j : ℕ) :
    nodeAt i k s (j :: a) = (nodeAt i k s a).bind fun u => u.children[j]? := by
  simp only [nodeAt, List.reverse_cons]
  cases i.pairs[k]? with
  | none => rfl
  | some pr => simp only [Option.bind_some]; exact subtree?_append _ _ _

theorem src_enc (x y : U i) : Src x y ↔ dSrc x.1 y.1 = true := Iff.rfl
theorem tgt_enc (x y : U i) : Tgt x y ↔ dTgt x.1 y.1 = true := Iff.rfl
theorem firstChild_enc (x y : U i) :
    FirstChild x y ↔ dFirstChild x.1 y.1 = true := Iff.rfl
theorem nextSibling_enc (x y : U i) :
    NextSibling x y ↔ dNextSibling x.1 y.1 = true := Iff.rfl
theorem firstBit_enc (x y : U i) : FirstBit x y ↔ dFirstBit x.1 y.1 = true := Iff.rfl
theorem nextBit_enc (x y : U i) : NextBit x y ↔ dNextBit x.1 y.1 = true := Iff.rfl
theorem isPair_enc (x : U i) :
    IsPair x ↔ (match x.1 with | .pair _ => true | _ => false) = true := Iff.rfl
theorem isNode_enc (x : U i) :
    IsNode x ↔ (match x.1 with | .node _ _ _ => true | _ => false) = true := Iff.rfl
theorem isBit_enc (x : U i) :
    IsBit x ↔ (match x.1 with | .bit _ _ _ _ => true | _ => false) = true := Iff.rfl
theorem one_enc (x : U i) :
    One x ↔ (match x.1 with
      | .bit k s a j => (labelAt i k s a).testBit j | _ => false) = true := Iff.rfl

theorem repNat_enc (k : ℕ) (s : Bool) (a : List ℕ) (u : PTree ℕ)
    (hu : nodeAt i k s a = some u) (n : ℕ) : ∀ j, u.label / 2 ^ j = n →
      RepNat n (fun y : U i => y.1 = .bit k s a j) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    have hmem : ∀ j', mem i (.bit k s a j') = true ↔ j' < u.label.size := by
      intro j'; simp [mem, hu]
    cases n with
    | zero =>
      rw [RepNat]
      rintro ⟨y, hy⟩ (rfl : y = _)
      have h1 := Nat.lt_size.mp ((hmem j).mp hy)
      have h2 : 0 < u.label / 2 ^ j := Nat.div_pos h1 (by positivity)
      omega
    | succ n =>
      have hlt : j < u.label.size := by
        rw [Nat.lt_size]
        by_contra h
        rw [Nat.div_eq_of_lt (by omega)] at hj
        omega
      rw [RepNat]
      refine ⟨⟨.bit k s a j, (hmem j).mpr hlt⟩, rfl, fun y hy => Subtype.ext hy, ?_, ?_⟩
      · rw [one_enc]
        simp only [labelAt, hu, Option.map_some, Option.getD_some,
          Nat.testBit_eq_decide_div_mod_eq, hj, decide_eq_true_eq]
      · have hfun : (NextBit (⟨.bit k s a j, (hmem j).mpr hlt⟩ : U i)) =
            fun y : U i => y.1 = .bit k s a (j + 1) := by
          funext y
          rw [nextBit_enc]
          obtain ⟨y, hy⟩ := y
          cases y <;> simp [dNextBit]
        rw [hfun]
        refine ih _ (by omega) (j + 1) ?_
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hj]

mutual
theorem repT_enc (k : ℕ) (s : Bool) : ∀ (u : PTree ℕ) (a : List ℕ)
    (h : mem i (.node k s a) = true), nodeAt i k s a = some u →
      RepT u (⟨.node k s a, h⟩ : U i)
  | .node l cs, a, h, hu => by
    rw [RepT]
    constructor
    · have hfun : (FirstBit (⟨.node k s a, h⟩ : U i)) =
          fun y : U i => y.1 = .bit k s a 0 := by
        funext y
        rw [firstBit_enc]
        obtain ⟨y, hy⟩ := y
        cases y <;> simp [dFirstBit]
      rw [hfun]
      exact repNat_enc i k s a _ hu l 0 (by simp [PTree.label])
    · have hfun : (FirstChild (⟨.node k s a, h⟩ : U i)) =
          fun y : U i => y.1 = .node k s (0 :: a) := by
        funext y
        rw [firstChild_enc]
        obtain ⟨y, hy⟩ := y
        cases y <;> simp [dFirstChild]
      rw [hfun]
      exact repL_enc k s cs a 0 l cs hu rfl
theorem repL_enc (k : ℕ) (s : Bool) : ∀ (cs : List (PTree ℕ)) (a : List ℕ) (j l : ℕ)
    (allcs : List (PTree ℕ)), nodeAt i k s a = some (.node l allcs) → allcs.drop j = cs →
      RepL cs (fun y : U i => y.1 = .node k s (j :: a))
  | [], a, j, l, allcs, hu, hd => by
    rw [RepL]
    rintro ⟨y, hy⟩ (rfl : y = _)
    simp only [mem, nodeAt_cons, hu, Option.bind_some, PTree.children] at hy
    rw [List.drop_eq_nil_iff] at hd
    simp [List.getElem?_eq_none hd] at hy
  | c :: cs, a, j, l, allcs, hu, hd => by
    rw [RepL]
    have hc : nodeAt i k s (j :: a) = some c := by
      rw [nodeAt_cons, hu, Option.bind_some, PTree.children]
      have := congrArg List.head? hd
      rwa [List.head?_drop] at this
    have hm : mem i (.node k s (j :: a)) = true := by simp [mem, hc]
    refine ⟨⟨_, hm⟩, rfl, fun y hy => Subtype.ext hy, repT_enc k s c (j :: a) hm hc, ?_⟩
    have hfun : (NextSibling (⟨.node k s (j :: a), hm⟩ : U i)) =
        fun y : U i => y.1 = .node k s ((j + 1) :: a) := by
      funext y
      rw [nextSibling_enc]
      obtain ⟨y, hy⟩ := y
      cases y <;> simp [dNextSibling]
    rw [hfun]
    refine repL_enc k s cs a (j + 1) l allcs hu ?_
    rw [← List.drop_drop, hd]
    rfl
end

theorem repRoot_enc (k : ℕ) (pr : PTree ℕ × PTree ℕ) (hk : i.pairs[k]? = some pr) (s : Bool)
    (S : U i → Prop) (hS : ∀ y : U i, S y ↔ y.1 = .node k s []) :
    RepRoot (side pr s) S := by
  have hu : nodeAt i k s [] = some (side pr s) := by simp [nodeAt, hk, PTree.subtree?]
  have hm : mem i (.node k s []) = true := by simp [mem, hu]
  exact ⟨⟨_, hm⟩, (hS _).mpr rfl, fun y hy => Subtype.ext ((hS y).mp hy),
    repT_enc i k s _ [] hm hu⟩

theorem holds_enc_iff : Holds (U i) ↔ IsYes i := by
  unfold Holds IsYes
  refine exists_congr fun Γ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have hsrc : ∀ (k : ℕ) (y : U i) (h : mem i (.pair k) = true),
      Src (⟨.pair k, h⟩ : U i) y ↔ y.1 = .node k false [] := by
    intro k y h
    rw [src_enc]
    obtain ⟨y, hy⟩ := y
    cases y <;> simp [dSrc]
  have htgt : ∀ (k : ℕ) (y : U i) (h : mem i (.pair k) = true),
      Tgt (⟨.pair k, h⟩ : U i) y ↔ y.1 = .node k true [] := by
    intro k y h
    rw [tgt_enc]
    obtain ⟨y, hy⟩ := y
    cases y <;> simp [dTgt]
  constructor
  · intro h pr hpr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpr
    have hm : mem i (.pair k) = true := by simp [mem, hk]
    obtain ⟨t, t', h1, h2, h3⟩ := h ⟨.pair k, hm⟩ rfl
    have e1 := repRoot_unique h1
      (repRoot_enc i k _ (List.getElem?_eq_getElem hk) false _ (fun y => hsrc k y hm))
    have e2 := repRoot_unique h2
      (repRoot_enc i k _ (List.getElem?_eq_getElem hk) true _ (fun y => htgt k y hm))
    rw [e1, e2] at h3
    exact h3
  · rintro h ⟨x, hx⟩ hp
    cases x with
    | pair k =>
      have hk : k < i.pairs.length := by simpa [mem] using hx
      refine ⟨_, _, repRoot_enc i k _ (List.getElem?_eq_getElem hk) false _
        (fun y => hsrc k y hx), repRoot_enc i k _ (List.getElem?_eq_getElem hk) true _
        (fun y => htgt k y hx), h _ (List.getElem_mem hk)⟩
    | node => exact absurd hp (by simp [isPair_enc])
    | bit => exact absurd hp (by simp [isPair_enc])

end EncodedRep

/-! ### Well-formedness -/

/-- The first-order sentence of well-formedness, the conjunction of:
1. every element is exactly one of a pair, a node, or a bit;
2. `src`, `tgt` go from pairs to nodes, `firstChild`, `nextSibling` from nodes to nodes,
   `firstBit` from nodes to bits, `nextBit` from bits to bits;
3. only bits are marked `one`;
4. every pair has a `src` and a `tgt`;
5. every pointer relation is functional (at most one successor);
6. every pointer relation is injective (at most one predecessor);
7. no element is the target of pointers of two different kinds;
8. every node is the target of a `src`, `tgt`, `firstChild` or `nextSibling` pointer, and
   every bit of a `firstBit` or `nextBit` pointer;
9. roots (targets of `src` or `tgt`) have no `nextSibling`;
10. the last bit of every chain of bits is `one` (no leading zeros). -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, (lttPair(x) ∨ lttNode(x) ∨ lttBit(x)) ∧ ¬ (lttPair(x) ∧ lttNode(x)) ∧
      ¬ (lttPair(x) ∧ lttBit(x)) ∧ ¬ (lttNode(x) ∧ lttBit(x))) ∧
    (∀ x, ∀ y, (lttSrc(x, y) → lttPair(x) ∧ lttNode(y)) ∧ (lttTgt(x, y) → lttPair(x) ∧ lttNode(y)) ∧
      (lttFirstChild(x, y) → lttNode(x) ∧ lttNode(y)) ∧
      (lttNextSibling(x, y) → lttNode(x) ∧ lttNode(y)) ∧
      (lttFirstBit(x, y) → lttNode(x) ∧ lttBit(y)) ∧ (lttNextBit(x, y) → lttBit(x) ∧ lttBit(y))) ∧
    (∀ x, lttOne(x) → lttBit(x)) ∧
    (∀ x, lttPair(x) → (∃ y, lttSrc(x, y)) ∧ (∃ y, lttTgt(x, y))) ∧
    (∀ x, ∀ y, ∀ z, (lttSrc(x, y) ∧ lttSrc(x, z) → y ≐ z) ∧ (lttTgt(x, y) ∧ lttTgt(x, z) → y ≐ z) ∧
      (lttFirstChild(x, y) ∧ lttFirstChild(x, z) → y ≐ z) ∧
      (lttNextSibling(x, y) ∧ lttNextSibling(x, z) → y ≐ z) ∧
      (lttFirstBit(x, y) ∧ lttFirstBit(x, z) → y ≐ z) ∧
      (lttNextBit(x, y) ∧ lttNextBit(x, z) → y ≐ z)) ∧
    (∀ x, ∀ y, ∀ z, (lttSrc(x, z) ∧ lttSrc(y, z) → x ≐ y) ∧ (lttTgt(x, z) ∧ lttTgt(y, z) → x ≐ y) ∧
      (lttFirstChild(x, z) ∧ lttFirstChild(y, z) → x ≐ y) ∧
      (lttNextSibling(x, z) ∧ lttNextSibling(y, z) → x ≐ y) ∧
      (lttFirstBit(x, z) ∧ lttFirstBit(y, z) → x ≐ y) ∧
      (lttNextBit(x, z) ∧ lttNextBit(y, z) → x ≐ y)) ∧
    (∀ x, ∀ y, ∀ z, ¬ (lttSrc(x, z) ∧ lttTgt(y, z)) ∧ ¬ (lttSrc(x, z) ∧ lttFirstChild(y, z)) ∧
      ¬ (lttSrc(x, z) ∧ lttNextSibling(y, z)) ∧ ¬ (lttTgt(x, z) ∧ lttFirstChild(y, z)) ∧
      ¬ (lttTgt(x, z) ∧ lttNextSibling(y, z)) ∧ ¬ (lttFirstChild(x, z) ∧ lttNextSibling(y, z)) ∧
      ¬ (lttFirstBit(x, z) ∧ lttNextBit(y, z))) ∧
    (∀ z, (lttNode(z) → ∃ x, lttSrc(x, z) ∨ lttTgt(x, z) ∨ lttFirstChild(x, z) ∨
        lttNextSibling(x, z)) ∧ (lttBit(z) → ∃ x, lttFirstBit(x, z) ∨ lttNextBit(x, z))) ∧
    (∀ x, ∀ y, ∀ z, (lttSrc(x, y) → ¬ lttNextSibling(y, z)) ∧ (lttTgt(x, y) → ¬ lttNextSibling(y, z))) ∧
    (∀ x, lttBit(x) ∧ ¬ (∃ y, lttNextBit(x, y)) → lttOne(x))

/-- Well-formedness, as a Lean proposition (the meaning of `wfSentence`). -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, (IsPair x ∨ IsNode x ∨ IsBit x) ∧ ¬ (IsPair x ∧ IsNode x) ∧
      ¬ (IsPair x ∧ IsBit x) ∧ ¬ (IsNode x ∧ IsBit x)) ∧
    (∀ x y : A, (Src x y → IsPair x ∧ IsNode y) ∧ (Tgt x y → IsPair x ∧ IsNode y) ∧
      (FirstChild x y → IsNode x ∧ IsNode y) ∧ (NextSibling x y → IsNode x ∧ IsNode y) ∧
      (FirstBit x y → IsNode x ∧ IsBit y) ∧ (NextBit x y → IsBit x ∧ IsBit y)) ∧
    (∀ x : A, One x → IsBit x) ∧
    (∀ x : A, IsPair x → (∃ y, Src x y) ∧ (∃ y, Tgt x y)) ∧
    (∀ x y z : A, (Src x y ∧ Src x z → y = z) ∧ (Tgt x y ∧ Tgt x z → y = z) ∧
      (FirstChild x y ∧ FirstChild x z → y = z) ∧ (NextSibling x y ∧ NextSibling x z → y = z) ∧
      (FirstBit x y ∧ FirstBit x z → y = z) ∧ (NextBit x y ∧ NextBit x z → y = z)) ∧
    (∀ x y z : A, (Src x z ∧ Src y z → x = y) ∧ (Tgt x z ∧ Tgt y z → x = y) ∧
      (FirstChild x z ∧ FirstChild y z → x = y) ∧ (NextSibling x z ∧ NextSibling y z → x = y) ∧
      (FirstBit x z ∧ FirstBit y z → x = y) ∧ (NextBit x z ∧ NextBit y z → x = y)) ∧
    (∀ x y z : A, ¬ (Src x z ∧ Tgt y z) ∧ ¬ (Src x z ∧ FirstChild y z) ∧
      ¬ (Src x z ∧ NextSibling y z) ∧ ¬ (Tgt x z ∧ FirstChild y z) ∧
      ¬ (Tgt x z ∧ NextSibling y z) ∧ ¬ (FirstChild x z ∧ NextSibling y z) ∧
      ¬ (FirstBit x z ∧ NextBit y z)) ∧
    (∀ z : A, (IsNode z → ∃ x, Src x z ∨ Tgt x z ∨ FirstChild x z ∨ NextSibling x z) ∧
      (IsBit z → ∃ x, FirstBit x z ∨ NextBit x z)) ∧
    (∀ x y z : A, (Src x y → ¬ NextSibling y z) ∧ (Tgt x y → ¬ NextSibling y z)) ∧
    (∀ x : A, IsBit x ∧ ¬ (∃ y, NextBit x y) → One x)

theorem realize_wf (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_sup,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_not,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.isValue, IsPair, IsNode, IsBit, Src, Tgt,
    FirstChild, NextSibling, FirstBit, NextBit, One]

/-! ### Encoded instances are well-formed -/

section WFEnc

variable (i : Instance)

theorem wf_sorts : ∀ x : U i, (IsPair x ∨ IsNode x ∨ IsBit x) ∧ ¬ (IsPair x ∧ IsNode x) ∧
      ¬ (IsPair x ∧ IsBit x) ∧ ¬ (IsNode x ∧ IsBit x) := by
  rintro ⟨x, hx⟩
  simp only [isPair_enc, isNode_enc, isBit_enc]
  cases x <;> simp

theorem wf_typing : ∀ x y : U i, (Src x y → IsPair x ∧ IsNode y) ∧ (Tgt x y → IsPair x ∧ IsNode y) ∧
      (FirstChild x y → IsNode x ∧ IsNode y) ∧ (NextSibling x y → IsNode x ∧ IsNode y) ∧
      (FirstBit x y → IsNode x ∧ IsBit y) ∧ (NextBit x y → IsBit x ∧ IsBit y) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [isPair_enc, isNode_enc, isBit_enc, src_enc, tgt_enc, firstChild_enc, nextSibling_enc, firstBit_enc, nextBit_enc]
  cases x <;> cases y <;> simp [dSrc, dTgt, dFirstChild, dNextSibling, dFirstBit, dNextBit]

theorem wf_fun : ∀ x y z : U i, (Src x y ∧ Src x z → y = z) ∧ (Tgt x y ∧ Tgt x z → y = z) ∧
      (FirstChild x y ∧ FirstChild x z → y = z) ∧ (NextSibling x y ∧ NextSibling x z → y = z) ∧
      (FirstBit x y ∧ FirstBit x z → y = z) ∧ (NextBit x y ∧ NextBit x z → y = z) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  simp only [src_enc, tgt_enc, firstChild_enc, nextSibling_enc, firstBit_enc, nextBit_enc, Subtype.mk.injEq]
  cases x <;> cases y <;> cases z <;> simp [dSrc, dTgt, dFirstChild, dNextSibling, dFirstBit, dNextBit] <;> grind

theorem wf_inj : ∀ x y z : U i, (Src x z ∧ Src y z → x = y) ∧ (Tgt x z ∧ Tgt y z → x = y) ∧
      (FirstChild x z ∧ FirstChild y z → x = y) ∧ (NextSibling x z ∧ NextSibling y z → x = y) ∧
      (FirstBit x z ∧ FirstBit y z → x = y) ∧ (NextBit x z ∧ NextBit y z → x = y) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  simp only [src_enc, tgt_enc, firstChild_enc, nextSibling_enc, firstBit_enc, nextBit_enc, Subtype.mk.injEq]
  cases x <;> cases y <;> cases z <;> simp [dSrc, dTgt, dFirstChild, dNextSibling, dFirstBit, dNextBit] <;> grind

theorem wf_excl : ∀ x y z : U i, ¬ (Src x z ∧ Tgt y z) ∧ ¬ (Src x z ∧ FirstChild y z) ∧
      ¬ (Src x z ∧ NextSibling y z) ∧ ¬ (Tgt x z ∧ FirstChild y z) ∧
      ¬ (Tgt x z ∧ NextSibling y z) ∧ ¬ (FirstChild x z ∧ NextSibling y z) ∧
      ¬ (FirstBit x z ∧ NextBit y z) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  simp only [src_enc, tgt_enc, firstChild_enc, nextSibling_enc, firstBit_enc, nextBit_enc]
  cases x <;> cases y <;> cases z <;> simp [dSrc, dTgt, dFirstChild, dNextSibling, dFirstBit, dNextBit] <;> grind

theorem wf_rootSib : ∀ x y z : U i, (Src x y → ¬ NextSibling y z) ∧ (Tgt x y → ¬ NextSibling y z) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  simp only [src_enc, tgt_enc, nextSibling_enc]
  cases x <;> cases y <;> cases z <;> simp [dSrc, dTgt, dNextSibling]; grind

theorem wf_one : ∀ x : U i, One x → IsBit x := by
  rintro ⟨x, hx⟩
  simp only [one_enc, isBit_enc]
  cases x <;> simp

theorem mem_node_iff (k : ℕ) (s : Bool) (a : List ℕ) :
    mem i (.node k s a) = true ↔ ∃ u, nodeAt i k s a = some u := by
  simp [mem, Option.isSome_iff_exists]

theorem mem_pair_of_node {k : ℕ} {s : Bool} {a : List ℕ} (h : mem i (.node k s a) = true) :
    mem i (.pair k) = true := by
  simp only [mem, nodeAt, Option.isSome_bind] at h ⊢
  cases hk : i.pairs[k]? with
  | none => simp [hk] at h
  | some pr => simp [(List.getElem?_eq_some_iff.mp hk).1]

theorem wf_roots : ∀ x : U i, IsPair x → (∃ y, Src x y) ∧ (∃ y, Tgt x y) := by
  rintro ⟨x, hx⟩ hp
  cases x with
  | pair k =>
    have hk : k < i.pairs.length := by simpa [mem] using hx
    have h0 : ∀ s, mem i (.node k s []) = true := by
      intro s; simp [mem, nodeAt, List.getElem?_eq_getElem hk, PTree.subtree?]
    exact ⟨⟨⟨_, h0 false⟩, by simp [src_enc, dSrc]⟩, ⟨⟨_, h0 true⟩, by simp [tgt_enc, dTgt]⟩⟩
  | node => simp [isPair_enc] at hp
  | bit => simp [isPair_enc] at hp

theorem wf_incoming : ∀ z : U i, (IsNode z → ∃ x, Src x z ∨ Tgt x z ∨ FirstChild x z ∨ NextSibling x z) ∧
      (IsBit z → ∃ x, FirstBit x z ∨ NextBit x z) := by
  rintro ⟨z, hz⟩
  cases z with
  | pair k => simp [isNode_enc, isBit_enc]
  | node k s a =>
    refine ⟨fun _ => ?_, fun h => by simp [isBit_enc] at h⟩
    rcases a with _ | ⟨j, a⟩
    · refine ⟨⟨.pair k, mem_pair_of_node i hz⟩, ?_⟩
      cases s <;> simp [src_enc, tgt_enc, dSrc, dTgt]
    · obtain ⟨u, hu⟩ := (mem_node_iff i k s _).mp hz
      rw [nodeAt_cons] at hu
      cases hpa : nodeAt i k s a with
      | none => simp [hpa] at hu
      | some w =>
        rw [hpa, Option.bind_some] at hu
        cases j with
        | zero =>
          exact ⟨⟨.node k s a, by simp [mem, hpa]⟩, Or.inr (Or.inr (Or.inl
            (by simp [firstChild_enc, dFirstChild])))⟩
        | succ j =>
          have hj : mem i (.node k s (j :: a)) = true := by
            have := (List.getElem?_eq_some_iff.mp hu).1
            simp [mem, nodeAt_cons, hpa, List.getElem?_eq_getElem (show j < w.children.length by omega)]
          exact ⟨⟨.node k s (j :: a), hj⟩, Or.inr (Or.inr (Or.inr
            (by simp [nextSibling_enc, dNextSibling])))⟩
  | bit k s a j =>
    refine ⟨fun h => by simp [isNode_enc] at h, fun _ => ?_⟩
    cases hn : nodeAt i k s a with
    | none => simp [mem, hn] at hz
    | some u =>
      have hjs : j < u.label.size := by simpa [mem, hn] using hz
      cases j with
      | zero =>
        exact ⟨⟨.node k s a, by simp [mem, hn]⟩, Or.inl (by simp [firstBit_enc, dFirstBit])⟩
      | succ j =>
        exact ⟨⟨.bit k s a j, by simp [mem, hn]; omega⟩, Or.inr (by simp [nextBit_enc, dNextBit])⟩

theorem testBit_top (m : ℕ) (h : 0 < m) : m.testBit (m.size - 1) = true := by
  have hs : 0 < m.size := Nat.size_pos.mpr h
  have h1 : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.mp (by omega)
  have h2 : m < 2 ^ m.size := Nat.lt_size_self m
  have h3 : 2 ^ m.size = 2 * 2 ^ (m.size - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : m / 2 ^ (m.size - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by rw [h3] at h2; linarith)
  simp [Nat.testBit_eq_decide_div_mod_eq, h4]

theorem wf_top : ∀ x : U i, IsBit x ∧ ¬ (∃ y, NextBit x y) → One x := by
  rintro ⟨x, hx⟩ ⟨hb, hn⟩
  cases x with
  | pair => simp [isBit_enc] at hb
  | node => simp [isBit_enc] at hb
  | bit k s a j =>
    cases hu : nodeAt i k s a with
    | none => simp [mem, hu] at hx
    | some u =>
      have hjs : j < u.label.size := by simpa [mem, hu] using hx
      have hj : j + 1 = u.label.size := by
        by_contra hne
        exact hn ⟨⟨.bit k s a (j + 1), by simp [mem, hu]; omega⟩, by simp [nextBit_enc, dNextBit]⟩
      have hpos : 0 < u.label := Nat.size_pos.mp (by omega)
      rw [one_enc]
      simp only [labelAt, hu, Option.map_some, Option.getD_some]
      rw [show j = u.label.size - 1 by omega]
      exact testBit_top _ hpos

theorem wf_enc : WF (U i) :=
  ⟨wf_sorts i, wf_typing i, wf_one i, wf_roots i, wf_fun i, wf_inj i, wf_excl i, wf_incoming i,
    wf_rootSib i, wf_top i⟩

end WFEnc

/-- `LearningTreeTransformations` with `s = 3` and `r = 2`, on finite structures of `L`
(see `Holds`). -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => holds_equiv e

/-- Well-formed structures: the first-order sentence `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- The encoding is faithful: an instance is a yes-instance if and only if its encoding
is well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro i
  change IsYes i ↔ (U i ⊨ wfSentence) ∧ Holds (U i)
  rw [realize_wf, holds_enc_iff]
  exact ⟨fun h => ⟨wf_enc i, h⟩, And.right⟩

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The elements `y` with `R x y`, in increasing order. -/
def succs (R : L.Relations 2) (x : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter fun y => S.relBool R ![x, y]

/-- The unique `y` with `R x y`, if any: `some none` if there is none, `none` (failure) if
there are several. -/
def next (R : L.Relations 2) (x : Fin S.card) : Option (Option (Fin S.card)) :=
  match succs S R x with
  | [] => some none
  | [y] => some (some y)
  | _ :: _ :: _ => none

/-- The bits of the chain starting at `o` and following `nextBit`, least significant
first (`true` for a bit marked `one`), read with fuel `f`. Fails on branching and when
the fuel runs out. -/
def decBits : ℕ → Option (Fin S.card) → Option (List Bool)
  | _, none => some []
  | 0, some _ => none
  | f + 1, some b =>
    (next S lttNextBit b).bind fun nb =>
      (decBits f nb).map fun r => S.relBool lttOne ![b] :: r

/-- The number written in binary by a list of bits, least significant first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * bitsVal bs + b.toNat

/-- The number written by the chain of bits starting at `o`, read by `decBits` with fuel
`S.card`. Fails when `decBits` fails and on a leading zero (a last bit not marked `one`). -/
def decNat (o : Option (Fin S.card)) : Option ℕ :=
  match decBits S S.card o with
  | none => none
  | some bs =>
    match bs.getLast? with
    | some false => none
    | _ => some (bitsVal bs)

/-- The trees of the sibling chain starting at `o`. For each node `c` of the chain: its
label, read by `decNat` from `firstBit c`; its children, the trees of the chain starting at
`firstChild c`; then the chain continues at `nextSibling c`. Fails when a pointer has two
successors or a label cannot be read. The recursion runs on a budget, one unit per call:
one call per node and one per end of a chain. -/
def decChain : Option (Fin S.card) → Coding.Budget (List (PTree ℕ)) :=
  Coding.Budget.fix fun rec o =>
    match o with
    | none => pure []
    | some c => do
      let ob ← Coding.Budget.ofOption (next S lttFirstBit c)
      let l ← Coding.Budget.ofOption (decNat S ob)
      let oc ← Coding.Budget.ofOption (next S lttFirstChild c)
      let cs ← rec oc
      let on ← Coding.Budget.ofOption (next S lttNextSibling c)
      let ts ← rec on
      pure (.node l cs :: ts)

/-- Read the tree whose root is the unique `y` with `R p y`: the sibling chain starting at
`y`, read by `decChain` with the budget `2 * S.card + 1`, has to consist of one tree. -/
def decRoot (R : L.Relations 2) (p : Fin S.card) : Option (PTree ℕ) :=
  match next S R p with
  | some (some r) =>
    match (decChain S (some r)).run (2 * S.card + 1) with
    | some [t] => some t
    | _ => none
  | _ => none

/-- Read the pair of trees of the pair element `p`. -/
def decPair (p : Fin S.card) : Option (PTree ℕ × PTree ℕ) :=
  (decRoot S lttSrc p).bind fun t => (decRoot S lttTgt p).bind fun t' => some (t, t')

/-- Read the pairs of trees of a list of pair elements. -/
def decPairs : List (Fin S.card) → Option (List (PTree ℕ × PTree ℕ))
  | [] => some []
  | p :: ps => (decPair S p).bind fun pr => (decPairs ps).bind fun prs => some (pr :: prs)

/-- The decoder: the pairs of trees of the pair elements, in the order of the universe. -/
def decode : Option Instance :=
  (decPairs S ((List.finRange S.card).filter fun p => S.relBool lttPair ![p])).map
    fun prs => ⟨prs⟩

theorem next_spec {R : L.Relations 2} {x : Fin S.card} {o : Option (Fin S.card)}
    (h : next S R x = some o) (y : Fin S.card) :
    S.relBool R ![x, y] = true ↔ o = some y := by
  have hmem : ∀ y, y ∈ succs S R x ↔ S.relBool R ![x, y] = true := by
    intro y; simp [succs]
  unfold next at h
  split at h
  · next hs =>
    cases h
    rw [← hmem, hs]; simp
  · next y0 hs =>
    cases h
    rw [← hmem, hs]; simp [eq_comm]
  · cases h

theorem next_ne_none {R : L.Relations 2} {x : Fin S.card}
    (hf : ∀ y z, S.relBool R ![x, y] = true → S.relBool R ![x, z] = true → y = z) :
    next S R x ≠ none := by
  unfold next
  split
  · simp
  · simp
  · next a b l hs =>
    have hnd : (succs S R x).Nodup := (List.nodup_finRange _).filter _
    rw [hs] at hnd
    have ha : a ∈ succs S R x := by rw [hs]; simp
    have hb : b ∈ succs S R x := by rw [hs]; simp
    simp only [succs, List.mem_filter] at ha hb
    have := hf a b ha.2 hb.2
    subst this
    simp at hnd

theorem nextFun_eq {R : L.Relations 2} {x : Fin S.card} {o : Option (Fin S.card)}
    (h : next S R x = some o) :
    (fun y : Fin S.card => RelMap R ![x, y]) = fun y => o = some y :=
  funext fun y => propext (next_spec S h y)

/-- The step of the recursion of `decChain`. -/
def chainStep (rec : Option (Fin S.card) → Coding.Budget (List (PTree ℕ))) :
    Option (Fin S.card) → Coding.Budget (List (PTree ℕ))
  | none => pure []
  | some c => do
    let ob ← Coding.Budget.ofOption (next S lttFirstBit c)
    let l ← Coding.Budget.ofOption (decNat S ob)
    let oc ← Coding.Budget.ofOption (next S lttFirstChild c)
    let cs ← rec oc
    let on ← Coding.Budget.ofOption (next S lttNextSibling c)
    let ts ← rec on
    pure (.node l cs :: ts)

theorem decChain_eq : decChain S = Coding.Budget.fix (chainStep S) := rfl

theorem raw_fixAux_bind {α β γ : Type} (F : (α → Coding.Budget β) → α → Coding.Budget β)
    (d : ℕ) (a : α) (f : β → Coding.Budget γ) (n : ℕ) :
    (Coding.Budget.fixAux F d a >>= f).raw n =
      ((Coding.Budget.fixAux F d a).raw n).bind fun q => (f q.1).raw q.2 := by
  rw [Coding.Budget.raw_bind]
  rcases (Coding.Budget.fixAux F d a).raw n with _ | ⟨a, m⟩ <;> rfl

theorem raw_ofOption_bind {α β : Type} (o : Option α) (f : α → Coding.Budget β) (n : ℕ) :
    (Coding.Budget.ofOption o >>= f).raw n = o.bind fun a => (f a).raw n := by
  cases o <;> rfl

theorem bitsVal_ne_zero : ∀ (bs : List Bool), bs ≠ [] → bs.getLast? ≠ some false →
    bitsVal bs ≠ 0
  | [], h, _ => (h rfl).elim
  | [x], _, h => by cases x <;> simp_all [bitsVal]
  | x :: y :: bs, _, h => by
    have := bitsVal_ne_zero (y :: bs) (by simp) (by simpa [List.getLast?_cons_cons] using h)
    simp only [bitsVal] at this ⊢
    omega

theorem decBits_sound : ∀ (f : ℕ) (o : Option (Fin S.card)) (bs : List Bool),
    decBits S f o = some bs → bs.getLast? ≠ some false →
      RepNat (bitsVal bs) (fun y : Fin S.card => o = some y)
  | f, none, bs, h, _ => by
    simp only [decBits, Option.some.injEq] at h
    subst h
    rw [bitsVal, RepNat]
    simp
  | 0, some b, bs, h, _ => by simp [decBits] at h
  | f + 1, some b, bs, h, hl => by
    simp only [decBits] at h
    obtain ⟨nb, hnb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp h
    have hl' : bs'.getLast? ≠ some false := by
      cases bs' with
      | nil => simp
      | cons y bs'' => simpa [List.getLast?_cons_cons] using hl
    have ih := (nextFun_eq S hnb) ▸ decBits_sound f nb bs' hbs' hl'
    have hne : bitsVal (S.relBool lttOne ![b] :: bs') ≠ 0 := bitsVal_ne_zero _ (by simp) hl
    obtain ⟨m, hm⟩ : ∃ m, bitsVal (S.relBool lttOne ![b] :: bs') = m + 1 :=
      ⟨bitsVal (S.relBool lttOne ![b] :: bs') - 1, by omega⟩
    rw [hm, RepNat]
    simp only [bitsVal] at hm
    refine ⟨b, rfl, fun b' hb' => (Option.some.inj hb').symm, ?_, ?_⟩
    · change S.relBool lttOne ![b] = true ↔ _
      cases hx : S.relBool lttOne ![b] <;> simp only [hx, Bool.toNat_false, Bool.toNat_true] at hm <;>
        simp <;> omega
    · rw [show (m + 1) / 2 = bitsVal bs' by
        cases hx : S.relBool lttOne ![b] <;> simp only [hx, Bool.toNat_false, Bool.toNat_true] at hm <;>
          omega]
      exact ih

theorem decNat_sound {o : Option (Fin S.card)} {n : ℕ} (h : decNat S o = some n) :
    RepNat n (fun y : Fin S.card => o = some y) := by
  unfold decNat at h
  split at h
  · cases h
  · next bs hbs =>
    split at h
    · cases h
    · next hl =>
      cases h
      exact decBits_sound S _ o bs hbs hl

theorem chainStep_sound : ∀ (d : ℕ) (o : Option (Fin S.card)) (b : ℕ) (ts : List (PTree ℕ))
    (b' : ℕ), (Coding.Budget.fixAux (chainStep S) d o).raw b = some (ts, b') →
      RepL ts (fun y : Fin S.card => o = some y)
  | 0, o, b, ts, b', h => by simp at h
  | d + 1, o, 0, ts, b', h => by simp at h
  | d + 1, none, b + 1, ts, b', h => by
    rw [Coding.Budget.raw_fixAux_succ] at h
    simp only [chainStep, Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [RepL]
    simp
  | d + 1, some c, b + 1, ts, b', h => by
    rw [Coding.Budget.raw_fixAux_succ] at h
    simp only [chainStep, raw_ofOption_bind, raw_fixAux_bind, Coding.Budget.raw_pure] at h
    obtain ⟨ob, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oc, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨cs, m4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨on, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ts', m6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [RepL]
    refine ⟨c, rfl, fun c' hc' => (Option.some.inj hc').symm, ?_, ?_⟩
    · rw [RepT, show (FirstBit c : Fin S.card → Prop) = _ from nextFun_eq S h1,
        show (FirstChild c : Fin S.card → Prop) = _ from nextFun_eq S h3]
      exact ⟨decNat_sound S h2, chainStep_sound d oc b cs m4 h4⟩
    · rw [show (NextSibling c : Fin S.card → Prop) = _ from nextFun_eq S h5]
      exact chainStep_sound d on m4 ts' m6 h6

theorem decRoot_sound {R : L.Relations 2} {p : Fin S.card} {t : PTree ℕ}
    (h : decRoot S R p = some t) : RepRoot t (fun y : Fin S.card => RelMap R ![p, y]) := by
  unfold decRoot at h
  split at h
  · next r hr =>
    split at h
    · next t' hrun =>
      cases h
      obtain ⟨m, hm⟩ := Coding.Budget.run_eq_some.mp hrun
      rw [decChain_eq, Coding.Budget.raw_fix] at hm
      have hl := chainStep_sound S _ _ _ _ _ hm
      rw [RepL] at hl
      obtain ⟨c, hc, -, ht, -⟩ := hl
      cases hc
      exact ⟨r, (next_spec S hr r).mpr rfl,
        fun r' h' => (Option.some.inj ((next_spec S hr r').mp h')).symm, ht⟩
    · cases h
  · cases h

theorem decPair_sound {p : Fin S.card} {pr : PTree ℕ × PTree ℕ} (h : decPair S p = some pr) :
    RepRoot pr.1 (Src p) ∧ RepRoot pr.2 (Tgt p) := by
  simp only [decPair] at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', ht', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨decRoot_sound S ht, decRoot_sound S ht'⟩

theorem decPairs_spec : ∀ (ps : List (Fin S.card)) (prs : List (PTree ℕ × PTree ℕ)),
    decPairs S ps = some prs →
      (∀ pr ∈ prs, ∃ p ∈ ps, decPair S p = some pr) ∧ (∀ p ∈ ps, ∃ pr ∈ prs, decPair S p = some pr)
  | [], prs, h => by
    simp only [decPairs, Option.some.injEq] at h
    subst h
    simp
  | p :: ps, prs, h => by
    simp only [decPairs] at h
    obtain ⟨pr, hpr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨prs', hprs', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ih1, ih2⟩ := decPairs_spec ps prs' hprs'
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨p, List.mem_cons_self, hpr⟩
      · obtain ⟨q, hq, hq'⟩ := ih1 x hx
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨pr, List.mem_cons_self, hpr⟩
      · obtain ⟨x, hx, hx'⟩ := ih2 q hq
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

theorem decode_sound (i : Instance) (hi : i ∈ decode S) : IsYes i ↔ problem (Fin S.card) := by
  change IsYes i ↔ Holds (Fin S.card)
  obtain ⟨prs, hprs, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨h1, h2⟩ := decPairs_spec S _ prs hprs
  have hmem : ∀ p : Fin S.card, p ∈ (List.finRange S.card).filter
      (fun p => S.relBool lttPair ![p]) ↔ IsPair p := by
    intro p; simp [IsPair]
  unfold IsYes Holds
  refine exists_congr fun Γ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h p hp
    obtain ⟨pr, hpr, hd⟩ := h2 p ((hmem p).mpr hp)
    obtain ⟨r1, r2⟩ := decPair_sound S hd
    exact ⟨pr.1, pr.2, r1, r2, h pr hpr⟩
  · intro h pr hpr
    obtain ⟨p, hp, hd⟩ := h1 pr hpr
    obtain ⟨r1, r2⟩ := decPair_sound S hd
    obtain ⟨t, t', h1', h2', h3⟩ := h p ((hmem p).mp hp)
    rw [repRoot_unique r1 h1', repRoot_unique r2 h2']
    exact h3

end Decoder

/-! ### Paths in well-formed structures -/

section Paths

variable {A : Type} [L.Structure A]

/-- The pointers of a structure, all kinds together. -/
def Edge (x y : A) : Prop :=
  Src x y ∨ Tgt x y ∨ FirstChild x y ∨ NextSibling x y ∨ FirstBit x y ∨ NextBit x y

theorem edge_inj (hw : WF A) {x y z : A} (hx : Edge x z) (hy : Edge y z) : x = y := by
  obtain ⟨hsorts, htyp, -, -, -, hinj, hexcl, -, -, -⟩ := hw
  have a1 := hinj x y z
  have a2 := hexcl x y z
  have a3 := hexcl y x z
  have a4 := htyp x z
  have a5 := htyp y z
  have a6 := hsorts z
  unfold Edge at hx hy
  rcases hx with h | h | h | h | h | h <;> rcases hy with h' | h' | h' | h' | h' | h' <;>
  first
    | exact a1.1 ⟨h, h'⟩
    | exact a1.2.1 ⟨h, h'⟩
    | exact a1.2.2.1 ⟨h, h'⟩
    | exact a1.2.2.2.1 ⟨h, h'⟩
    | exact a1.2.2.2.2.1 ⟨h, h'⟩
    | exact a1.2.2.2.2.2 ⟨h, h'⟩
    | exact (a2.1 ⟨h, h'⟩).elim
    | exact (a2.2.1 ⟨h, h'⟩).elim
    | exact (a2.2.2.1 ⟨h, h'⟩).elim
    | exact (a2.2.2.2.1 ⟨h, h'⟩).elim
    | exact (a2.2.2.2.2.1 ⟨h, h'⟩).elim
    | exact (a2.2.2.2.2.2.1 ⟨h, h'⟩).elim
    | exact (a2.2.2.2.2.2.2 ⟨h, h'⟩).elim
    | exact (a3.1 ⟨h', h⟩).elim
    | exact (a3.2.1 ⟨h', h⟩).elim
    | exact (a3.2.2.1 ⟨h', h⟩).elim
    | exact (a3.2.2.2.1 ⟨h', h⟩).elim
    | exact (a3.2.2.2.2.1 ⟨h', h⟩).elim
    | exact (a3.2.2.2.2.2.1 ⟨h', h⟩).elim
    | exact (a3.2.2.2.2.2.2 ⟨h', h⟩).elim
    | exact (a6.2.2.2 ⟨(a4.1 h).2, (a5.2.2.2.2.1 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.1 h').2, (a4.2.2.2.2.1 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.1 h).2, (a5.2.2.2.2.2 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.1 h').2, (a4.2.2.2.2.2 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.1 h).2, (a5.2.2.2.2.1 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.1 h').2, (a4.2.2.2.2.1 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.1 h).2, (a5.2.2.2.2.2 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.1 h').2, (a4.2.2.2.2.2 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.2.1 h).2, (a5.2.2.2.2.1 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.2.1 h').2, (a4.2.2.2.2.1 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.2.1 h).2, (a5.2.2.2.2.2 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.2.1 h').2, (a4.2.2.2.2.2 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.2.2.1 h).2, (a5.2.2.2.2.1 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.2.2.1 h').2, (a4.2.2.2.2.1 h).2⟩).elim
    | exact (a6.2.2.2 ⟨(a4.2.2.2.1 h).2, (a5.2.2.2.2.2 h').2⟩).elim
    | exact (a6.2.2.2 ⟨(a5.2.2.2.1 h').2, (a4.2.2.2.2.2 h).2⟩).elim

theorem edge_not_pair (hw : WF A) {x p : A} (hp : IsPair p) (h : Edge x p) : False := by
  obtain ⟨hsorts, htyp, -⟩ := hw
  have a1 := htyp x p
  have a2 := hsorts p
  unfold Edge at h
  rcases h with h | h | h | h | h | h
  · exact a2.2.1 ⟨hp, (a1.1 h).2⟩
  · exact a2.2.1 ⟨hp, (a1.2.1 h).2⟩
  · exact a2.2.1 ⟨hp, (a1.2.2.1 h).2⟩
  · exact a2.2.1 ⟨hp, (a1.2.2.2.1 h).2⟩
  · exact a2.2.2.1 ⟨hp, (a1.2.2.2.2.1 h).2⟩
  · exact a2.2.2.1 ⟨hp, (a1.2.2.2.2.2 h).2⟩

/-- `Reach p m x`: there is a path of `m` pointers from `p` to `x`. -/
inductive Reach (p : A) : ℕ → A → Prop
  | refl : Reach p 0 p
  | step {m : ℕ} {x y : A} : Reach p m x → Edge x y → Reach p (m + 1) y

theorem reach_dist_unique (hw : WF A) {p : A} (hp : IsPair p) {m m' : ℕ} {x : A}
    (h : Reach p m x) (h' : Reach p m' x) : m = m' := by
  induction h generalizing m' with
  | refl =>
    cases h' with
    | refl => rfl
    | step _ e => exact (edge_not_pair hw hp e).elim
  | step h1 e ih =>
    cases h' with
    | refl => exact (edge_not_pair hw hp e).elim
    | step h1' e' =>
      obtain rfl := edge_inj hw e e'
      rw [ih h1']

theorem reach_prefix {p : A} {m : ℕ} {x : A} (h : Reach p m x) :
    ∀ k ≤ m, ∃ y, Reach p k y := by
  induction h with
  | refl => intro k hk; exact ⟨p, by rw [Nat.le_zero.mp hk]; exact Reach.refl⟩
  | @step m x y h1 e ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih k (by omega)
    · exact ⟨y, by rw [show k = m + 1 by omega]; exact h1.step e⟩

theorem reach_lt_card [Fintype A] (hw : WF A) {p : A} (hp : IsPair p) {m : ℕ} {x : A}
    (h : Reach p m x) : m < Fintype.card A := by
  have hpre := reach_prefix h
  choose g hg using fun k : Fin (m + 1) => hpre k.1 (by omega)
  have hinj : Function.Injective g := by
    intro k l hkl
    have := reach_dist_unique hw hp (hg k) (hkl ▸ hg l)
    exact Fin.ext this
  have := Fintype.card_le_of_injective g hinj
  simp at this
  omega

/-- `SPath r w e`: the node `e` is reached from `r` by the pointers `firstChild` (`false`)
and `nextSibling` (`true`) listed in `w`. -/
inductive SPath (r : A) : List Bool → A → Prop
  | nil : SPath r [] r
  | fc {w : List Bool} {x y : A} : SPath r w x → FirstChild x y → SPath r (w ++ [false]) y
  | ns {w : List Bool} {x y : A} : SPath r w x → NextSibling x y → SPath r (w ++ [true]) y

theorem sPath_unique (hw : WF A) {p r : A} (hr : Src p r ∨ Tgt p r) {w w' : List Bool} {e : A}
    (h : SPath r w e) (h' : SPath r w' e) : w = w' := by
  obtain ⟨-, -, -, -, -, hinj, hexcl, -⟩ := hw
  have hfc : ∀ x, ¬ FirstChild x r := fun x hx => by
    rcases hr with hr | hr
    · exact (hexcl p x r).2.1 ⟨hr, hx⟩
    · exact (hexcl p x r).2.2.2.1 ⟨hr, hx⟩
  have hns : ∀ x, ¬ NextSibling x r := fun x hx => by
    rcases hr with hr | hr
    · exact (hexcl p x r).2.2.1 ⟨hr, hx⟩
    · exact (hexcl p x r).2.2.2.2.1 ⟨hr, hx⟩
  induction h generalizing w' with
  | nil =>
    cases h' with
    | nil => rfl
    | fc _ hxy => exact (hfc _ hxy).elim
    | ns _ hxy => exact (hns _ hxy).elim
  | fc h1 hxy ih =>
    cases h' with
    | nil => exact (hfc _ hxy).elim
    | fc h1' hxy' =>
      obtain rfl := (hinj _ _ _).2.2.1 ⟨hxy, hxy'⟩
      rw [ih h1']
    | ns h1' hxy' => exact ((hexcl _ _ _).2.2.2.2.2.1 ⟨hxy, hxy'⟩).elim
  | ns h1 hxy ih =>
    cases h' with
    | nil => exact (hns _ hxy).elim
    | fc h1' hxy' => exact ((hexcl _ _ _).2.2.2.2.2.1 ⟨hxy', hxy⟩).elim
    | ns h1' hxy' =>
      obtain rfl := (hinj _ _ _).2.2.2.1 ⟨hxy, hxy'⟩
      rw [ih h1']

mutual
/-- The positions of the nodes of a tree, as words of `firstChild` (`false`) and
`nextSibling` (`true`) pointers from its root. -/
def posT : PTree ℕ → Finset (List Bool)
  | .node _ cs => insert [] ((posL cs).image (List.cons false))
/-- The positions of the nodes of the trees of a sibling chain, from its first node. -/
def posL : List (PTree ℕ) → Finset (List Bool)
  | [] => ∅
  | t :: ts => posT t ∪ (posL ts).image (List.cons true)
end

theorem posT_head (t : PTree ℕ) (u : List Bool) (hu : u ∈ posT t) : u.head? ≠ some true := by
  obtain ⟨l, cs⟩ := t
  simp only [posT, Finset.mem_insert, Finset.mem_image] at hu
  rcases hu with rfl | ⟨v, -, rfl⟩ <;> simp

mutual
theorem costT_posT : ∀ t : PTree ℕ, costT t = 2 * (posT t).card
  | .node l cs => by
    have := costL_posL cs
    rw [costT, posT, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (List.cons_injective)]
    omega
theorem costL_posL : ∀ ts : List (PTree ℕ), costL ts = 2 * (posL ts).card + 1
  | [] => by simp [costL, posL]
  | t :: ts => by
    have h1 := costT_posT t
    have h2 := costL_posL ts
    rw [costL, posL, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ List.cons_injective]
    · omega
    · rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu'
      exact posT_head t _ hu rfl
end

mutual
theorem sPath_posT (r : A) : ∀ (t : PTree ℕ) (c : A) (w : List Bool), RepT t c → SPath r w c →
    ∀ u ∈ posT t, ∃ e, SPath r (w ++ u) e
  | .node l cs, c, w, h, hc, u, hu => by
    rw [RepT] at h
    simp only [posT, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · exact ⟨c, by simpa using hc⟩
    · obtain ⟨e, he⟩ := sPath_posL r cs (FirstChild c) (w ++ [false]) h.2
        (fun c' hc' => hc.fc hc') v hv
      exact ⟨e, by simpa using he⟩
theorem sPath_posL (r : A) : ∀ (ts : List (PTree ℕ)) (S : A → Prop) (w : List Bool),
    RepL ts S → (∀ c, S c → SPath r w c) → ∀ u ∈ posL ts, ∃ e, SPath r (w ++ u) e
  | [], _, _, _, _, u, hu => by simp [posL] at hu
  | t :: ts, S, w, h, hS, u, hu => by
    rw [RepL] at h
    obtain ⟨c, hc, -, ht, hts⟩ := h
    simp only [posL, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with hu | ⟨v, hv, rfl⟩
    · exact sPath_posT r t c w ht (hS c hc) u hu
    · obtain ⟨e, he⟩ := sPath_posL r ts (NextSibling c) (w ++ [true]) hts
        (fun c' hc' => (hS c hc).ns hc') v hv
      exact ⟨e, by simpa using he⟩
end

theorem costT_le_card [Fintype A] (hw : WF A) {p r : A} (hr : Src p r ∨ Tgt p r)
    {t : PTree ℕ} (ht : RepT t r) : costT t ≤ 2 * Fintype.card A := by
  classical
  have hex : ∀ u ∈ posT t, ∃ e, SPath r u e := fun u hu => by
    simpa using sPath_posT r t r [] ht SPath.nil u hu
  let f : List Bool → A := fun u => if h : ∃ e, SPath r u e then h.choose else r
  have hf : ∀ u ∈ posT t, SPath r u (f u) := fun u hu => by
    have : f u = (hex u hu).choose := by simp [f, hex u hu]
    rw [this]
    exact (hex u hu).choose_spec
  have hinj : Set.InjOn f (posT t : Set (List Bool)) := fun u hu u' hu' huu' =>
    sPath_unique hw hr (hf u hu) (huu' ▸ hf u' hu')
  have := Finset.card_le_card_of_injOn f (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [costT_posT]
  simp only [Finset.card_univ] at this
  omega

end Paths

/-! ### The decoder succeeds on well-formed structures -/

section Total

variable (S : FinPresentation L)

theorem next_some_of_fun {R : L.Relations 2} {x : Fin S.card}
    (hf : ∀ y z : Fin S.card, RelMap R ![x, y] ∧ RelMap R ![x, z] → y = z) :
    ∃ o, next S R x = some o :=
  Option.ne_none_iff_exists'.mp (next_ne_none S fun y z hy hz => hf y z ⟨hy, hz⟩)

variable {S} (hw : WF (Fin S.card)) {p : Fin S.card} (hp : IsPair p)
include hw hp

omit hw hp in
theorem decBits_some_ne_nil (f : ℕ) (b : Fin S.card) : decBits S f (some b) ≠ some [] := by
  cases f with
  | zero => simp [decBits]
  | succ f =>
    simp only [decBits, ne_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, not_exists,
      not_and]
    intro _ _ _ _ h
    cases h

theorem decBits_total : ∀ (f : ℕ) (o : Option (Fin S.card)) (m : ℕ),
    (∀ b, o = some b → Reach p m b ∧ IsBit b) → S.card ≤ f + m →
      ∃ bs, decBits S f o = some bs ∧ bs.getLast? ≠ some false
  | f, none, m, _, _ => ⟨[], by simp [decBits]⟩
  | 0, some b, m, hb, hf => by
    have := reach_lt_card hw hp (hb b rfl).1
    simp at this
    omega
  | f + 1, some b, m, hb, hf => by
    obtain ⟨hbr, hbb⟩ := hb b rfl
    obtain ⟨nb, hnb⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 b y z).2.2.2.2.2
    have hnb' : ∀ b', nb = some b' → Reach p (m + 1) b' ∧ IsBit b' := by
      intro b' hb'
      have he : NextBit b b' := (next_spec S hnb b').mpr hb'
      exact ⟨hbr.step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))),
        ((hw.2.1 b b').2.2.2.2.2 he).2⟩
    obtain ⟨bs, hbs, hl⟩ := decBits_total f nb (m + 1) hnb' (by omega)
    refine ⟨S.relBool lttOne ![b] :: bs, by simp [decBits, hnb, hbs], ?_⟩
    cases bs with
    | cons y bs' => simpa [List.getLast?_cons_cons] using hl
    | nil =>
      cases nb with
      | some b' => exact (decBits_some_ne_nil f b' hbs).elim
      | none =>
        have hnone : ¬ ∃ y, NextBit b y := fun ⟨y, hy⟩ => by
          have := (next_spec S hnb y).mp hy
          cases this
        have := hw.2.2.2.2.2.2.2.2.2 b ⟨hbb, hnone⟩
        change S.relBool lttOne ![b] = true at this
        simp [this]

theorem decNat_total (o : Option (Fin S.card)) (m : ℕ)
    (ho : ∀ b, o = some b → Reach p m b ∧ IsBit b) : ∃ n, decNat S o = some n := by
  obtain ⟨bs, hbs, hl⟩ := decBits_total hw hp S.card o m ho (by omega)
  refine ⟨bitsVal bs, ?_⟩
  unfold decNat
  rw [hbs]
  dsimp only
  split
  · next h => exact (hl h).elim
  · rfl

theorem rep_exists : ∀ f : ℕ,
    (∀ (v : Fin S.card) (m : ℕ), Reach p m v → 2 * S.card ≤ f + 2 * m → ∃ t, RepT t v) ∧
    (∀ (o : Option (Fin S.card)) (m : ℕ), (∀ c, o = some c → Reach p m c) →
      2 * S.card + 1 ≤ f + 2 * m → ∃ ts, RepL ts (fun y : Fin S.card => o = some y))
  | 0 => by
    refine ⟨fun v m hv hf => ?_, fun o m ho hf => ?_⟩
    · have := reach_lt_card hw hp hv
      simp at this
      omega
    · cases o with
      | none => exact ⟨[], by rw [RepL]; simp⟩
      | some c =>
        have := reach_lt_card hw hp (ho c rfl)
        simp at this
        omega
  | f + 1 => by
    obtain ⟨ihT, ihL⟩ := rep_exists f
    refine ⟨fun v m hv hf => ?_, fun o m ho hf => ?_⟩
    · obtain ⟨ob, hob⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 v y z).2.2.2.2.1
      obtain ⟨oc, hoc⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 v y z).2.2.1
      have hob' : ∀ b, ob = some b → Reach p (m + 1) b ∧ IsBit b := by
        intro b hb
        have he : FirstBit v b := (next_spec S hob b).mpr hb
        exact ⟨hv.step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
          ((hw.2.1 v b).2.2.2.2.1 he).2⟩
      have hoc' : ∀ c, oc = some c → Reach p (m + 1) c := by
        intro c hc
        have he : FirstChild v c := (next_spec S hoc c).mpr hc
        exact hv.step (Or.inr (Or.inr (Or.inl he)))
      obtain ⟨l, hl⟩ := decNat_total hw hp ob (m + 1) hob'
      obtain ⟨cs, hcs⟩ := ihL oc (m + 1) hoc' (by omega)
      refine ⟨.node l cs, ?_⟩
      rw [RepT, show (FirstBit v : Fin S.card → Prop) = _ from nextFun_eq S hob,
        show (FirstChild v : Fin S.card → Prop) = _ from nextFun_eq S hoc]
      exact ⟨decNat_sound S hl, hcs⟩
    · cases o with
      | none => exact ⟨[], by rw [RepL]; simp⟩
      | some c =>
        have hc := ho c rfl
        obtain ⟨on, hon⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 c y z).2.2.2.1
        have hon' : ∀ c', on = some c' → Reach p (m + 1) c' := by
          intro c' hc'
          have he : NextSibling c c' := (next_spec S hon c').mpr hc'
          exact hc.step (Or.inr (Or.inr (Or.inr (Or.inl he))))
        obtain ⟨t, ht⟩ := ihT c m hc (by omega)
        obtain ⟨ts, hts⟩ := ihL on (m + 1) hon' (by omega)
        refine ⟨t :: ts, ?_⟩
        rw [RepL]
        refine ⟨c, rfl, fun c' hc' => (Option.some.inj hc').symm, ht, ?_⟩
        rw [show (NextSibling c : Fin S.card → Prop) = _ from nextFun_eq S hon]
        exact hts

omit hw hp in
theorem costL_pos (ts : List (PTree ℕ)) : 0 < costL ts := by
  cases ts with
  | nil => simp [costL]
  | cons t ts =>
    obtain ⟨l, cs⟩ := t
    simp only [costL, costT]
    omega

theorem chainStep_total : ∀ (d : ℕ) (o : Option (Fin S.card)) (b : ℕ) (ts : List (PTree ℕ))
    (m : ℕ), RepL ts (fun y : Fin S.card => o = some y) → (∀ c, o = some c → Reach p m c) →
    costL ts ≤ d → costL ts ≤ b →
      (Coding.Budget.fixAux (chainStep S) d o).raw b = some (ts, b - costL ts)
  | 0, o, b, ts, m, _, _, hd, _ => by have := costL_pos ts; omega
  | d + 1, o, 0, ts, m, _, _, _, hb => by have := costL_pos ts; omega
  | d + 1, none, b + 1, ts, m, hts, _, _, _ => by
    cases ts with
    | nil => simp [chainStep, costL]
    | cons t ts =>
      rw [RepL] at hts
      obtain ⟨c, hc, -⟩ := hts
      cases hc
  | d + 1, some c, b + 1, ts, m, hts, ho, hd, hb => by
    cases ts with
    | nil =>
      rw [RepL] at hts
      exact (hts c rfl).elim
    | cons t ts =>
      obtain ⟨l, cs⟩ := t
      rw [RepL] at hts
      obtain ⟨c', hc', -, ht, hts⟩ := hts
      cases hc'
      rw [RepT] at ht
      obtain ⟨hl, hcs⟩ := ht
      have hc := ho c rfl
      simp only [costL, costT] at hd hb
      obtain ⟨ob, hob⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 c y z).2.2.2.2.1
      obtain ⟨oc, hoc⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 c y z).2.2.1
      obtain ⟨on, hon⟩ := next_some_of_fun S fun y z => (hw.2.2.2.2.1 c y z).2.2.2.1
      have hob' : ∀ b, ob = some b → Reach p (m + 1) b ∧ IsBit b := by
        intro b hb
        have he : FirstBit c b := (next_spec S hob b).mpr hb
        exact ⟨hc.step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
          ((hw.2.1 c b).2.2.2.2.1 he).2⟩
      have hoc' : ∀ c', oc = some c' → Reach p (m + 1) c' := by
        intro c' hc'
        have he : FirstChild c c' := (next_spec S hoc c').mpr hc'
        exact hc.step (Or.inr (Or.inr (Or.inl he)))
      have hon' : ∀ c', on = some c' → Reach p (m + 1) c' := by
        intro c' hc'
        have he : NextSibling c c' := (next_spec S hon c').mpr hc'
        exact hc.step (Or.inr (Or.inr (Or.inr (Or.inl he))))
      obtain ⟨l', hl'⟩ := decNat_total hw hp ob (m + 1) hob'
      have hl2 : RepNat l (fun y : Fin S.card => ob = some y) :=
        (show (FirstBit c : Fin S.card → Prop) = _ from nextFun_eq S hob) ▸ hl
      have hll : l' = l := repNat_unique l' l _ (decNat_sound S hl') hl2
      subst hll
      have hcs' : RepL cs (fun y : Fin S.card => oc = some y) :=
        (show (FirstChild c : Fin S.card → Prop) = _ from nextFun_eq S hoc) ▸ hcs
      have hts' : RepL ts (fun y : Fin S.card => on = some y) :=
        (show (NextSibling c : Fin S.card → Prop) = _ from nextFun_eq S hon) ▸ hts
      have e1 := chainStep_total d oc b cs (m + 1) hcs' hoc' (by omega) (by omega)
      have e2 := chainStep_total d on (b - costL cs) ts (m + 1) hts' hon' (by omega) (by omega)
      rw [Coding.Budget.raw_fixAux_succ]
      simp only [chainStep, raw_ofOption_bind, raw_fixAux_bind, hob, hl', hoc, hon, e1, e2,
        Option.bind_some, Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and,
        costL, costT]
      omega

theorem decRoot_total (R : L.Relations 2)
    (hR : ∀ y z : Fin S.card, RelMap R ![p, y] ∧ RelMap R ![p, z] → y = z)
    (hex : ∃ y, RelMap R ![p, y]) (hroot : ∀ y, RelMap R ![p, y] → Src p y ∨ Tgt p y) :
    (decRoot S R p).isSome := by
  obtain ⟨o, ho⟩ := next_some_of_fun S hR
  obtain ⟨y, hy⟩ := hex
  have hoy : o = some y := (next_spec S ho y).mp hy
  subst hoy
  have hry := hroot y hy
  have hr : Reach p 1 y :=
    Reach.refl.step (hry.elim Or.inl fun h => Or.inr (Or.inl h))
  obtain ⟨t, ht⟩ := (rep_exists hw hp (2 * S.card)).1 y 1 hr (by omega)
  have hcost := costT_le_card hw hry ht
  simp only [Fintype.card_fin] at hcost
  have hL : RepL [t] (fun z : Fin S.card => some y = some z) := by
    rw [RepL]
    refine ⟨y, rfl, fun c h => (Option.some.inj h).symm, ht, ?_⟩
    rw [RepL]
    intro c hc
    rcases hry with h | h
    · exact (hw.2.2.2.2.2.2.2.2.1 p y c).1 h hc
    · exact (hw.2.2.2.2.2.2.2.2.1 p y c).2 h hc
  have hrun := chainStep_total hw hp (2 * S.card + 1) (some y) (2 * S.card + 1) [t] 1 hL
    (fun c hc => by cases hc; exact hr) (by simp only [costL]; omega)
    (by simp only [costL]; omega)
  simp only [decRoot, ho, Coding.Budget.run, decChain_eq, Coding.Budget.raw_fix, hrun,
    Option.map_some]
  rfl

theorem decPair_total : (decPair S p).isSome := by
  obtain ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ := hw.2.2.2.1 p hp
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (decRoot_total hw hp lttSrc (fun y z => (hw.2.2.2.2.1 p y z).1) ⟨y1, hy1⟩
      fun y h => Or.inl h)
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp
    (decRoot_total hw hp lttTgt (fun y z => (hw.2.2.2.2.1 p y z).2.1) ⟨y2, hy2⟩
      fun y h => Or.inr h)
  simp [decPair, ht, ht']

end Total

theorem decPairs_total {S : FinPresentation L} (hw : WF (Fin S.card)) :
    ∀ ps : List (Fin S.card), (∀ p ∈ ps, IsPair p) → (decPairs S ps).isSome
  | [], _ => rfl
  | p :: ps, h => by
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp
      (decPair_total hw (h p List.mem_cons_self))
    obtain ⟨prs, hprs⟩ := Option.isSome_iff_exists.mp
      (decPairs_total hw ps fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [decPairs, hpr, hprs]

theorem decode_total (S : FinPresentation L) (_ : 0 < S.card)
    (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hw : WF (Fin S.card) := (realize_wf _).mp hW
  obtain ⟨prs, hprs⟩ := Option.isSome_iff_exists.mp
    (decPairs_total hw ((List.finRange S.card).filter fun p => S.relBool lttPair ![p])
      fun p hp => by simpa [IsPair] using (List.mem_filter.mp hp).2)
  simp [decode, hprs]

/-- The decoding of well-formed structures: the pairs of trees read off the pair elements,
in the order of the universe. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total


/-! ### A worked example -/

/-- A presented structure: one pair (element `0`) whose input tree is a single node (`1`)
labelled `1` (one bit, element `2`, set) and whose output tree is a single node (`3`)
labelled `0` (no bits). -/
def examplePres : FinPresentation L where
  card := 4
  relBool := fun {n} R x =>
    match n, R with
    | _, .pair => x 0 == 0
    | _, .node => x 0 == 1 || x 0 == 3
    | _, .bit => x 0 == 2
    | _, .src => x 0 == 0 && x 1 == 1
    | _, .tgt => x 0 == 0 && x 1 == 3
    | _, .firstBit => x 0 == 1 && x 1 == 2
    | _, .one => x 0 == 2
    | _, _ => false

/-- The instance with the single pair `(1, 0)` of one-node trees labelled `1` and `0`. -/
def exampleInstance : Instance := ⟨[(.node 1 [], .node 0 [])]⟩

/-- A presented structure with nested trees: one pair (element `0`); its input tree has the
root `1` labelled `2` (bits `2`, `3`, the second set), whose children are `4` (labelled `0`)
and `5` (labelled `1`, bit `6`, set); its output tree is the single node `7` labelled `0`. -/
def nestedPres : FinPresentation L where
  card := 8
  relBool := fun {n} R x =>
    match n, R with
    | _, .pair => x 0 == 0
    | _, .node => x 0 == 1 || x 0 == 4 || x 0 == 5 || x 0 == 7
    | _, .bit => x 0 == 2 || x 0 == 3 || x 0 == 6
    | _, .src => x 0 == 0 && x 1 == 1
    | _, .tgt => x 0 == 0 && x 1 == 7
    | _, .firstChild => x 0 == 1 && x 1 == 4
    | _, .nextSibling => x 0 == 4 && x 1 == 5
    | _, .firstBit => (x 0 == 1 && x 1 == 2) || (x 0 == 5 && x 1 == 6)
    | _, .nextBit => x 0 == 2 && x 1 == 3
    | _, .one => x 0 == 3 || x 0 == 6

/-- An instance with nested trees: the pairs `(2(0, 1(3)), 5)` and `(0, 4(6(7, 0)))`. -/
def nestedInstance : Instance :=
  ⟨[(.node 2 [.node 0 [], .node 1 [.node 3 [] ] ], .node 5 []),
    (.node 0 [], .node 4 [.node 6 [.node 7 [], .node 0 [] ] ])]⟩

section
set_option linter.hashCommand false

#guard ((decode examplePres).map fun i => i.pairs.map fun pr => (pr.1.label, pr.2.label)) =
  some [(1, 0)]
#guard encoding.relBool exampleInstance lttOne
  (fun _ => (⟨.bit 0 false [] 0, rfl⟩ : U exampleInstance))
#guard !encoding.relBool exampleInstance lttTgt
  ![(⟨.pair 0, rfl⟩ : U exampleInstance), ⟨.node 0 false [], rfl⟩]
#guard Fintype.card (U exampleInstance) = 4
#guard ((decode nestedPres).map fun i => i.pairs.map fun pr =>
  ([ [], [0], [1], [2] ].map fun q => (pr.1.subtree? q).map PTree.label, pr.2.label)) =
  some [([some 2, some 0, some 1, none], 0)]
#guard (enumElems nestedInstance).length = Problem.size nestedInstance
#guard enumElems nestedInstance = allElems nestedInstance

end

end Spec

/-- Theorem 4.2 of the paper for `s = 3` and `r = 2`: `LearningTreeTransformations`
(decision version) is NP-complete, on well-formed encodings of its instances. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
