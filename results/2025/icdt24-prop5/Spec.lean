import Problem
import Coding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# LearningTreeTransformations (`s = 1`, binary trees, binary alphabet) on finite structures

An instance (`Problem.Instance`) is a list of example pairs `(tᵢ, tᵢ⋆)` of ordered trees
labelled by `Bool`, and a bound `r`. It is represented by a finite structure over the
vocabulary `Language.ltt`:

* every node of every tree of every example pair is an element of the universe; its label
  is `true` exactly when `ltLab` holds of it;
* the ordered tree structure is given in *first-child / next-sibling* form: `ltFc x y` says
  that `y` is the first child of `x`, `ltNs x y` that `y` is the sibling immediately to the
  right of `x`;
* `ltPair x y` says that `x` is the root of the source tree and `y` the root of the target
  tree of one example pair;
* the bound `r` is written in unary, as the number of elements marked by `ltBud` (budget
  elements, which carry no other relation). The encoder writes `min r (size I)`; this cap does
  not change the answer, since the example pairs can always be explained with one
  transformation per pair and there are at most `size I` pairs.

The well-formedness sentence `wfSentence` states all first-order conditions on the shape of
such a structure. Acyclicity of the first-child / next-sibling relations is not first-order;
the problem `problem` requires, instead, that the trees can be read off the structure
(`Consistent`), which fails on cyclic structures.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of instances of LearningTreeTransformations with binary
labels: the nodes of all trees, their labels, the first-child / next-sibling encoding of the
ordered trees, the example pairs, and a marked set whose size is the bound `r`. -/
fo_language ltt with lt where
  /-- `lab x`: the node `x` has label `true` (otherwise its label is `false`). -/
  lab : 1
  /-- `bud x`: `x` is a budget element; their number is the bound on the number of
  transformations. -/
  bud : 1
  /-- `fc x y`: `y` is the first (leftmost) child of `x`. -/
  fc : 2
  /-- `ns x y`: `y` is the next sibling of `x` (immediately to the right of `x`). -/
  ns : 2
  /-- `pair x y`: `x` is the root of the source tree and `y` the root of the target tree of
  one example pair. -/
  pair : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem OTree

/-- The vocabulary. -/
abbrev L : FirstOrder.Language.{0, 0} := Language.ltt

/-! ## Decidable equality of trees -/

mutual
/-- Decidable equality of ordered trees. -/
def otreeDecEq {α : Type} [DecidableEq α] : (t u : OTree α) → Decidable (t = u)
  | .node a cs, .node b ds =>
    if hab : a = b then
      match otreeListDecEq cs ds with
      | isTrue h => isTrue (by rw [hab, h])
      | isFalse h => isFalse (by intro e; injection e with _ e2; exact h e2)
    else isFalse (by intro e; injection e with e1 _; exact hab e1)

/-- Decidable equality of lists of ordered trees. -/
def otreeListDecEq {α : Type} [DecidableEq α] : (cs ds : List (OTree α)) → Decidable (cs = ds)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | c :: cs, d :: ds =>
    match otreeDecEq c d with
    | isTrue h =>
      match otreeListDecEq cs ds with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (by intro e; injection e with _ e2; exact h' e2)
    | isFalse h => isFalse (by intro e; injection e with e1 _; exact h e1)
end

instance {α : Type} [DecidableEq α] : DecidableEq (OTree α) := otreeDecEq

/-! ## Positions in a tree -/

/-- `subR t rp`: the subtree of `t` at the position whose path from the root, read from the
node up to the root, is `rp` (so `j :: rp` is the `j`-th child, counted from `0`, of the
node at `rp`); `none` if there is no such node. -/
def subR : STree → List ℕ → Option STree
  | t, [] => some t
  | t, j :: rp => (subR t rp).bind fun u => u.children[j]?

mutual
/-- `pathsT t rp`: the reversed paths `p ++ rp` of all nodes `p` of `t`, in preorder. -/
def pathsT : STree → List ℕ → List (List ℕ)
  | .node _ cs, rp => rp :: pathsL cs rp 0

/-- `pathsL cs rp j`: the reversed paths of all nodes of the trees of `cs`, the trees being
the children number `j, j + 1, …` of the node at `rp`. -/
def pathsL : List STree → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | c :: cs, rp, j => pathsT c (j :: rp) ++ pathsL cs rp (j + 1)
end

theorem subR_append (t : STree) (p : List ℕ) (k : ℕ) :
    subR t (p ++ [k]) = (t.children[k]?).bind fun u => subR u p := by
  induction p with
  | nil => simp [subR]
  | cons j p ih => simp [subR, ih, Option.bind_assoc]

mutual
theorem mem_pathsT : ∀ (t : STree) (rp x : List ℕ),
    x ∈ pathsT t rp ↔ ∃ p, x = p ++ rp ∧ (subR t p).isSome
  | .node a cs, rp, x => by
    rw [pathsT, List.mem_cons, mem_pathsL cs rp 0 x]
    constructor
    · rintro (rfl | ⟨p, k, u, hk, rfl, hu⟩)
      · exact ⟨[], by simp, by simp [subR]⟩
      · refine ⟨p ++ [k], by simp, ?_⟩
        rw [subR_append]
        simp [OTree.children, hk, hu]
    · rintro ⟨p, rfl, hp⟩
      rcases List.eq_nil_or_concat p with rfl | ⟨p', k, rfl⟩
      · left; simp
      · right
        rw [List.concat_eq_append, subR_append] at hp
        obtain ⟨u, hk, hu⟩ : ∃ u, cs[k]? = some u ∧ (subR u p').isSome := by
          cases h : cs[k]? <;> simp_all [OTree.children]
        exact ⟨p', k, u, hk, by simp, hu⟩

theorem mem_pathsL : ∀ (cs : List STree) (rp : List ℕ) (j : ℕ) (x : List ℕ),
    x ∈ pathsL cs rp j ↔ ∃ p k u, cs[k]? = some u ∧ x = p ++ (j + k) :: rp ∧ (subR u p).isSome
  | [], rp, j, x => by simp [pathsL]
  | c :: cs, rp, j, x => by
    rw [pathsL, List.mem_append, mem_pathsT c (j :: rp) x, mem_pathsL cs rp (j + 1) x]
    constructor
    · rintro (⟨p, rfl, hp⟩ | ⟨p, k, u, hk, rfl, hu⟩)
      · exact ⟨p, 0, c, rfl, by simp, hp⟩
      · exact ⟨p, k + 1, u, by simpa using hk, by simp [Nat.add_assoc, Nat.add_comm 1 k], hu⟩
    · rintro ⟨p, k, u, hk, rfl, hu⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact Or.inl ⟨p, by simp, hu⟩
      | succ k =>
        exact Or.inr ⟨p, k, u, by simpa using hk, by simp [Nat.add_assoc, Nat.add_comm 1 k], hu⟩
end

mutual
theorem length_pathsT : ∀ (t : STree) (rp : List ℕ), (pathsT t rp).length = numNodes t
  | .node a cs, rp => by
    rw [pathsT, List.length_cons, length_pathsL cs rp 0, numNodes]
    omega

theorem length_pathsL : ∀ (cs : List STree) (rp : List ℕ) (j : ℕ),
    (pathsL cs rp j).length = numNodesList cs
  | [], rp, j => by simp [pathsL, numNodesList]
  | c :: cs, rp, j => by
    rw [pathsL, List.length_append, length_pathsT c (j :: rp), length_pathsL cs rp (j + 1),
      numNodesList]
end

mutual
theorem nodup_pathsT : ∀ (t : STree) (rp : List ℕ), (pathsT t rp).Nodup
  | .node a cs, rp => by
    rw [pathsT, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_pathsL cs rp 0⟩
    obtain ⟨p, k, u, -, he, -⟩ := (mem_pathsL cs rp 0 rp).mp h
    have := congrArg List.length he
    simp at this
    omega

theorem nodup_pathsL : ∀ (cs : List STree) (rp : List ℕ) (j : ℕ), (pathsL cs rp j).Nodup
  | [], rp, j => by simp [pathsL]
  | c :: cs, rp, j => by
    rw [pathsL, List.nodup_append]
    refine ⟨nodup_pathsT c (j :: rp), nodup_pathsL cs rp (j + 1), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨p, rfl, -⟩ := (mem_pathsT c (j :: rp) x).mp hx
    obtain ⟨p', k, u, -, he, -⟩ := (mem_pathsL cs rp (j + 1) _).mp hy
    have hl : p.length = p'.length := by
      have := congrArg List.length he
      simp at this
      omega
    have := (List.append_inj he hl).2
    simp at this
    omega
end

theorem mem_pathsT_nil (t : STree) (x : List ℕ) : x ∈ pathsT t [] ↔ (subR t x).isSome := by
  rw [mem_pathsT]
  constructor
  · rintro ⟨p, rfl, hp⟩
    simpa using hp
  · intro h
    exact ⟨x, by simp, h⟩

/-! ## Addresses of the nodes of an instance -/

/-- The tree on side `b` of an example pair: the source tree for `false`, the target tree for
`true`. -/
def side (b : Bool) (p : STree × STree) : STree := if b then p.2 else p.1

/-- An address `(q, b, rp)`: the node at reversed path `rp` of the tree on side `b` of the
`q`-th example pair (counted from `0`). -/
abbrev Addr : Type := ℕ × Bool × List ℕ

/-- The subtree rooted at an address of an instance, if the address is that of a node. -/
def subAddr (I : Instance) (a : Addr) : Option STree :=
  (I.pairs[a.1]?).bind fun p => subR (side a.2.1 p) a.2.2

/-- The addresses of all nodes of the example pairs `ps`, the first one being numbered `q`. -/
def addrsFrom : List (STree × STree) → ℕ → List Addr
  | [], _ => []
  | p :: ps, q =>
    ((pathsT p.1 []).map fun rp => (q, false, rp)) ++
      ((pathsT p.2 []).map fun rp => (q, true, rp)) ++ addrsFrom ps (q + 1)

/-- The addresses of all nodes of an instance. -/
def addrList (I : Instance) : List Addr := addrsFrom I.pairs 0

theorem mem_addrsFrom : ∀ (ps : List (STree × STree)) (q : ℕ) (a : Addr),
    a ∈ addrsFrom ps q ↔
      q ≤ a.1 ∧ ((ps[a.1 - q]?).bind fun p => subR (side a.2.1 p) a.2.2).isSome
  | [], q, a => by simp [addrsFrom]
  | p :: ps, q, ⟨q', b, rp⟩ => by
    rw [addrsFrom, List.mem_append, List.mem_append, mem_addrsFrom ps (q + 1)]
    simp only [List.mem_map, Prod.mk.injEq, mem_pathsT_nil]
    rcases Nat.lt_or_ge q' q with h | h
    · constructor
      · rintro ((⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩) | ⟨h1, _⟩) <;> omega
      · rintro ⟨h1, _⟩; omega
    · rcases Nat.eq_or_lt_of_le h with rfl | h
      · cases b <;> simp [side]
      · have hq : q' - q = (q' - (q + 1)) + 1 := by omega
        rw [hq]
        constructor
        · rintro ((⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩) | ⟨_, h2⟩)
          · omega
          · omega
          · exact ⟨by omega, by simpa using h2⟩
        · rintro ⟨_, h2⟩
          exact Or.inr ⟨by omega, by simpa using h2⟩

theorem mem_addrList (I : Instance) (a : Addr) : a ∈ addrList I ↔ (subAddr I a).isSome := by
  simp [addrList, mem_addrsFrom, subAddr]

theorem nodup_addrsFrom : ∀ (ps : List (STree × STree)) (q : ℕ), (addrsFrom ps q).Nodup
  | [], q => by simp [addrsFrom]
  | p :: ps, q => by
    rw [addrsFrom, List.nodup_append, List.nodup_append]
    refine ⟨⟨(nodup_pathsT _ _).map (fun x y h => by simpa using h),
      (nodup_pathsT _ _).map (fun x y h => by simpa using h), ?_⟩,
      nodup_addrsFrom ps (q + 1), ?_⟩
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      simp at hxy
    · intro x hx y hy hxy
      subst hxy
      have := ((mem_addrsFrom ps (q + 1) x).mp hy).1
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at this

theorem length_addrsFrom : ∀ (ps : List (STree × STree)) (q : ℕ),
    (addrsFrom ps q).length = (ps.map fun p => numNodes p.1 + numNodes p.2).sum
  | [], q => by simp [addrsFrom]
  | p :: ps, q => by
    simp [addrsFrom, length_pathsT, length_addrsFrom ps (q + 1)]
    omega

/-- The total number of nodes of the trees of an instance. -/
def numNodesI (I : Instance) : ℕ := (I.pairs.map fun p => numNodes p.1 + numNodes p.2).sum

theorem size_eq (I : Instance) : Problem.size I = numNodesI I + Nat.size I.r := rfl

theorem numNodes_pos (t : STree) : 1 ≤ numNodes t := by
  cases t
  simp [numNodes]

theorem length_le_numNodesI (I : Instance) : I.pairs.length ≤ numNodesI I := by
  unfold numNodesI
  induction I.pairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := numNodes_pos p.1
    omega

theorem length_le_size (I : Instance) : I.pairs.length ≤ Problem.size I := by
  rw [size_eq]
  have := length_le_numNodesI I
  omega

/-! ## The encoding -/

/-- The number of budget elements of the encoding of an instance: the bound `r`, capped at the
size of the instance. -/
def budget (I : Instance) : ℕ := min I.r (Problem.size I)

/-- The set of the addresses of the nodes of an instance. -/
def addrFinset (I : Instance) : Finset Addr := (addrList I).toFinset

/-- The universe of the encoding of an instance: the nodes of all trees, identified by their
addresses, and `budget I` budget elements. -/
abbrev Univ (I : Instance) : Type := {a // a ∈ addrFinset I} ⊕ Fin (budget I)

/-- The label of the node at an address (`false` if there is no node there). -/
def labA (I : Instance) (a : Addr) : Bool :=
  match subAddr I a with
  | some u => u.label
  | none => false

/-- `b` is the first child of `a`. -/
def fcA (a b : Addr) : Bool := decide (b = (a.1, a.2.1, 0 :: a.2.2))

/-- `b` is the next sibling of `a`. -/
def nsA (a b : Addr) : Bool :=
  match a.2.2 with
  | [] => false
  | j :: rp => decide (b = (a.1, a.2.1, (j + 1) :: rp))

/-- `a` and `b` are the roots of the source and the target tree of one example pair. -/
def pairA (a b : Addr) : Bool := decide (a.2 = (false, []) ∧ b = (a.1, true, []))

/-- The encoder: the relations of the structure encoding an instance. -/
def encRel (I : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Univ I) → Bool
  | _, .lab => fun x =>
    match x 0 with
    | .inl a => labA I a.1
    | .inr _ => false
  | _, .bud => fun x =>
    match x 0 with
    | .inl _ => false
    | .inr _ => true
  | _, .fc => fun x =>
    match x 0, x 1 with
    | .inl a, .inl b => fcA a.1 b.1
    | _, _ => false
  | _, .ns => fun x =>
    match x 0, x 1 with
    | .inl a, .inl b => nsA a.1 b.1
    | _, _ => false
  | _, .pair => fun x =>
    match x 0, x 1 with
    | .inl a, .inl b => pairA a.1 b.1
    | _, _ => false

theorem card_univ (I : Instance) : Nat.card (Univ I) = numNodesI I + budget I := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
    addrFinset, addrList, List.toFinset_card_of_nodup (nodup_addrsFrom _ _), length_addrsFrom]
  rfl

theorem size_r_le (r : ℕ) : Nat.size r ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The encoding of instances by finite `L`-structures. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    rw [card_univ, size_eq, budget, size_eq]
    have := Nat.min_le_right I.r (numNodesI I + Nat.size I.r)
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ, size_eq, budget, size_eq]
    have := size_r_le I.r
    rcases Nat.le_total I.r (numNodesI I + Nat.size I.r) with h | h
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right h]; omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure encoding an instance. -/
instance (I : Instance) : L.Structure (Univ I) := encoding.str I

/-! ## The problem on finite structures -/

section Predicates

variable {A : Type} [L.Structure A]

/-- The node `x` has label `true`. -/
def Lab (x : A) : Prop := RelMap ltLab ![x]

/-- `x` is a budget element. -/
def Bud (x : A) : Prop := RelMap ltBud ![x]

/-- `y` is the first child of `x`. -/
def FC (x y : A) : Prop := RelMap ltFc ![x, y]

/-- `y` is the next sibling of `x`. -/
def NS (x y : A) : Prop := RelMap ltNs ![x, y]

/-- `x` and `y` are the roots of the source and target trees of an example pair. -/
def Pair (x y : A) : Prop := RelMap ltPair ![x, y]

/-- `τ` reads a tree off every element and `σ` a list of trees: `τ x` is the tree rooted at
`x`, and `σ x` is the list of the trees rooted at `x` and at its right siblings, in order.
The label of `τ x` is given by `Lab`, the children of `τ x` are the trees `σ c` of its first
child `c` (none if `x` has no first child), and `σ x` is `τ x` followed by `σ y` for the next
sibling `y` of `x` (just `τ x` if there is none). -/
structure Consistent (τ : A → STree) (σ : A → List STree) : Prop where
  label : ∀ x, (τ x).label = true ↔ Lab x
  fc : ∀ x c, FC x c → (τ x).children = σ c
  leaf : ∀ x, (∀ c, ¬ FC x c) → (τ x).children = []
  ns : ∀ x y, NS x y → σ x = τ x :: σ y
  last : ∀ x, (∀ y, ¬ NS x y) → σ x = [τ x]

variable (A) in
/-- The yes-instances on finite structures: the structure is finite, trees `τ` can be read off
it (`Consistent`), all trees at the endpoints of `Pair` are binary, and there is a set `Γ` of
valid transformations, of at most as many elements as there are budget elements, such that
for every pair `Pair x y`, `τ x ⇝^1_Γ τ y`. -/
def Solvable : Prop :=
  Finite A ∧ ∃ (τ : A → STree) (σ : A → List STree), Consistent τ σ ∧
    (∀ x y, Pair x y → IsBinary (τ x) ∧ IsBinary (τ y)) ∧
    ∃ Γ : Set Transformation, (∀ ρ ∈ Γ, ρ.Valid) ∧
      Γ.encard ≤ (Nat.card {x : A // Bud x} : ℕ∞) ∧
      ∀ x y, Pair x y → ExplainsIn Γ Problem.s (τ x) (τ y)

end Predicates

theorem eta (t : STree) : t = .node t.label t.children := by
  cases t
  rfl

theorem solvable_of_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Solvable A → Solvable B := by
  rintro ⟨hfin, τ, σ, hc, hbin, Γ, hv, hcard, hex⟩
  have hLab : ∀ x, Lab x ↔ Lab (e x) := fun x => relMap_equiv₁ e ltLab x
  have hBud : ∀ x, Bud x ↔ Bud (e x) := fun x => relMap_equiv₁ e ltBud x
  have hFC : ∀ x y, FC x y ↔ FC (e x) (e y) := fun x y => relMap_equiv₂ e ltFc x y
  have hNS : ∀ x y, NS x y ↔ NS (e x) (e y) := fun x y => relMap_equiv₂ e ltNs x y
  have hPair : ∀ x y, Pair x y ↔ Pair (e x) (e y) := fun x y => relMap_equiv₂ e ltPair x y
  have hs : ∀ y, e (e.symm y) = y := e.apply_symm_apply
  refine ⟨e.toEquiv.finite_iff.mp hfin, τ ∘ e.symm, σ ∘ e.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    Γ, hv, ?_, ?_⟩
  · intro y
    simpa [hs] using (hc.label (e.symm y)).trans (hLab _)
  · intro y c h
    exact hc.fc _ _ ((hFC _ _).mpr (by simpa [hs] using h))
  · intro y h
    exact hc.leaf _ fun c hc' => h (e c) (by simpa [hs] using (hFC _ _).mp hc')
  · intro y z h
    exact hc.ns _ _ ((hNS _ _).mpr (by simpa [hs] using h))
  · intro y h
    exact hc.last _ fun z hz => h (e z) (by simpa [hs] using (hNS _ _).mp hz)
  · intro y z h
    exact hbin _ _ ((hPair _ _).mpr (by simpa [hs] using h))
  · rw [← Nat.card_congr (e.toEquiv.subtypeEquiv fun a => hBud a)]
    exact hcard
  · intro y z h
    exact hex _ _ ((hPair _ _).mpr (by simpa [hs] using h))

/-- LearningTreeTransformations (`s = 1`, binary trees, binary alphabet), as a problem on
finite `L`-structures. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Solvable A
  iso_invariant := fun e => ⟨solvable_of_equiv e, solvable_of_equiv e.symm⟩

/-- Two ways of reading trees off a structure agree. -/
theorem consistent_unique {A : Type} [L.Structure A] {τ₁ τ₂ : A → STree}
    {σ₁ σ₂ : A → List STree} (h₁ : Consistent τ₁ σ₁) (h₂ : Consistent τ₂ σ₂) (x : A) :
    τ₁ x = τ₂ x ∧ σ₁ x = σ₂ x := by
  suffices H : ∀ n, ∀ x, (numNodes (τ₁ x) ≤ n → τ₁ x = τ₂ x) ∧
      (numNodesList (σ₁ x) ≤ n → σ₁ x = σ₂ x) from
    ⟨(H _ x).1 le_rfl, (H _ x).2 le_rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x
  have hτ : numNodes (τ₁ x) ≤ n → τ₁ x = τ₂ x := by
    intro hn
    have hl : (τ₁ x).label = (τ₂ x).label := by
      have h1 := h₁.label x
      have h2 := h₂.label x
      cases h : (τ₁ x).label <;> cases h' : (τ₂ x).label <;> simp_all
    have hch : (τ₁ x).children = (τ₂ x).children := by
      by_cases hc : ∃ c, FC x c
      · obtain ⟨c, hc⟩ := hc
        rw [h₁.fc x c hc, h₂.fc x c hc]
        have : numNodes (τ₁ x) = 1 + numNodesList (σ₁ c) := by
          rw [← h₁.fc x c hc, eta (τ₁ x), numNodes]
          rfl
        exact (ih (numNodesList (σ₁ c)) (by omega) c).2 le_rfl
      · push Not at hc
        rw [h₁.leaf x hc, h₂.leaf x hc]
    rw [eta (τ₁ x), eta (τ₂ x), hl, hch]
  refine ⟨hτ, fun hn => ?_⟩
  by_cases hy : ∃ y, NS x y
  · obtain ⟨y, hy⟩ := hy
    rw [h₁.ns x y hy, h₂.ns x y hy]
    rw [h₁.ns x y hy, numNodesList] at hn
    have := numNodes_pos (τ₁ x)
    rw [hτ (by omega), (ih (numNodesList (σ₁ y)) (by omega) y).2 le_rfl]
  · push Not at hy
    rw [h₁.last x hy, h₂.last x hy]
    rw [h₁.last x hy, numNodesList, numNodesList] at hn
    rw [hτ (by omega)]

/-! ## The encoded structures -/

section Encoded

variable (I : Instance)

theorem mem_addrFinset (a : Addr) : a ∈ addrFinset I ↔ (subAddr I a).isSome := by
  simp [addrFinset, mem_addrList]

theorem subAddr_cons (q : ℕ) (b : Bool) (j : ℕ) (rp : List ℕ) :
    subAddr I (q, b, j :: rp) = (subAddr I (q, b, rp)).bind fun u => u.children[j]? := by
  simp [subAddr, subR, Option.bind_assoc]

theorem subAddr_nil (q : ℕ) (b : Bool) :
    subAddr I (q, b, []) = (I.pairs[q]?).map (side b) := by
  simp [subAddr, subR]
  cases I.pairs[q]? <;> rfl

theorem exists_of_mem (a : {a // a ∈ addrFinset I}) : ∃ u, subAddr I a.1 = some u :=
  Option.isSome_iff_exists.mp ((mem_addrFinset I a.1).mp a.2)

variable {I}

@[simp] theorem lab_inl (a : {a // a ∈ addrFinset I}) :
    Lab (Sum.inl a : Univ I) ↔ labA I a.1 = true := Iff.rfl

@[simp] theorem lab_inr (k : Fin (budget I)) : ¬ Lab (Sum.inr k : Univ I) :=
  Bool.false_ne_true

@[simp] theorem bud_inl (a : {a // a ∈ addrFinset I}) : ¬ Bud (Sum.inl a : Univ I) :=
  Bool.false_ne_true

@[simp] theorem bud_inr (k : Fin (budget I)) : Bud (Sum.inr k : Univ I) := rfl

@[simp] theorem fc_inl (a b : {a // a ∈ addrFinset I}) :
    FC (Sum.inl a : Univ I) (Sum.inl b) ↔ b.1 = (a.1.1, a.1.2.1, 0 :: a.1.2.2) :=
  decide_eq_true_iff

@[simp] theorem fc_inr_left (k : Fin (budget I)) (y : Univ I) :
    ¬ FC (Sum.inr k : Univ I) y := by
  cases y <;> exact Bool.false_ne_true

@[simp] theorem fc_inr_right (k : Fin (budget I)) (y : Univ I) :
    ¬ FC y (Sum.inr k : Univ I) := by
  cases y <;> exact Bool.false_ne_true

@[simp] theorem ns_inl (a b : {a // a ∈ addrFinset I}) :
    NS (Sum.inl a : Univ I) (Sum.inl b) ↔
      ∃ j rp, a.1.2.2 = j :: rp ∧ b.1 = (a.1.1, a.1.2.1, (j + 1) :: rp) := by
  change nsA a.1 b.1 = true ↔ _
  unfold nsA
  rcases a with ⟨⟨q, c, rp⟩, ha⟩
  cases rp <;> simp

@[simp] theorem ns_inr_left (k : Fin (budget I)) (y : Univ I) :
    ¬ NS (Sum.inr k : Univ I) y := by
  cases y <;> exact Bool.false_ne_true

@[simp] theorem ns_inr_right (k : Fin (budget I)) (y : Univ I) :
    ¬ NS y (Sum.inr k : Univ I) := by
  cases y <;> exact Bool.false_ne_true

@[simp] theorem pair_inl (a b : {a // a ∈ addrFinset I}) :
    Pair (Sum.inl a : Univ I) (Sum.inl b) ↔
      a.1.2 = (false, []) ∧ b.1 = (a.1.1, true, []) :=
  decide_eq_true_iff

@[simp] theorem pair_inr_left (k : Fin (budget I)) (y : Univ I) :
    ¬ Pair (Sum.inr k : Univ I) y := by
  cases y <;> exact Bool.false_ne_true

@[simp] theorem pair_inr_right (k : Fin (budget I)) (y : Univ I) :
    ¬ Pair y (Sum.inr k : Univ I) := by
  cases y <;> exact Bool.false_ne_true

variable (I)

/-- A single node labelled `false`. -/
def leaf : STree := .node false []

/-- The tree rooted at an element of the encoding of an instance. -/
def treeE : Univ I → STree
  | .inl a => (subAddr I a.1).getD leaf
  | .inr _ => leaf

/-- The trees rooted at the node at an address and at its right siblings. -/
def sibsAt (a : Addr) : List STree :=
  match a.2.2 with
  | [] => (subAddr I a).toList
  | j :: rp => ((subAddr I (a.1, a.2.1, rp)).map fun u => u.children.drop j).getD []

/-- The trees rooted at an element of the encoding of an instance and at its right siblings. -/
def sibsE : Univ I → List STree
  | .inl a => sibsAt I a.1
  | .inr _ => [leaf]

theorem encoding_consistent : Consistent (treeE I) (sibsE I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | k)
    · obtain ⟨u, hu⟩ := exists_of_mem I a
      simp [treeE, labA, hu]
    · simp [treeE, leaf, OTree.label]
  · rintro (a | k) (c | k') h
    · rw [fc_inl] at h
      obtain ⟨u, hu⟩ := exists_of_mem I a
      obtain ⟨⟨q, b, rp⟩, ha⟩ := a
      simp only [treeE, sibsE, sibsAt, h]
      simp only at hu
      simp [hu]
    · simp at h
    · simp at h
    · simp at h
  · rintro (a | k) h
    · obtain ⟨u, hu⟩ := exists_of_mem I a
      obtain ⟨⟨q, b, rp⟩, ha⟩ := a
      simp only [treeE, hu, Option.getD_some]
      by_contra hne
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
      have hm : (q, b, 0 :: rp) ∈ addrFinset I := by
        rw [mem_addrFinset, subAddr_cons]
        simp only at hu
        simp [hu, hcs]
      exact h (.inl ⟨_, hm⟩) (by simp)
    · simp [treeE, leaf, OTree.children]
  · rintro (a | k) (c | k') h
    · rw [ns_inl] at h
      obtain ⟨j, rp', hrp, hc⟩ := h
      obtain ⟨u, hu⟩ := exists_of_mem I a
      obtain ⟨⟨q, b, rp⟩, ha⟩ := a
      simp only at hrp hu hc
      subst hrp
      rw [subAddr_cons] at hu
      obtain ⟨w, hw, hwu⟩ : ∃ w, subAddr I (q, b, rp') = some w ∧ w.children[j]? = some u := by
        cases h : subAddr I (q, b, rp') <;> simp_all
      obtain ⟨hj, hju⟩ := List.getElem?_eq_some_iff.mp hwu
      simp only [treeE, sibsE, sibsAt, hc, hw, Option.map_some, Option.getD_some]
      rw [subAddr_cons, hw]
      simp [hwu, List.drop_eq_getElem_cons hj, hju]
    · simp at h
    · simp at h
    · simp at h
  · rintro (a | k) h
    · obtain ⟨u, hu⟩ := exists_of_mem I a
      obtain ⟨⟨q, b, rp⟩, ha⟩ := a
      cases rp with
      | nil => simp [treeE, sibsE, sibsAt, hu]
      | cons j rp' =>
        simp only at hu
        rw [subAddr_cons] at hu
        obtain ⟨w, hw, hwu⟩ : ∃ w, subAddr I (q, b, rp') = some w ∧ w.children[j]? = some u := by
          cases h : subAddr I (q, b, rp') <;> simp_all
        obtain ⟨hj, hju⟩ := List.getElem?_eq_some_iff.mp hwu
        have hlen : w.children.length ≤ j + 1 := by
          by_contra hlt
          have hm : (q, b, (j + 1) :: rp') ∈ addrFinset I := by
            rw [mem_addrFinset, subAddr_cons, hw]
            simp only [Option.bind_some]
            exact Option.isSome_iff_exists.mpr ⟨_, List.getElem?_eq_getElem (by omega)⟩
          exact h (.inl ⟨_, hm⟩) (by simp)
        simp only [treeE, sibsE, sibsAt, hw, Option.map_some, Option.getD_some]
        rw [subAddr_cons, hw]
        simp [hwu, List.drop_eq_getElem_cons hj, hju, List.drop_eq_nil_of_le hlen]
    · simp [sibsE, treeE]

theorem pairs_iff (R : STree → STree → Prop) :
    (∀ x y : Univ I, Pair x y → R (treeE I x) (treeE I y)) ↔
      ∀ p ∈ I.pairs, R p.1 p.2 := by
  constructor
  · intro h p hp
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hp
    have h1 : (q, false, []) ∈ addrFinset I := by
      rw [mem_addrFinset, subAddr_nil, hq]; rfl
    have h2 : (q, true, []) ∈ addrFinset I := by
      rw [mem_addrFinset, subAddr_nil, hq]; rfl
    have := h (.inl ⟨_, h1⟩) (.inl ⟨_, h2⟩) (by simp)
    simpa [treeE, subAddr_nil, hq, side] using this
  · rintro h (⟨⟨q, b, rp⟩, ha⟩ | k) (⟨c, hb⟩ | k') hxy
    · simp only [pair_inl, Prod.mk.injEq] at hxy
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hxy
      obtain ⟨p, hp⟩ : ∃ p, I.pairs[q]? = some p := by
        have := (mem_addrFinset I _).mp ha
        rw [subAddr_nil] at this
        exact Option.isSome_iff_exists.mp (by simpa using this)
      have := h p (List.mem_of_getElem? hp)
      simpa [treeE, subAddr_nil, hp, side] using this
    · simp at hxy
    · simp at hxy
    · simp at hxy

/-- The budget elements of an encoded instance. -/
def budEquiv : {x : Univ I // Bud x} ≃ Fin (budget I) where
  toFun x := match x with
    | ⟨.inl a, h⟩ => absurd h (bud_inl a)
    | ⟨.inr k, _⟩ => k
  invFun k := ⟨.inr k, bud_inr k⟩
  left_inv := by
    rintro ⟨(a | k), h⟩
    · exact absurd h (bud_inl a)
    · rfl
  right_inv := fun _ => rfl

theorem card_bud : Nat.card {x : Univ I // Bud x} = budget I := by
  rw [Nat.card_congr (budEquiv I), Nat.card_eq_fintype_card, Fintype.card_fin]

end Encoded

/-! ## The cap on the bound `r` -/

mutual
/-- A tree as a tree pattern without variables. -/
def liftT : STree → Pattern
  | .node a cs => .node (.sym a) (liftL cs)

/-- A list of trees as tree patterns without variables. -/
def liftL : List STree → List Pattern
  | [] => []
  | c :: cs => liftT c :: liftL cs
end

mutual
theorem instantiate_liftT (θ : Valuation) : ∀ t : STree, instantiate θ (liftT t) = t
  | .node a cs => by rw [liftT, instantiate, instantiate_liftL θ cs]

theorem instantiate_liftL (θ : Valuation) : ∀ cs : List STree,
    instantiateList θ (liftL cs) = cs
  | [] => by rw [liftL, instantiateList]
  | c :: cs => by rw [liftL, instantiateList, instantiate_liftT θ c, instantiate_liftL θ cs]
end

mutual
theorem label_liftT : ∀ (t : STree), ∀ u ∈ subtrees (liftT t), ∃ a, u.label = .sym a
  | .node a cs, u, hu => by
    rw [liftT, subtrees, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨a, rfl⟩
    · exact label_liftL cs u hu

theorem label_liftL : ∀ (cs : List STree), ∀ u ∈ subtreesList (liftL cs), ∃ a, u.label = .sym a
  | [], u, hu => by simp [liftL, subtreesList] at hu
  | c :: cs, u, hu => by
    rw [liftL, subtreesList, List.mem_append] at hu
    rcases hu with hu | hu
    · exact label_liftT c u hu
    · exact label_liftL cs u hu
end

theorem valid_lift (t t' : STree) : (⟨liftT t, liftT t'⟩ : Transformation).Valid := by
  have hp : ∀ t : STree, IsTreePattern (liftT t) := by
    intro t u hu X hX
    obtain ⟨a, ha⟩ := label_liftT t u hu
    rw [ha] at hX
    cases hX
  have hn : ∀ (t : STree) (x : ℕ), PLabel.nvar x ∉ labels (liftT t) := by
    intro t x hx
    obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
    obtain ⟨a, ha⟩ := label_liftT t u hu
    rw [ha] at hx
    cases hx
  have ht : ∀ (t : STree) (x : ℕ), PLabel.tvar x ∉ labels (liftT t) := by
    intro t x hx
    obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
    obtain ⟨a, ha⟩ := label_liftT t u hu
    rw [ha] at hx
    cases hx
  exact ⟨hp t, hp t', fun x h => absurd h (hn t' x), fun x h => absurd h (ht t' x)⟩

/-- One transformation per example pair, rewriting its source tree into its target tree. -/
def trivialSet (I : Instance) : Set Transformation :=
  (fun p : STree × STree => (⟨liftT p.1, liftT p.2⟩ : Transformation)) '' {p | p ∈ I.pairs}

theorem trivialSet_encard (I : Instance) : (trivialSet I).encard ≤ I.pairs.length := by
  refine (Set.encard_image_le _ _).trans ?_
  have : {p | p ∈ I.pairs} = ((I.pairs.toFinset : Finset (STree × STree)) : Set _) := by
    ext p; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast List.toFinset_card_le _

theorem trivialSet_explains (I : Instance) :
    ∀ p ∈ I.pairs, ExplainsIn (trivialSet I) Problem.s p.1 p.2 := by
  intro p hp
  refine Or.inr ⟨_, ⟨p, hp, rfl⟩, p.2, ⟨⟨fun _ => false, fun _ => leaf⟩, ?_⟩, rfl⟩
  rw [instantiate_liftT, instantiate_liftT]
  exact SameContext.here _ _

theorem isYes_iff (I : Instance) : IsYes I ↔
    (∀ p ∈ I.pairs, IsBinary p.1 ∧ IsBinary p.2) ∧
    ∃ Γ : Set Transformation, (∀ ρ ∈ Γ, ρ.Valid) ∧ Γ.encard ≤ (budget I : ℕ∞) ∧
      ∀ p ∈ I.pairs, ExplainsIn Γ Problem.s p.1 p.2 := by
  constructor
  · rintro ⟨hb, Γ, hv, hc, he⟩
    refine ⟨hb, ?_⟩
    rcases Nat.le_total I.r (Problem.size I) with h | h
    · refine ⟨Γ, hv, ?_, he⟩
      rwa [budget, Nat.min_eq_left h]
    · refine ⟨trivialSet I, ?_, ?_, trivialSet_explains I⟩
      · rintro _ ⟨p, -, rfl⟩
        exact valid_lift _ _
      · rw [budget, Nat.min_eq_right h]
        exact (trivialSet_encard I).trans (by exact_mod_cast length_le_size I)
  · rintro ⟨hb, Γ, hv, hc, he⟩
    refine ⟨hb, Γ, hv, hc.trans (by exact_mod_cast Nat.min_le_left _ _), he⟩

theorem solvable_encoding_iff (I : Instance) : Solvable (Univ I) ↔ IsYes I := by
  rw [isYes_iff]
  constructor
  · rintro ⟨_, τ, σ, hc, hbin, Γ, hv, hcard, hex⟩
    have hτ : τ = treeE I := funext fun x => (consistent_unique hc (encoding_consistent I) x).1
    subst hτ
    rw [card_bud] at hcard
    exact ⟨(pairs_iff I (fun t t' => IsBinary t ∧ IsBinary t')).mp hbin, Γ, hv, hcard,
      (pairs_iff I (fun t t' => ExplainsIn Γ Problem.s t t')).mp hex⟩
  · rintro ⟨hbin, Γ, hv, hcard, hex⟩
    exact ⟨inferInstance, treeE I, sibsE I, encoding_consistent I,
      (pairs_iff I (fun t t' => IsBinary t ∧ IsBinary t')).mpr hbin, Γ, hv,
      by rw [card_bud]; exact hcard,
      (pairs_iff I (fun t t' => ExplainsIn Γ Problem.s t t')).mpr hex⟩

/-! ## Well-formedness -/

/-- The first-order shape conditions on the structures representing instances. -/
def WF (A : Type) [L.Structure A] : Prop :=
  -- budget elements carry no other relation
  (∀ x y : A, Bud x → ¬ Lab x ∧ ¬ FC x y ∧ ¬ FC y x ∧ ¬ NS x y ∧ ¬ NS y x ∧ ¬ Pair x y ∧
    ¬ Pair y x) ∧
  -- every node has at most one first child and at most one next sibling
  (∀ x y z : A, FC x y → FC x z → y = z) ∧
  (∀ x y z : A, NS x y → NS x z → y = z) ∧
  -- every node is the first child of at most one node, and the next sibling of at most one
  (∀ x y z : A, FC y x → FC z x → y = z) ∧
  (∀ x y z : A, NS y x → NS z x → y = z) ∧
  -- no node is both a first child and a next sibling
  (∀ x y z : A, FC y x → ¬ NS z x) ∧
  -- a node with a next sibling is not a root (it is a first child or a next sibling)
  (∀ x y : A, NS x y → ∃ z, FC z x ∨ NS z x) ∧
  -- the endpoints of `Pair` are roots
  (∀ x y z : A, Pair x y → ¬ FC z x ∧ ¬ NS z x ∧ ¬ FC z y ∧ ¬ NS z y) ∧
  -- every root (a node that is neither a first child nor a next sibling) is in some pair
  (∀ x : A, ¬ Bud x → (∀ z, ¬ FC z x ∧ ¬ NS z x) → ∃ y, Pair x y ∨ Pair y x) ∧
  -- a root is in at most one pair, on one side only
  (∀ x y z : A, Pair x y → Pair x z → y = z) ∧
  (∀ x y z : A, Pair y x → Pair z x → y = z) ∧
  (∀ x y z : A, Pair x y → ¬ Pair z x)

/-- The well-formedness sentence: the conjunction of the conditions of `WF`, in the same
order. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x y, ltBud(x) → ¬ ltLab(x) ∧ ¬ ltFc(x, y) ∧ ¬ ltFc(y, x) ∧ ¬ ltNs(x, y) ∧
    ¬ ltNs(y, x) ∧ ¬ ltPair(x, y) ∧ ¬ ltPair(y, x)) ⊓
  ((fo% ∀ x y z, ltFc(x, y) → ltFc(x, z) → y ≐ z) ⊓
  ((fo% ∀ x y z, ltNs(x, y) → ltNs(x, z) → y ≐ z) ⊓
  ((fo% ∀ x y z, ltFc(y, x) → ltFc(z, x) → y ≐ z) ⊓
  ((fo% ∀ x y z, ltNs(y, x) → ltNs(z, x) → y ≐ z) ⊓
  ((fo% ∀ x y z, ltFc(y, x) → ¬ ltNs(z, x)) ⊓
  ((fo% ∀ x y, ltNs(x, y) → ∃ z, ltFc(z, x) ∨ ltNs(z, x)) ⊓
  ((fo% ∀ x y z, ltPair(x, y) →
      ¬ ltFc(z, x) ∧ ¬ ltNs(z, x) ∧ ¬ ltFc(z, y) ∧ ¬ ltNs(z, y)) ⊓
  ((fo% ∀ x, ¬ ltBud(x) → (∀ z, ¬ ltFc(z, x) ∧ ¬ ltNs(z, x)) →
      ∃ y, ltPair(x, y) ∨ ltPair(y, x)) ⊓
  ((fo% ∀ x y z, ltPair(x, y) → ltPair(x, z) → y ≐ z) ⊓
  ((fo% ∀ x y z, ltPair(y, x) → ltPair(z, x) → y ≐ z) ⊓
  (fo% ∀ x y z, ltPair(x, y) → ¬ ltPair(z, x))))))))))))

/-- The well-formed structures: the models of `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem forall_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∀ i, P i) ↔ ∀ x, P ![x] :=
  ⟨fun h x => h _, fun h i => by convert h (i 0) using 2; ext j; fin_cases j; rfl⟩

theorem forall_fin2 {A : Type} {P : (Fin 2 → A) → Prop} : (∀ i, P i) ↔ ∀ x y, P ![x, y] :=
  ⟨fun h x y => h _, fun h i => by convert h (i 0) (i 1) using 2; ext j; fin_cases j <;> rfl⟩

theorem forall_fin3 {A : Type} {P : (Fin 3 → A) → Prop} :
    (∀ i, P i) ↔ ∀ x y z, P ![x, y, z] :=
  ⟨fun h x y z => h _, fun h i => by
    convert h (i 0) (i 1) (i 2) using 2; ext j; fin_cases j <;> rfl⟩

theorem exists_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∃ i, P i) ↔ ∃ x, P ![x] :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by convert h using 2; ext j; fin_cases j; rfl⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

/-- The meaning of the well-formedness sentence. -/
theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_not, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin1, forall_fin2, forall_fin3, exists_fin1]
  simp
  rfl

section WFEncoded

variable (I : Instance)

/-- A node at a non-root address is a first child or a next sibling. -/
theorem exists_pred (a : {a // a ∈ addrFinset I}) (j : ℕ) (rp : List ℕ) (h : a.1.2.2 = j :: rp) :
    ∃ z : Univ I, FC z (Sum.inl a) ∨ NS z (Sum.inl a) := by
  obtain ⟨u, hu⟩ := exists_of_mem I a
  obtain ⟨⟨q, b, rp'⟩, ha⟩ := a
  simp only at h hu
  subst h
  rw [subAddr_cons] at hu
  obtain ⟨w, hw, hwu⟩ : ∃ w, subAddr I (q, b, rp) = some w ∧ w.children[j]? = some u := by
    cases h : subAddr I (q, b, rp) <;> simp_all
  have hj := (List.getElem?_eq_some_iff.mp hwu).1
  cases j with
  | zero =>
    have hm : (q, b, rp) ∈ addrFinset I := by rw [mem_addrFinset, hw]; rfl
    exact ⟨.inl ⟨_, hm⟩, Or.inl (by simp)⟩
  | succ j =>
    have hm : (q, b, j :: rp) ∈ addrFinset I := by
      rw [mem_addrFinset, subAddr_cons, hw]
      simp only [Option.bind_some]
      exact Option.isSome_iff_exists.mpr ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨.inl ⟨_, hm⟩, Or.inr (by simp)⟩

theorem wf_encoding : WF (Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | k) y h
    · exact absurd h (bud_inl a)
    · simp
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    obtain ⟨j, rp, h, hb⟩ := h1
    obtain ⟨j', rp', h', hc⟩ := h2
    rw [h] at h'
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact congrArg Sum.inl (Subtype.ext (hb.trans hc.symm))
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    rw [h1] at h2
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h2
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h2.1 (Prod.ext h2.2.1 h2.2.2)))
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    obtain ⟨j, rp, hb, ha⟩ := h1
    obtain ⟨j', rp', hc, ha'⟩ := h2
    rw [ha] at ha'
    simp only [Prod.mk.injEq, List.cons.injEq, Nat.add_right_cancel_iff] at ha'
    obtain ⟨h1, h2, rfl, rfl⟩ := ha'
    refine congrArg Sum.inl (Subtype.ext ?_)
    rcases b with ⟨⟨_, _, _⟩, _⟩
    rcases c with ⟨⟨_, _, _⟩, _⟩
    simp_all
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2 ⊢
    obtain ⟨j, rp, -, h⟩ := h2
    rw [h1] at h
    simp at h
  · rintro (a | k) (b | k') h <;> simp at h
    obtain ⟨j, rp, h, -⟩ := h
    exact exists_pred I a j rp h
  · rintro (a | k) (b | k') z h <;> simp at h
    obtain ⟨ha, hb⟩ := h
    have ha2 : a.1.2.2 = [] := by rw [ha]
    have hb2 : b.1.2.2 = [] := by rw [hb]
    rcases z with (z | k)
    · simp only [fc_inl, ns_inl, not_exists, not_and]
      refine ⟨fun h => ?_, fun j rp _ h => ?_, fun h => ?_, fun j rp _ h => ?_⟩ <;>
      · have := congrArg (fun x : Addr => x.2.2) h
        simp [ha2, hb2] at this
    · simp
  · rintro (a | k) hb h
    · obtain ⟨⟨q, b, rp⟩, ha⟩ := a
      cases rp with
      | cons j rp =>
        obtain ⟨z, hz⟩ := exists_pred I ⟨(q, b, j :: rp), ha⟩ j rp rfl
        rcases hz with hz | hz
        · exact absurd hz (h z).1
        · exact absurd hz (h z).2
      | nil =>
        have hp := (mem_addrFinset I _).mp ha
        rw [subAddr_nil] at hp
        obtain ⟨p, hq⟩ : ∃ p, I.pairs[q]? = some p :=
          Option.isSome_iff_exists.mp (by simpa using hp)
        cases b with
        | false =>
          have hm : (q, true, []) ∈ addrFinset I := by
            rw [mem_addrFinset, subAddr_nil, hq]; rfl
          exact ⟨.inl ⟨_, hm⟩, Or.inl (by simp)⟩
        | true =>
          have hm : (q, false, []) ∈ addrFinset I := by
            rw [mem_addrFinset, subAddr_nil, hq]; rfl
          exact ⟨.inl ⟨_, hm⟩, Or.inr (by simp)⟩
    · exact absurd (bud_inr k) hb
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    exact congrArg Sum.inl (Subtype.ext (h1.2.trans h2.2.symm))
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2
    obtain ⟨hb, ha⟩ := h1
    obtain ⟨hc, ha'⟩ := h2
    rw [ha] at ha'
    simp only [Prod.mk.injEq, and_true] at ha'
    refine congrArg Sum.inl (Subtype.ext ?_)
    rcases b with ⟨⟨_, _, _⟩, _⟩
    rcases c with ⟨⟨_, _, _⟩, _⟩
    simp_all
  · rintro (a | k) (b | k') (c | k'') h1 h2 <;> simp at h1 h2 ⊢
    have := h1.1
    rw [h2.2] at this
    simp at this

end WFEncoded

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  change IsYes I ↔ (Univ I) ⊨ wfSentence ∧ Solvable (Univ I)
  rw [realize_wfSentence, solvable_encoding_iff]
  exact ⟨fun h => ⟨wf_encoding I, h⟩, And.right⟩

/-! ## Size of the trees read off a well-formed structure -/

section ReadSize

variable {A : Type} [L.Structure A]

/-- An edge of the first-child / next-sibling graph. -/
def Edge (x y : A) : Prop := FC x y ∨ NS x y

/-- In a well-formed structure, every element has at most one incoming edge. -/
theorem edge_unique (hw : WF A) {u v z : A} (hu : Edge u z) (hv : Edge v z) : u = v := by
  obtain ⟨-, -, -, hfc, hns, hfn, -⟩ := hw
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hfc z u v hu hv
  · exact absurd hv (hfn z u v hu)
  · exact absurd hu (hfn z v u hv)
  · exact hns z u v hu hv

/-- In a well-formed structure, two elements from which a common element is reachable are
comparable for reachability. -/
theorem reach_total (hw : WF A) {a b z : A} (ha : Relation.ReflTransGen Edge a z)
    (hb : Relation.ReflTransGen Edge b z) :
    Relation.ReflTransGen Edge a b ∨ Relation.ReflTransGen Edge b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail z' z ha' e ih =>
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨c, hbc, hc⟩
    · exact Or.inl (ha'.tail e)
    · rw [edge_unique hw hc e] at hbc
      exact ih hbc

/-- In a well-formed structure, the trees read off an element and its right siblings have
at most as many nodes as the structure has elements. -/
theorem numNodesList_le [Fintype A] (hw : WF A) {τ : A → STree} {σ : A → List STree}
    (hc : Consistent τ σ) (x : A) : numNodesList (σ x) ≤ Fintype.card A := by
  classical
  let reach : A → Finset A := fun x => Finset.univ.filter fun y => Relation.ReflTransGen Edge x y
  let m : A → ℕ := fun y => numNodesList (σ y)
  have hτσ : ∀ y, numNodes (τ y) ≤ m y := by
    intro y
    by_cases hy : ∃ z, NS y z
    · obtain ⟨z, hz⟩ := hy
      simp only [m, hc.ns y z hz, numNodesList]
      omega
    · push Not at hy
      simp [m, hc.last y hy, numNodesList]
  have step_lt : ∀ y z, Edge y z → m z < m y := by
    rintro y z (h | h)
    · have h1 := hτσ y
      have h2 : numNodes (τ y) = 1 + m z := by
        simp only [m]
        rw [← hc.fc y z h, eta (τ y), numNodes]
        rfl
      omega
    · simp only [m, hc.ns y z h, numNodesList]
      have := numNodes_pos (τ y)
      omega
  have rtg_le : ∀ y z, Relation.ReflTransGen Edge y z → m z ≤ m y := by
    intro y z h
    induction h with
    | refl => exact le_rfl
    | tail _ h2 ih => exact (step_lt _ _ h2).le.trans ih
  have mem_reach : ∀ y z, z ∈ reach y ↔ Relation.ReflTransGen Edge y z := by
    intro y z
    simp [reach]
  -- the elements reachable from the first child, and from the next sibling
  let C : A → Finset A := fun y => (Finset.univ.filter fun c => FC y c).biUnion reach
  let N : A → Finset A := fun y => (Finset.univ.filter fun c => NS y c).biUnion reach
  have mem_C : ∀ y z, z ∈ C y ↔ ∃ c, FC y c ∧ Relation.ReflTransGen Edge c z := by
    intro y z
    simp [C, mem_reach]
  have mem_N : ∀ y z, z ∈ N y ↔ ∃ c, NS y c ∧ Relation.ReflTransGen Edge c z := by
    intro y z
    simp [N, mem_reach]
  have hsub : ∀ y, insert y (C y ∪ N y) ⊆ reach y := by
    intro y z hz
    rw [mem_reach]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Relation.ReflTransGen.refl
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨c, hyc, hcz⟩ := (mem_C y z).mp hz
        exact Relation.ReflTransGen.head (Or.inl hyc) hcz
      · obtain ⟨c, hyc, hcz⟩ := (mem_N y z).mp hz
        exact Relation.ReflTransGen.head (Or.inr hyc) hcz
  have hnotC : ∀ y, y ∉ C y := by
    intro y h
    obtain ⟨c, hyc, hcy⟩ := (mem_C y y).mp h
    have := rtg_le _ _ hcy
    have := step_lt _ _ (Or.inl hyc)
    omega
  have hnotN : ∀ y, y ∉ N y := by
    intro y h
    obtain ⟨c, hyc, hcy⟩ := (mem_N y y).mp h
    have := rtg_le _ _ hcy
    have := step_lt _ _ (Or.inr hyc)
    omega
  have hdisj : ∀ y, Disjoint (C y) (N y) := by
    intro y
    rw [Finset.disjoint_left]
    intro z hzc hzn
    obtain ⟨c, hyc, hcz⟩ := (mem_C y z).mp hzc
    obtain ⟨d, hyd, hdz⟩ := (mem_N y z).mp hzn
    have hnot : ¬ (FC y c ∧ NS y c) := fun h => hw.2.2.2.2.2.1 c y y h.1 h.2
    rcases reach_total hw hcz hdz with h | h
    · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨u, hcu, hu⟩
      · exact hnot ⟨hyc, hyd⟩
      · rw [edge_unique hw hu (Or.inr hyd)] at hcu
        have := rtg_le _ _ hcu
        have := step_lt _ _ (Or.inl hyc)
        omega
    · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨u, hdu, hu⟩
      · exact hnot ⟨hyc, hyd⟩
      · rw [edge_unique hw hu (Or.inl hyc)] at hdu
        have := rtg_le _ _ hdu
        have := step_lt _ _ (Or.inr hyd)
        omega
  have hcard : ∀ y, 1 + (C y).card + (N y).card ≤ (reach y).card := by
    intro y
    have h1 := Finset.card_le_card (hsub y)
    rw [Finset.card_insert_of_notMem (by simp [hnotC y, hnotN y]),
      Finset.card_union_of_disjoint (hdisj y)] at h1
    omega
  have main : ∀ n y, m y ≤ n → m y ≤ (reach y).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro y hy
    have hC : numNodesList (τ y).children ≤ (C y).card := by
      by_cases h : ∃ c, FC y c
      · obtain ⟨c, hc'⟩ := h
        rw [hc.fc y c hc']
        have hlt := step_lt _ _ (Or.inl hc')
        have h1 := ih (m c) (by omega) c le_rfl
        have h2 : reach c ⊆ C y := fun z hz =>
          (mem_C y z).mpr ⟨c, hc', (mem_reach c z).mp hz⟩
        exact h1.trans (Finset.card_le_card h2)
      · push Not at h
        rw [hc.leaf y h]
        simp [numNodesList]
    have hN : m y = numNodes (τ y) + (if h : ∃ z, NS y z then m h.choose else 0) := by
      split
      · next h =>
        simp only [m, hc.ns y _ h.choose_spec, numNodesList]
      · next h =>
        push Not at h
        simp [m, hc.last y h, numNodesList]
    have hN' : (if h : ∃ z, NS y z then m h.choose else 0) ≤ (N y).card := by
      split
      · next h =>
        have hlt := step_lt _ _ (Or.inr h.choose_spec)
        have h1 := ih (m h.choose) (by omega) h.choose le_rfl
        have h2 : reach h.choose ⊆ N y := fun z hz =>
          (mem_N y z).mpr ⟨h.choose, h.choose_spec, (mem_reach _ z).mp hz⟩
        exact h1.trans (Finset.card_le_card h2)
      · exact Nat.zero_le _
    have hτ : numNodes (τ y) = 1 + numNodesList (τ y).children := by
      rw [eta (τ y), numNodes]
      rfl
    have := hcard y
    omega
  exact (main _ x le_rfl).trans (Finset.card_le_univ _)

end ReadSize

/-! ## The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The well-formedness conditions `WF`, on a presented structure, written with its relation
table. -/
def WFB : Prop :=
  -- budget elements carry no other relation
  (∀ x y : Fin S.card, (S.relBool ltBud ![x] = true)→ ¬ (S.relBool ltLab ![x] = true)∧ ¬ (S.relBool ltFc ![x, y] = true)∧ ¬ (S.relBool ltFc ![y, x] = true)∧ ¬ (S.relBool ltNs ![x, y] = true)∧ ¬ (S.relBool ltNs ![y, x] = true)∧ ¬ (S.relBool ltPair ![x, y] = true)∧
    ¬ (S.relBool ltPair ![y, x] = true)) ∧
  -- every node has at most one first child and at most one next sibling
  (∀ x y z : Fin S.card, (S.relBool ltFc ![x, y] = true)→ (S.relBool ltFc ![x, z] = true)→ y = z) ∧
  (∀ x y z : Fin S.card, (S.relBool ltNs ![x, y] = true)→ (S.relBool ltNs ![x, z] = true)→ y = z) ∧
  -- every node is the first child of at most one node, and the next sibling of at most one
  (∀ x y z : Fin S.card, (S.relBool ltFc ![y, x] = true)→ (S.relBool ltFc ![z, x] = true)→ y = z) ∧
  (∀ x y z : Fin S.card, (S.relBool ltNs ![y, x] = true)→ (S.relBool ltNs ![z, x] = true)→ y = z) ∧
  -- no node is both a first child and a next sibling
  (∀ x y z : Fin S.card, (S.relBool ltFc ![y, x] = true)→ ¬ (S.relBool ltNs ![z, x] = true)) ∧
  -- a node with a next sibling is not a root (it is a first child or a next sibling)
  (∀ x y : Fin S.card, (S.relBool ltNs ![x, y] = true)→ ∃ z, (S.relBool ltFc ![z, x] = true)∨ (S.relBool ltNs ![z, x] = true)) ∧
  -- the endpoints of `Pair` are roots
  (∀ x y z : Fin S.card, (S.relBool ltPair ![x, y] = true)→ ¬ (S.relBool ltFc ![z, x] = true)∧ ¬ (S.relBool ltNs ![z, x] = true)∧ ¬ (S.relBool ltFc ![z, y] = true)∧ ¬ (S.relBool ltNs ![z, y] = true)) ∧
  -- every root (a node that is neither a first child nor a next sibling) is in some pair
  (∀ x : Fin S.card, ¬ (S.relBool ltBud ![x] = true)→ (∀ z, ¬ (S.relBool ltFc ![z, x] = true)∧ ¬ (S.relBool ltNs ![z, x] = true)) → ∃ y, (S.relBool ltPair ![x, y] = true)∨ (S.relBool ltPair ![y, x] = true)) ∧
  -- a root is in at most one pair, on one side only
  (∀ x y z : Fin S.card, (S.relBool ltPair ![x, y] = true)→ (S.relBool ltPair ![x, z] = true)→ y = z) ∧
  (∀ x y z : Fin S.card, (S.relBool ltPair ![y, x] = true)→ (S.relBool ltPair ![z, x] = true)→ y = z) ∧
  (∀ x y z : Fin S.card, (S.relBool ltPair ![x, y] = true)→ ¬ (S.relBool ltPair ![z, x] = true))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Decidable (WFB S) := by
  unfold WFB
  infer_instance

theorem wfb_iff : WFB S ↔ WF (Fin S.card) := Iff.rfl

/-- The label of an element of a presented structure. -/
def labOf (x : Fin S.card) : Bool := S.relBool ltLab ![x]

/-- The first element `c` (in the order of `Fin S.card`) with `ltFc x c`, if any. -/
def fcOf (x : Fin S.card) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun c => S.relBool ltFc ![x, c]

/-- The first element `y` (in the order of `Fin S.card`) with `ltNs x y`, if any. -/
def nsOf (x : Fin S.card) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun y => S.relBool ltNs ![x, y]

/-- `readTrees S x`: the list of the trees rooted at `x` and at its right siblings, in order,
read by following first children and next siblings. Every element visited spends one unit
of the budget. -/
def readTrees (x : Fin S.card) : Coding.Budget (List STree) :=
  Coding.Budget.fix (fun rec x =>
    (match fcOf S x with
      | some c => rec c
      | none => pure []) >>= fun cs =>
    (match nsOf S x with
      | some y => rec y
      | none => pure []) >>= fun rest =>
    pure (.node (labOf S x) cs :: rest)) x

/-- The list of trees read at an element and its right siblings, with a budget of as many
steps as the structure has elements (the empty list if the budget does not suffice). -/
def sibsD (x : Fin S.card) : List STree := ((readTrees S x).run S.card).getD []

/-- The tree read at an element: the first tree of `sibsD S x`. -/
def treeD (x : Fin S.card) : STree :=
  match sibsD S x with
  | t :: _ => t
  | [] => leaf

/-- The conditions of `Consistent` for the trees read by `treeD` and `sibsD`. -/
def ConsistentD : Prop :=
  ∀ x : Fin S.card, (treeD S x).label = labOf S x ∧
    (∀ c, S.relBool ltFc ![x, c] = true → (treeD S x).children = sibsD S c) ∧
    ((∀ c, S.relBool ltFc ![x, c] = false) → (treeD S x).children = []) ∧
    (∀ y, S.relBool ltNs ![x, y] = true → sibsD S x = treeD S x :: sibsD S y) ∧
    ((∀ y, S.relBool ltNs ![x, y] = false) → sibsD S x = [treeD S x])

instance : Decidable (ConsistentD S) := by
  unfold ConsistentD
  infer_instance

/-- The pairs of trees read at the endpoints of `ltPair`. -/
def pairsD : List (STree × STree) :=
  (List.finRange S.card).flatMap fun x => (List.finRange S.card).filterMap fun y =>
    if S.relBool ltPair ![x, y] then some (treeD S x, treeD S y) else none

/-- The number of budget elements. -/
def budD : ℕ := (Finset.univ.filter fun x : Fin S.card => S.relBool ltBud ![x] = true).card

/-- A fixed no-instance (its source tree has a node with three children). -/
def noInstance : Instance := ⟨[(.node false [leaf, leaf, leaf], leaf)], 0⟩

/-- The decoder: `none` on structures that are not well-formed. On well-formed ones: if
trees can be read off the structure, the instance whose example pairs are the pairs of trees
at the endpoints of `ltPair` and whose bound is the number of budget elements; otherwise a
fixed no-instance. -/
def decode : Option Instance :=
  if WFB S then some (if ConsistentD S then ⟨pairsD S, budD S⟩ else noInstance) else none

/-- The step of the recursion of `readTrees`. -/
def readStep (rec : Fin S.card → Coding.Budget (List STree)) (x : Fin S.card) :
    Coding.Budget (List STree) :=
  (match fcOf S x with
    | some c => rec c
    | none => pure []) >>= fun cs =>
  (match nsOf S x with
    | some y => rec y
    | none => pure []) >>= fun rest =>
  pure (.node (labOf S x) cs :: rest)

theorem readTrees_eq (x : Fin S.card) : readTrees S x = Coding.Budget.fix (readStep S) x := rfl

theorem fcOf_some {x c : Fin S.card} (h : fcOf S x = some c) : FC x c :=
  List.find?_some (p := fun c => S.relBool ltFc ![x, c]) h

theorem fcOf_none {x : Fin S.card} (h : fcOf S x = none) (c : Fin S.card) : ¬ FC x c := by
  rw [fcOf, List.find?_eq_none] at h
  exact h c (List.mem_finRange c)

theorem nsOf_some {x y : Fin S.card} (h : nsOf S x = some y) : NS x y :=
  List.find?_some (p := fun y => S.relBool ltNs ![x, y]) h

theorem nsOf_none {x : Fin S.card} (h : nsOf S x = none) (y : Fin S.card) : ¬ NS x y := by
  rw [nsOf, List.find?_eq_none] at h
  exact h y (List.mem_finRange y)

theorem numNodesList_pos {A : Type} [L.Structure A] {τ : A → STree} {σ : A → List STree}
    (hc : Consistent τ σ) (x : A) : 1 ≤ numNodesList (σ x) := by
  have := numNodes_pos (τ x)
  by_cases hy : ∃ y, NS x y
  · obtain ⟨y, hy⟩ := hy
    rw [hc.ns x y hy, numNodesList]
    omega
  · push Not at hy
    rw [hc.last x hy, numNodesList]
    omega

theorem node_eq {A : Type} [L.Structure A] {τ : A → STree} {σ : A → List STree}
    (hc : Consistent τ σ) (x : A) (b : Bool) (hb : b = true ↔ Lab x) :
    (τ x).label = b := by
  have := hc.label x
  cases h1 : (τ x).label <;> cases b <;> simp_all

/-- With a consistent reading, the recursion of `readTrees` computes it as soon as the budget
covers the number of nodes read. -/
theorem fixAux_readStep {τ : Fin S.card → STree} {σ : Fin S.card → List STree}
    (hc : Consistent τ σ) : ∀ (k b : ℕ) (x : Fin S.card), numNodesList (σ x) ≤ b → b ≤ k →
      (Coding.Budget.fixAux (readStep S) k x).raw b = some (σ x, b - numNodesList (σ x)) := by
  intro k
  induction k with
  | zero =>
    intro b x h1 h2
    have := numNodesList_pos hc x
    omega
  | succ k ih =>
    intro b x h1 h2
    have hpos := numNodesList_pos hc x
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    have hlab : (τ x).label = labOf S x := node_eq hc x _ Iff.rfl
    have hτ : numNodes (τ x) = 1 + numNodesList (τ x).children := by
      rw [eta (τ x), numNodes]
      rfl
    -- the children
    obtain ⟨mc, hmc, hcs⟩ : ∃ mc, numNodesList (τ x).children = mc ∧
        ∀ b', mc ≤ b' → b' ≤ k →
          (match fcOf S x with
            | some c => Coding.Budget.fixAux (readStep S) k c
            | none => pure []).raw b' = some ((τ x).children, b' - mc) := by
      cases h : fcOf S x with
      | some c =>
        have hfc := fcOf_some S h
        refine ⟨_, rfl, fun b' hb1 hb2 => ?_⟩
        rw [hc.fc x c hfc] at hb1 ⊢
        exact ih b' c hb1 hb2
      | none =>
        rw [hc.leaf x (fcOf_none S h)]
        exact ⟨0, rfl, fun b' _ _ => rfl⟩
    -- the right siblings
    obtain ⟨mr, rest, hσ, hmr, hrs⟩ : ∃ mr rest, σ x = τ x :: rest ∧ numNodesList rest = mr ∧
        ∀ b', mr ≤ b' → b' ≤ k →
          (match nsOf S x with
            | some y => Coding.Budget.fixAux (readStep S) k y
            | none => pure []).raw b' = some (rest, b' - mr) := by
      cases h : nsOf S x with
      | some y =>
        have hns := nsOf_some S h
        exact ⟨_, _, hc.ns x y hns, rfl, fun b' hb1 hb2 => ih b' y hb1 hb2⟩
      | none =>
        exact ⟨0, [], hc.last x (nsOf_none S h), rfl, fun b' _ _ => rfl⟩
    have hN : numNodesList (σ x) = 1 + mc + mr := by
      rw [hσ, numNodesList, hτ, hmc, hmr]
    have hnode : τ x = .node (labOf S x) (τ x).children := by
      rw [← hlab]
      exact eta _
    simp only [readStep, Coding.Budget.raw_bind]
    rw [hcs b (by omega) (by omega)]
    simp only
    rw [hrs (b - mc) (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure]
    rw [hN, hσ, ← hnode]
    congr 2
    omega

/-- On a well-formed structure with a consistent reading, `sibsD` and `treeD` compute it. -/
theorem readD_eq (hw : WF (Fin S.card)) {τ : Fin S.card → STree} {σ : Fin S.card → List STree}
    (hc : Consistent τ σ) (x : Fin S.card) : sibsD S x = σ x ∧ treeD S x = τ x := by
  have hle : numNodesList (σ x) ≤ S.card := by
    simpa using numNodesList_le hw hc x
  have hs : sibsD S x = σ x := by
    rw [sibsD, readTrees_eq, Coding.Budget.run, Coding.Budget.raw_fix,
      fixAux_readStep S hc S.card S.card x hle le_rfl]
    rfl
  refine ⟨hs, ?_⟩
  have hσ : ∃ rest, σ x = τ x :: rest := by
    by_cases hy : ∃ y, NS x y
    · obtain ⟨y, hy⟩ := hy
      exact ⟨_, hc.ns x y hy⟩
    · push Not at hy
      exact ⟨_, hc.last x hy⟩
  obtain ⟨rest, hrest⟩ := hσ
  rw [treeD, hs, hrest]

theorem consistentD_iff : ConsistentD S ↔ Consistent (treeD S) (sibsD S) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x c hc => (h x).2.1 c hc, fun x hx => (h x).2.2.1 fun c => ?_,
      fun x y hy => (h x).2.2.2.1 y hy, fun x hx => (h x).2.2.2.2 fun y => ?_⟩
    · change _ ↔ labOf S x = true
      rw [(h x).1]
    · exact Bool.eq_false_iff.mpr (hx c)
    · exact Bool.eq_false_iff.mpr (hx y)
  · intro h x
    refine ⟨?_, fun c hc => h.fc x c hc, fun hx => h.leaf x fun c hc => ?_,
      fun y hy => h.ns x y hy, fun hx => h.last x fun y hy => ?_⟩
    · have := h.label x
      change _ ↔ labOf S x = true at this
      cases h1 : (treeD S x).label <;> cases h2 : labOf S x <;> simp_all
    · change S.relBool ltFc ![x, c] = true at hc
      simp [hx c] at hc
    · change S.relBool ltNs ![x, y] = true at hy
      simp [hx y] at hy

theorem mem_pairsD (p : STree × STree) :
    p ∈ pairsD S ↔ ∃ x y : Fin S.card, Pair x y ∧ p = (treeD S x, treeD S y) := by
  simp only [pairsD, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨x, y, h, rfl⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨x, y, h, rfl⟩

theorem card_budD : Nat.card {x : Fin S.card // Bud x} = budD S := by
  rw [budD, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Bud])

theorem not_isYes_noInstance : ¬ IsYes noInstance := by
  intro h
  have h1 := (h.1 _ (List.mem_singleton_self _)).1
  have := h1 (.node false [leaf, leaf, leaf]) (by simp [subtrees])
  simp [OTree.children] at this

theorem decode_sound (i : Instance) (hi : i ∈ decode S) :
    IsYes i ↔ problem (Fin S.card) := by
  change IsYes i ↔ Solvable (Fin S.card)
  unfold decode at hi
  split at hi
  case isFalse => simp at hi
  next hw =>
  replace hw := (wfb_iff S).mp hw
  rw [Option.mem_def, Option.some.injEq] at hi
  split at hi
  · next hcons =>
    subst hi
    have hc := (consistentD_iff S).mp hcons
    have hpairs : ∀ R : STree → STree → Prop,
        (∀ p ∈ pairsD S, R p.1 p.2) ↔ ∀ x y : Fin S.card, Pair x y → R (treeD S x) (treeD S y) := by
      intro R
      constructor
      · intro h x y hxy
        exact h _ ((mem_pairsD S _).mpr ⟨x, y, hxy, rfl⟩)
      · intro h p hp
        obtain ⟨x, y, hxy, rfl⟩ := (mem_pairsD S p).mp hp
        exact h x y hxy
    constructor
    · rintro ⟨hb, Γ, hv, hcard, hex⟩
      refine ⟨inferInstance, treeD S, sibsD S, hc,
        (hpairs fun t t' => IsBinary t ∧ IsBinary t').mp hb, Γ, hv, ?_,
        (hpairs fun t t' => ExplainsIn Γ Problem.s t t').mp hex⟩
      rw [card_budD]
      exact hcard
    · rintro ⟨_, τ, σ, hc', hb, Γ, hv, hcard, hex⟩
      have hτ : τ = treeD S := funext fun x => (consistent_unique hc' hc x).1
      subst hτ
      refine ⟨(hpairs fun t t' => IsBinary t ∧ IsBinary t').mpr hb, Γ, hv, ?_,
        (hpairs fun t t' => ExplainsIn Γ Problem.s t t').mpr hex⟩
      rw [← card_budD]
      exact hcard
  · next hcons =>
    subst hi
    refine ⟨fun h => absurd h not_isYes_noInstance, ?_⟩
    rintro ⟨_, τ, σ, hc', -⟩
    refine absurd ((consistentD_iff S).mpr ?_) hcons
    have h1 : treeD S = τ := funext fun x => (readD_eq S hw hc' x).2
    have h2 : sibsD S = σ := funext fun x => (readD_eq S hw hc' x).1
    rw [h1, h2]
    exact hc'

theorem decode_total (hw : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hw' : WFB S := (wfb_iff S).mpr (realize_wfSentence.mp hw)
  unfold decode
  simp [hw']

end Decoder

/-- The decoding of structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := fun S _ hw => decode_total S hw

end Spec

/-- Proposition 5: LearningTreeTransformations, with `s = 1` fixed and all trees binary with
labels from a binary alphabet, is NP-hard (on well-formed structures). -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
