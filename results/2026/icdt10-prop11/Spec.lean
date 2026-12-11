import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# 2-Orientability on finite structures

An undirected graph, given as a list of edges, is represented by its *incidence
structure*: one element per node, one element per listed edge, a binary relation
joining each edge element to its endpoints, and unrelated padding elements so that
the universe has exactly `Problem.size` elements.

* `Spec.L`: the vocabulary (`node`, `edge` unary, `inc` binary).
* `Spec.problem`: some linear order of the nodes makes every directed path of the
  orientation have at most 2 edges, two distinct nodes being adjacent when some
  edge element is incident to both.
* `Spec.wfSentence`: nodes and edge elements are disjoint, incidences go from an
  edge element to a node, and each edge element is incident to exactly two
  distinct nodes.
* `Spec.encoding`, `Spec.faithful`, `Spec.decoding`.
-/

namespace FirstOrder

namespace Language

/-- The relational language of incidence structures of undirected graphs. -/
fo_language incGraph with ig where
  /-- `node a`: the element `a` is a node of the graph. -/
  node : 1
  /-- `edge a`: the element `a` stands for one listed edge of the graph. -/
  edge : 1
  /-- `inc a b`: the edge element `a` has the node `b` as one of its endpoints. -/
  inc : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary: unary `node` and `edge`, binary `inc`. -/
abbrev L : FirstOrder.Language.{0, 0} := FirstOrder.Language.incGraph

/-! ### Reading the vocabulary off a structure -/

section Shorthands

variable {A : Type} [L.Structure A]

/-- Being a node. -/
def IsNode (a : A) : Prop := RelMap igNode ![a]

/-- Being an edge element. -/
def IsEdge (a : A) : Prop := RelMap igEdge ![a]

/-- The edge element `a` is incident to `b`. -/
def Inc (a b : A) : Prop := RelMap igInc ![a, b]

/-- The nodes of a structure. -/
def Node (A : Type) [L.Structure A] : Type := {a : A // IsNode a}

/-- Two nodes are adjacent when they are distinct and some edge element is incident
to both. -/
def NAdj (u v : Node A) : Prop :=
  u.1 ≠ v.1 ∧ ∃ e : A, IsEdge e ∧ Inc e u.1 ∧ Inc e v.1

end Shorthands

/-- A graph on the node type `N`, with adjacency `adj`, is 2-orientable: some linear
order `le` on `N` makes every directed path of the orientation (a nonempty list of
pairwise distinct nodes, consecutive ones `u, v` satisfying `adj u v ∧ le u v`)
have at most 2 edges. -/
def TwoOrientable (N : Type) (adj : N → N → Prop) : Prop :=
  ∃ le : N → N → Prop, IsLinearOrder N le ∧
    ∀ p : List N, (p ≠ [] ∧ p.Nodup ∧ p.IsChain (fun u v => adj u v ∧ le u v)) →
      p.length - 1 ≤ 2

private theorem twoOrientable_of_equiv {N M : Type} (e : N ≃ M) {a : N → N → Prop}
    {b : M → M → Prop} (h : ∀ u v, b u v ↔ a (e.symm u) (e.symm v)) :
    TwoOrientable N a → TwoOrientable M b := by
  rintro ⟨le, hlin, hp⟩
  refine ⟨fun x y => le (e.symm x) (e.symm y), ?_, ?_⟩
  · exact
      { refl := fun x => hlin.refl _
        trans := fun x y z hxy hyz => hlin.trans _ _ _ hxy hyz
        antisymm := fun x y hxy hyx => e.symm.injective (hlin.antisymm _ _ hxy hyx)
        total := fun x y => hlin.total _ _ }
  · rintro p ⟨hne, hnd, hch⟩
    have := hp (p.map e.symm) ⟨by simpa using hne, hnd.map e.symm.injective, ?_⟩
    · simpa using this
    · rw [List.isChain_map]
      refine hch.imp ?_
      intro u v huv
      exact ⟨(h u v).mp huv.1, huv.2⟩

/-- 2-orientability transports along a bijection of the nodes preserving adjacency. -/
theorem twoOrientable_congr {N M : Type} (e : N ≃ M) {a : N → N → Prop}
    {b : M → M → Prop} (h : ∀ u v, a u v ↔ b (e u) (e v)) :
    TwoOrientable N a ↔ TwoOrientable M b :=
  ⟨twoOrientable_of_equiv e fun u v => by simpa using (h (e.symm u) (e.symm v)).symm,
    twoOrientable_of_equiv e.symm fun u v => by simpa using h u v⟩

/-- The concrete yes-instances are the well-formed graphs that are 2-orientable. -/
theorem isYes_iff (G : Problem.Instance) :
    Problem.IsYes G ↔ Problem.WellFormed G ∧ TwoOrientable (Fin G.numNodes) (Problem.Adj G) :=
  Iff.rfl

/-! ### The problem -/

/-- A structure is a yes-instance when its graph (nodes, adjacency `NAdj`) is
2-orientable. -/
def HasTwoOrientation (A : Type) [L.Structure A] : Prop :=
  TwoOrientable (Node A) NAdj

/-- `HasTwoOrientation` is invariant under isomorphism. -/
theorem hasTwoOrientation_iso {A B : Type} [L.Structure A] [L.Structure B]
    (φ : A ≃[L] B) : HasTwoOrientation A ↔ HasTwoOrientation B := by
  refine twoOrientable_congr
    (Equiv.subtypeEquiv φ.toEquiv fun x => relMap_equiv₁ φ igNode x) ?_
  intro u v
  simp only [NAdj]
  refine and_congr (φ.injective.ne_iff.symm) ?_
  constructor
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨φ e, (relMap_equiv₁ φ igEdge e).mp he, (relMap_equiv₂ φ igInc e u.1).mp hu,
      (relMap_equiv₂ φ igInc e v.1).mp hv⟩
  · rintro ⟨e, he, hu, hv⟩
    obtain ⟨e, rfl⟩ := φ.toEquiv.surjective e
    exact ⟨e, (relMap_equiv₁ φ igEdge e).mpr he, (relMap_equiv₂ φ igInc e u.1).mpr hu,
      (relMap_equiv₂ φ igInc e v.1).mpr hv⟩

/-- 2-Orientability on incidence structures. -/
def problem : DecisionProblem L where
  Holds := fun A inst => @HasTwoOrientation A inst
  iso_invariant := fun φ => hasTwoOrientation_iso φ

/-! ### Well-formedness -/

/-- Well-formedness: no element is both a node and an edge element; every incidence
goes from an edge element to a node; every edge element is incident to exactly two
distinct nodes. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, ¬ (igNode(x) ∧ igEdge(x))) ⊓
  (fo% ∀ x y, igInc(x, y) → igEdge(x) ∧ igNode(y)) ⊓
  (fo% ∀ x, igEdge(x) →
    ∃ y z, ¬ (y ≐ z) ∧ igInc(x, y) ∧ igInc(x, z) ∧ ∀ w, igInc(x, w) → (w ≐ y ∨ w ≐ z))

/-- The semantic content of `wfSentence`. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, ¬ (IsNode x ∧ IsEdge x)) ∧
  (∀ x y : A, Inc x y → IsEdge x ∧ IsNode y) ∧
  (∀ x : A, IsEdge x →
    ∃ y z : A, y ≠ z ∧ Inc x y ∧ Inc x z ∧ ∀ w : A, Inc x w → w = y ∨ w = z)

/-- `wfSentence` says what `WF` says. -/
theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_inf, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, IsNode, IsEdge, Inc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun x => h1 ![x], fun x y => h2 ![x, y], fun x hx => ?_⟩
    obtain ⟨i, hne, hy, hz, hw⟩ := h3 ![x] hx
    exact ⟨i 0, i 1, hne, hy, hz, fun w hw' => hw ![w] hw'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1)⟩, fun i hi => ?_⟩
    obtain ⟨y, z, hne, hy, hz, hw⟩ := h3 (i 0) hi
    exact ⟨![y, z], hne, hy, hz, fun j hj => hw (j 0) hj⟩

/-- Well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-! ### The encoding -/

/-- The number of padding elements of an instance: the binary lengths of the two
endpoints of every listed edge, summed. -/
def padCount (G : Problem.Instance) : ℕ :=
  (G.edges.map (fun e => Nat.size e.1 + Nat.size e.2)).sum

/-- The universe of an encoded instance: the nodes `Fin numNodes`, one element per
position of the edge list, and `padCount G` padding elements. -/
abbrev Univ (G : Problem.Instance) : Type :=
  Fin G.numNodes ⊕ Fin G.edges.length ⊕ Fin (padCount G)

/-- The encoder: `node` holds of the node elements, `edge` of the edge elements, and
`inc` relates the element of the `k`-th listed edge `(a, b)` to the node elements
`a` and `b` (when these are below `numNodes`). Padding elements are in no relation. -/
def encRel (G : Problem.Instance) {n : ℕ} (R : L.Relations n) : (Fin n → Univ G) → Bool :=
  match n, R with
  | _, .node => fun x =>
    match x 0 with
    | .inl _ => true
    | _ => false
  | _, .edge => fun x =>
    match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .inc => fun x =>
    match x 0, x 1 with
    | .inr (.inl k), .inl v => (G.edges.get k).1 == v.val || (G.edges.get k).2 == v.val
    | _, _ => false

private theorem sum_map_size (l : List (ℕ × ℕ)) :
    (l.map (fun e => 1 + Nat.size e.1 + Nat.size e.2)).sum =
      l.length + (l.map (fun e => Nat.size e.1 + Nat.size e.2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- The universe of an encoded instance has exactly `Problem.size` elements. -/
theorem card_univ (G : Problem.Instance) : Nat.card (Univ G) = Problem.size G := by
  change Nat.card (Fin G.numNodes ⊕ Fin G.edges.length ⊕ Fin (padCount G)) = _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin, Problem.size,
    sum_map_size, padCount]

/-- The encoding of instances by incidence structures. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun G {n} R => encRel G R
  card_le := ⟨1, 1, fun G => by rw [card_univ, pow_one]; omega⟩
  le_card := ⟨1, 1, fun G => by rw [card_univ, pow_one]; omega⟩

/-- The declared size is `Problem.size`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Faithfulness -/

section Faithful

variable (G : Problem.Instance)

/-- The structure of an encoded instance, on `Univ G`. -/
@[instance_reducible] private def univStr : L.Structure (Univ G) := encoding.str G

attribute [local instance] univStr

private theorem enc_isNode (x : Univ G) : IsNode x ↔ ∃ v, x = .inl v := by
  change encRel G igNode ![x] = true ↔ _
  rcases x with v | k | p <;> simp [encRel]

private theorem enc_isEdge (x : Univ G) : IsEdge x ↔ ∃ k, x = .inr (.inl k) := by
  change encRel G igEdge ![x] = true ↔ _
  rcases x with v | k | p <;> simp [encRel]

private theorem enc_inc (x y : Univ G) :
    Inc x y ↔ ∃ k v, x = .inr (.inl k) ∧ y = .inl v ∧
      ((G.edges.get k).1 = v.val ∨ (G.edges.get k).2 = v.val) := by
  change encRel G igInc ![x, y] = true ↔ _
  rcases x with u | k | p <;> rcases y with v | l | q <;> simp [encRel]

private theorem enc_wf (hG : Problem.WellFormed G) : WF (Univ G) := by
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x hx => ?_⟩
  · rw [enc_isNode, enc_isEdge]
    rintro ⟨⟨v, rfl⟩, ⟨k, hk⟩⟩
    cases hk
  · obtain ⟨k, v, rfl, rfl, -⟩ := (enc_inc G x y).mp hxy
    exact ⟨(enc_isEdge G _).mpr ⟨k, rfl⟩, (enc_isNode G _).mpr ⟨v, rfl⟩⟩
  · obtain ⟨k, rfl⟩ := (enc_isEdge G x).mp hx
    obtain ⟨h1, h2, h3⟩ := hG _ (List.get_mem G.edges k)
    refine ⟨.inl ⟨_, h1⟩, .inl ⟨_, h2⟩, fun h => h3 (by simpa using h), ?_, ?_, fun w hw => ?_⟩
    · exact (enc_inc G _ _).mpr ⟨k, _, rfl, rfl, Or.inl rfl⟩
    · exact (enc_inc G _ _).mpr ⟨k, _, rfl, rfl, Or.inr rfl⟩
    · obtain ⟨k', v, hk, rfl, hv⟩ := (enc_inc G _ w).mp hw
      cases hk
      rcases hv with hv | hv
      · left; simp [Fin.ext_iff, ← hv]
      · right; simp [Fin.ext_iff, ← hv]

private theorem enc_not_wf (hG : ¬ Problem.WellFormed G) : ¬ WF (Univ G) := by
  rintro ⟨-, -, h3⟩
  apply hG
  intro e he
  obtain ⟨k, rfl⟩ := List.get_of_mem he
  obtain ⟨y, z, hyz, hy, hz, -⟩ := h3 (.inr (.inl k)) ((enc_isEdge G _).mpr ⟨k, rfl⟩)
  obtain ⟨k₁, a, hk₁, rfl, ha⟩ := (enc_inc G _ _).mp hy
  obtain ⟨k₂, b, hk₂, rfl, hb⟩ := (enc_inc G _ _).mp hz
  cases hk₁
  cases hk₂
  have hab : a.val ≠ b.val := fun h => hyz (by rw [Fin.ext h])
  have := a.isLt
  have := b.isLt
  omega

/-- The node elements of an encoded instance are the nodes of the graph. -/
private noncomputable def encNodeEquiv : Fin G.numNodes ≃ Node (Univ G) :=
  Equiv.ofBijective (fun v => ⟨.inl v, (enc_isNode G _).mpr ⟨v, rfl⟩⟩)
    ⟨fun u v h => by simpa using congrArg Subtype.val h, fun x => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨v, rfl⟩ := (enc_isNode G x).mp hx
      exact ⟨v, rfl⟩⟩

private theorem enc_adj (hG : Problem.WellFormed G) (u v : Fin G.numNodes) :
    Problem.Adj G u v ↔ NAdj (encNodeEquiv G u) (encNodeEquiv G v) := by
  change _ ↔ (Sum.inl u : Univ G) ≠ Sum.inl v ∧
    ∃ e : Univ G, IsEdge e ∧ Inc e (Sum.inl u) ∧ Inc e (Sum.inl v)
  simp only [ne_eq, Sum.inl.injEq]
  constructor
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      rcases h with h | h <;> exact (hG _ h).2.2 rfl
    refine ⟨hne, ?_⟩
    rcases h with h | h
    · obtain ⟨k, hk⟩ := List.get_of_mem h
      refine ⟨.inr (.inl k), (enc_isEdge G _).mpr ⟨k, rfl⟩,
        (enc_inc G _ _).mpr ⟨k, u, rfl, rfl, Or.inl (by rw [hk])⟩,
        (enc_inc G _ _).mpr ⟨k, v, rfl, rfl, Or.inr (by rw [hk])⟩⟩
    · obtain ⟨k, hk⟩ := List.get_of_mem h
      refine ⟨.inr (.inl k), (enc_isEdge G _).mpr ⟨k, rfl⟩,
        (enc_inc G _ _).mpr ⟨k, u, rfl, rfl, Or.inr (by rw [hk])⟩,
        (enc_inc G _ _).mpr ⟨k, v, rfl, rfl, Or.inl (by rw [hk])⟩⟩
  · rintro ⟨hne, e, -, hu, hv⟩
    obtain ⟨k, u', hk, hu', hu⟩ := (enc_inc G _ _).mp hu
    obtain ⟨k', v', hk', hv', hv⟩ := (enc_inc G _ _).mp hv
    subst hk
    cases hk'
    cases hu'
    cases hv'
    have huv : u.val ≠ v.val := fun h => hne (Fin.ext h)
    unfold Problem.Adj
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.symm.trans hv) huv
    · left
      rw [← hu, ← hv]
      exact List.get_mem _ _
    · right
      rw [← hu, ← hv]
      exact List.get_mem _ _
    · exact absurd (hu.symm.trans hv) huv

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding
is well-formed and 2-orientable. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro G
  change Problem.IsYes G ↔ (Univ G ⊨ wfSentence) ∧ HasTwoOrientation (Univ G)
  rw [realize_wfSentence, isYes_iff]
  by_cases hG : Problem.WellFormed G
  · rw [HasTwoOrientation, ← twoOrientable_congr (encNodeEquiv G) (enc_adj G hG)]
    exact ⟨fun h => ⟨enc_wf G hG, h.2⟩, fun h => ⟨hG, h.2⟩⟩
  · exact ⟨fun h => absurd h.1 hG, fun h => absurd h.1 (enc_not_wf G hG)⟩

end Faithful

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The node elements of a presented structure. -/
def nodeSet : Finset (Fin S.card) :=
  Finset.univ.filter fun x => S.relBool igNode ![x]

/-- The `a`-th node element of a presented structure, in increasing order. -/
def decNode (a : Fin (nodeSet S).card) : Fin S.card :=
  (nodeSet S).orderEmbOfFin rfl a

/-- Adjacency of the `a`-th and the `b`-th node elements: they are distinct and some
edge element is incident to both. -/
def decAdj (a b : Fin (nodeSet S).card) : Bool :=
  decide (a ≠ b ∧ ∃ x : Fin S.card, S.relBool igEdge ![x] = true ∧
    S.relBool igInc ![x, decNode S a] = true ∧ S.relBool igInc ![x, decNode S b] = true)

/-- The edge list of the decoded graph: every pair `(a, b)` of adjacent node indices. -/
def decEdges : List (ℕ × ℕ) :=
  (List.finRange (nodeSet S).card).flatMap fun a =>
    ((List.finRange (nodeSet S).card).filter fun b => decAdj S a b).map fun b => (a.val, b.val)

/-- The decoder: the nodes are the node elements, numbered in increasing order, and
the edges are read off through `decAdj`. -/
def decode : Option Problem.Instance :=
  some ⟨(nodeSet S).card, decEdges S⟩

private theorem mem_nodeSet (x : Fin S.card) : x ∈ nodeSet S ↔ IsNode x := by
  simp [nodeSet, IsNode, FinPresentation.relMap_iff]

private theorem mem_decEdges (p : ℕ × ℕ) :
    p ∈ decEdges S ↔ ∃ a b, decAdj S a b = true ∧ p = (a.val, b.val) := by
  simp only [decEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, hb, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, hb, rfl⟩

private theorem decAdj_iff (a b : Fin (nodeSet S).card) :
    decAdj S a b = true ↔ a ≠ b ∧ ∃ x : Fin S.card, IsEdge x ∧ Inc x (decNode S a) ∧
      Inc x (decNode S b) := by
  simp [decAdj, IsEdge, Inc, FinPresentation.relMap_iff]

/-- The node elements of a presented structure, numbered in increasing order. -/
private noncomputable def decNodeEquiv : Fin (nodeSet S).card ≃ Node (Fin S.card) :=
  ((nodeSet S).orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (mem_nodeSet S))

private theorem decNodeEquiv_val (a : Fin (nodeSet S).card) :
    (decNodeEquiv S a).1 = decNode S a := by
  change (((nodeSet S).orderIsoOfFin rfl a : Fin S.card)) = _
  rw [Finset.coe_orderIsoOfFin_apply]
  rfl

/-- A decoded graph is a yes-instance exactly when the presented structure is
2-orientable. -/
theorem decode_sound (G : Problem.Instance) (hG : G ∈ decode S) :
    Problem.IsYes G ↔ problem (Fin S.card) := by
  rw [Option.mem_def, decode, Option.some.injEq] at hG
  subst hG
  change _ ↔ HasTwoOrientation (Fin S.card)
  have hwf : Problem.WellFormed ⟨(nodeSet S).card, decEdges S⟩ := by
    intro p hp
    obtain ⟨a, b, hab, rfl⟩ := (mem_decEdges S p).mp hp
    exact ⟨a.isLt, b.isLt, fun h => ((decAdj_iff S a b).mp hab).1 (Fin.ext h)⟩
  have hmem : ∀ a b : Fin (nodeSet S).card,
      ((a : ℕ), (b : ℕ)) ∈ decEdges S ↔ decAdj S a b = true := by
    intro a b
    rw [mem_decEdges]
    constructor
    · rintro ⟨a', b', h, he⟩
      simp only [Prod.mk.injEq] at he
      rwa [Fin.ext he.1, Fin.ext he.2]
    · intro h
      exact ⟨a, b, h, rfl⟩
  rw [isYes_iff, and_iff_right hwf, HasTwoOrientation]
  refine twoOrientable_congr (decNodeEquiv S) fun a b => ?_
  change (((a : ℕ), (b : ℕ)) ∈ decEdges S ∨ ((b : ℕ), (a : ℕ)) ∈ decEdges S) ↔ _
  rw [hmem, hmem, decAdj_iff, decAdj_iff, NAdj, decNodeEquiv_val, decNodeEquiv_val]
  have hinj : decNode S a ≠ decNode S b ↔ a ≠ b :=
    ((nodeSet S).orderEmbOfFin rfl).injective.ne_iff
  rw [hinj]
  constructor
  · rintro (⟨hne, x, he, ha, hb⟩ | ⟨hne, x, he, hb, ha⟩)
    · exact ⟨hne, x, he, ha, hb⟩
    · exact ⟨Ne.symm hne, x, he, ha, hb⟩
  · intro h
    exact Or.inl h

/-- The decoder returns an instance on every presented structure. -/
theorem decode_total (_hpos : 0 < S.card) (_hW : wellFormed (Fin S.card)) :
    (decode S).isSome :=
  rfl

end Decoder

/-- The decoding of presented structures into graphs. Every presented structure
decodes. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Proposition 11 of the paper: 2-Orientability is NP-hard, on well-formed incidence
structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
