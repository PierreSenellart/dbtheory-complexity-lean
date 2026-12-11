import Problem
import DescriptiveComplexity

/-!
# Non-zeroness of FNNs in `K(1, 1)`, on finite structures

The statement of Theorem 6.2 of the paper (“it is NP-hard to decide if an FNN
`N ∈ K(1, 1)` computes a non-zero function”) over the library's finite
structures.

* `Spec.L` is the vocabulary of encoded networks: three sorts (nodes, edges,
  bit positions), the endpoints of every edge, a linear order on the bit
  positions, and the binary digits of the rational weight carried by every node
  (its bias) and every edge (its weight).
* `Spec.problem` is the semantics on structures: the graph is acyclic and the
  network computes a non-zero function.
* `Spec.wfSentence` is the first-order well-formedness condition, and
  `Spec.wellFormed` the decision problem it defines.
* `Spec.encoding` encodes a `Problem.Instance`, `Spec.faithful` proves that the
  encoding is faithful for `Spec.wellFormed ⊓ Spec.problem`, and
  `Spec.decoding` is the computable decoding of well-formed structures.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FirstOrder.Language

/-- The relational vocabulary of encoded FNNs. -/
fo_language fnn with fn where
  /-- `node x`: `x` is a node of the network. -/
  node : 1
  /-- `edge x`: `x` is an edge of the network. -/
  edge : 1
  /-- `pos x`: `x` is a bit position. -/
  pos : 1
  /-- `src e u`: the edge `e` starts at the node `u`. -/
  src : 2
  /-- `tgt e v`: the edge `e` ends at the node `v`. -/
  tgt : 2
  /-- `le p q`: the bit position `p` is at most the bit position `q`. -/
  le : 2
  /-- `neg x`: the numerator of the weight carried by `x` (the bias of a node,
  the weight of an edge) is negative. -/
  neg : 1
  /-- `num x p`: bit `p` of the absolute value of the numerator of the weight
  carried by `x` is `1`. -/
  num : 2
  /-- `den x p`: bit `p` of the denominator of the weight carried by `x` is
  `1`. -/
  den : 2

end FirstOrder.Language

namespace Spec

/-- The vocabulary of encoded FNNs (`FirstOrder.Language.fnn`). -/
abbrev L : Language := Language.fnn

fo_predicates Language.fnn fn

/-! ### The semantics on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- The absolute value of the numerator of the weight carried by `x`, read in
binary from the bit positions. -/
noncomputable def numVal (x : A) : ℕ := binNum FNLe FNPos (FNNum x)

/-- The denominator of the weight carried by `x`, read in binary from the bit
positions. -/
noncomputable def denVal (x : A) : ℕ := binNum FNLe FNPos (FNDen x)

open Classical in
/-- The weight carried by `x` (the bias of a node, the weight of an edge), as a
`Problem.Weight`: signed numerator and denominator. -/
noncomputable def weightOf (x : A) : Problem.Weight :=
  ⟨if FNNeg x then -(numVal x : ℤ) else (numVal x : ℤ), denVal x⟩

/-- The weight carried by `x`, as a real number. -/
noncomputable def weightVal (x : A) : ℝ := (weightOf x).toReal

/-- `u` has no incoming edge: it is an input node. -/
def IsInput (u : A) : Prop := ∀ e, ¬ FNTgt e u

/-- `u` has no outgoing edge: it is an output node. -/
def IsOutput (u : A) : Prop := ∀ e, ¬ FNSrc e u

/-- The edge relation of the underlying graph. -/
def Adj (u v : A) : Prop := ∃ e, FNEdge e ∧ FNSrc e u ∧ FNTgt e v

/-- The pre-activation of `u` under the valuation `g`: the bias of `u` plus the
sum, over the edges `e` from `v` to `u`, of the weight of `e` times `g v`. -/
noncomputable def preact (g : A → ℝ) (u : A) : ℝ :=
  weightVal u + ∑ᶠ q ∈ {q : A × A | FNEdge q.1 ∧ FNSrc q.1 q.2 ∧ FNTgt q.1 u},
    weightVal q.1 * g q.2

/-- `g` is the valuation of the nodes on input `x`: the input node gets `x`,
an output node its pre-activation, a hidden node the `ReLU` of its
pre-activation. -/
def IsEvaluation (x : ℝ) (g : A → ℝ) : Prop :=
  ∀ u, FNNode u →
    (IsInput u → g u = x) ∧
    (¬ IsInput u → IsOutput u → g u = preact g u) ∧
    (¬ IsInput u → ¬ IsOutput u → g u = max 0 (preact g u))

variable (A) in
/-- The network computes a non-zero function: on some real input, the value of
the output node is non-zero. -/
def ComputesNonZero : Prop :=
  ∃ x : ℝ, ∃ g : A → ℝ, IsEvaluation x g ∧ ∀ t, FNNode t → IsOutput t → g t ≠ 0

variable (A) in
/-- The graph is acyclic. -/
def Acyclic : Prop := ∀ u : A, ¬ Relation.TransGen Adj u u

variable (A) in
/-- The yes-instances: acyclic networks computing a non-zero function. -/
def Holds : Prop := Acyclic A ∧ ComputesNonZero A

end Semantics

/-! ### Isomorphism invariance -/

section Invariance

variable {A B : Type} [L.Structure A] [L.Structure B] (φ : A ≃[L] B)

include φ in
private theorem rel1 (R : L.Relations 1) (a : A) : RelMap R ![φ a] ↔ RelMap R ![a] := by
  have h := φ.map_rel R ![a]
  have hc : (φ ∘ ![a]) = ![φ a] := by
    funext i; fin_cases i; rfl
  rw [hc] at h
  exact h

include φ in
private theorem rel2 (R : L.Relations 2) (a b : A) :
    RelMap R ![φ a, φ b] ↔ RelMap R ![a, b] := by
  have h := φ.map_rel R ![a, b]
  have hc : (φ ∘ ![a, b]) = ![φ a, φ b] := by
    funext i; fin_cases i <;> rfl
  rw [hc] at h
  exact h

private theorem node_map (a : A) : FNNode (φ a) ↔ FNNode a := rel1 φ _ a
private theorem edge_map (a : A) : FNEdge (φ a) ↔ FNEdge a := rel1 φ _ a
private theorem pos_map (a : A) : FNPos (φ a) ↔ FNPos a := rel1 φ _ a
private theorem neg_map (a : A) : FNNeg (φ a) ↔ FNNeg a := rel1 φ _ a
private theorem src_map (a b : A) : FNSrc (φ a) (φ b) ↔ FNSrc a b := rel2 φ _ a b
private theorem tgt_map (a b : A) : FNTgt (φ a) (φ b) ↔ FNTgt a b := rel2 φ _ a b
private theorem le_map (a b : A) : FNLe (φ a) (φ b) ↔ FNLe a b := rel2 φ _ a b
private theorem num_map (a b : A) : FNNum (φ a) (φ b) ↔ FNNum a b := rel2 φ _ a b
private theorem den_map (a b : A) : FNDen (φ a) (φ b) ↔ FNDen a b := rel2 φ _ a b

private theorem weightOf_map (x : A) : weightOf (φ x) = weightOf x := by
  have hn : numVal (φ x) = numVal x :=
    (binNum_equiv φ.toEquiv (fun a b => (le_map φ a b).symm) (fun a => (pos_map φ a).symm)
      (fun a => (num_map φ x a).symm)).symm
  have hd : denVal (φ x) = denVal x :=
    (binNum_equiv φ.toEquiv (fun a b => (le_map φ a b).symm) (fun a => (pos_map φ a).symm)
      (fun a => (den_map φ x a).symm)).symm
  simp only [weightOf, hn, hd]
  congr 1
  by_cases h : FNNeg x
  · simp [h, (neg_map φ x).mpr h]
  · simp [h, mt (neg_map φ x).mp h]

private theorem weightVal_map (x : A) : weightVal (φ x) = weightVal x := by
  simp only [weightVal, weightOf_map]

private theorem isInput_map (u : A) : IsInput (φ u) ↔ IsInput u := by
  constructor
  · intro h e he
    exact h (φ e) ((tgt_map φ e u).mpr he)
  · intro h e he
    have : FNTgt (φ (φ.symm e)) (φ u) := by simpa using he
    exact h _ ((tgt_map φ _ u).mp this)

private theorem isOutput_map (u : A) : IsOutput (φ u) ↔ IsOutput u := by
  constructor
  · intro h e he
    exact h (φ e) ((src_map φ e u).mpr he)
  · intro h e he
    have : FNSrc (φ (φ.symm e)) (φ u) := by simpa using he
    exact h _ ((src_map φ _ u).mp this)

private theorem adj_map (u v : A) : Adj u v → Adj (φ u) (φ v) := by
  rintro ⟨e, he, hs, ht⟩
  exact ⟨φ e, (edge_map φ e).mpr he, (src_map φ e u).mpr hs, (tgt_map φ e v).mpr ht⟩

private theorem preact_map (g : B → ℝ) (u : A) :
    preact g (φ u) = preact (g ∘ φ) u := by
  unfold preact
  rw [weightVal_map]
  congr 1
  symm
  refine finsum_mem_eq_of_bijOn (Prod.map φ φ) ?_ fun q _ => ?_
  · refine ⟨fun q hq => ?_, fun q _ q' _ h => ?_, fun q hq => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hq
      exact ⟨(edge_map φ _).mpr h1, (src_map φ _ _).mpr h2, (tgt_map φ _ _).mpr h3⟩
    · simp only [Prod.map, Prod.mk.injEq] at h
      exact Prod.ext (φ.injective h.1) (φ.injective h.2)
    · obtain ⟨h1, h2, h3⟩ := hq
      refine ⟨(φ.symm q.1, φ.symm q.2), ?_, by simp⟩
      refine ⟨(edge_map φ _).mp (by simpa using h1), (src_map φ _ _).mp (by simpa using h2),
        (tgt_map φ _ _).mp (by simpa using h3)⟩
  · simp [weightVal_map]

include φ in
private theorem holds_of_equiv : Holds A → Holds B := by
  rintro ⟨hac, x, g, hg, hout⟩
  refine ⟨fun u hu => ?_, x, g ∘ φ.symm, fun u hu => ?_, fun t ht hto => ?_⟩
  · refine hac (φ.symm u) ?_
    exact hu.lift (fun b => φ.symm b) (fun a b hab => adj_map φ.symm a b hab)
  · obtain ⟨u, rfl⟩ := φ.surjective u
    have hu' := (node_map φ u).mp hu
    obtain ⟨h1, h2, h3⟩ := hg u hu'
    have hpre : preact (g ∘ φ.symm) (φ u) = preact g u := by
      rw [preact_map]
      congr 1
      funext a
      simp
    simp only [Function.comp_apply, hpre, isInput_map, isOutput_map]
    rw [φ.symm_apply_apply]
    exact ⟨h1, h2, h3⟩
  · obtain ⟨t, rfl⟩ := φ.surjective t
    simpa using hout t ((node_map φ t).mp ht) ((isOutput_map φ t).mp hto)

end Invariance

/-- **The problem on structures**: the graph is acyclic and the network
computes a non-zero function. Acyclicity is not first-order, so it is part of
the problem rather than of the well-formedness sentence. -/
def problem : DecisionProblem L where
  Holds A _ := Holds A
  iso_invariant φ := ⟨holds_of_equiv φ, holds_of_equiv φ.symm⟩

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [L.Structure A]

/-- The shape of an encoded network: every element is exactly one of a node, an
edge and a bit position; `le` is a linear order on the bit positions; every
relation only relates elements of the expected sorts. -/
def Shape : Prop :=
  (∀ x : A, (FNNode x ∨ FNEdge x ∨ FNPos x) ∧ ¬ (FNNode x ∧ FNEdge x) ∧
    ¬ (FNNode x ∧ FNPos x) ∧ ¬ (FNEdge x ∧ FNPos x)) ∧
  (∀ x y : A, FNLe x y → FNPos x ∧ FNPos y) ∧
  (∀ x : A, FNPos x → FNLe x x) ∧
  (∀ x y z : A, FNLe x y → FNLe y z → FNLe x z) ∧
  (∀ x y : A, FNLe x y → FNLe y x → x = y) ∧
  (∀ x y : A, FNPos x → FNPos y → FNLe x y ∨ FNLe y x) ∧
  (∀ e u : A, FNSrc e u → FNEdge e ∧ FNNode u) ∧
  (∀ e u : A, FNTgt e u → FNEdge e ∧ FNNode u) ∧
  (∀ x : A, FNNeg x → FNNode x ∨ FNEdge x) ∧
  (∀ x p : A, FNNum x p → (FNNode x ∨ FNEdge x) ∧ FNPos p) ∧
  (∀ x p : A, FNDen x p → (FNNode x ∨ FNEdge x) ∧ FNPos p)

/-- The first-order conditions of an FNN in `K(1, 1)`: every edge has exactly
one source node and exactly one target node; every denominator is non-zero
(has a bit set); no two edges join the same ordered pair of nodes; there is
exactly one input node (no incoming edge) and exactly one output node (no
outgoing edge); no node is both an input and an output. -/
def NetOK : Prop :=
  (∀ e : A, FNEdge e → ∃ u, FNSrc e u ∧ ∀ v, FNSrc e v → v = u) ∧
  (∀ e : A, FNEdge e → ∃ u, FNTgt e u ∧ ∀ v, FNTgt e v → v = u) ∧
  (∀ x : A, FNNode x ∨ FNEdge x → ∃ p, FNDen x p) ∧
  (∀ e e' u v : A, FNSrc e u → FNTgt e v → FNSrc e' u → FNTgt e' v → e = e') ∧
  (∃ s : A, (FNNode s ∧ ∀ e, ¬ FNTgt e s) ∧
    ∀ s', (FNNode s' ∧ ∀ e, ¬ FNTgt e s') → s' = s) ∧
  (∃ t : A, (FNNode t ∧ ∀ e, ¬ FNSrc e t) ∧
    ∀ t', (FNNode t' ∧ ∀ e, ¬ FNSrc e t') → t' = t) ∧
  (∀ u : A, FNNode u → ¬ ((∀ e, ¬ FNTgt e u) ∧ ∀ e, ¬ FNSrc e u))

/-- Well-formedness, read as a Lean proposition: `Shape` and `NetOK`. -/
def WFProp : Prop := Shape A ∧ NetOK A

end WellFormed

/-- The shape conditions `Shape`, as a first-order sentence. -/
noncomputable def shapeSentence : L.Sentence :=
  fo% (∀ x, (fnNode(x) ∨ fnEdge(x) ∨ fnPos(x)) ∧ ¬ (fnNode(x) ∧ fnEdge(x)) ∧
      ¬ (fnNode(x) ∧ fnPos(x)) ∧ ¬ (fnEdge(x) ∧ fnPos(x))) ∧
    (∀ x, ∀ y, fnLe(x, y) → fnPos(x) ∧ fnPos(y)) ∧
    (∀ x, fnPos(x) → fnLe(x, x)) ∧
    (∀ x, ∀ y, ∀ z, fnLe(x, y) → fnLe(y, z) → fnLe(x, z)) ∧
    (∀ x, ∀ y, fnLe(x, y) → fnLe(y, x) → x ≐ y) ∧
    (∀ x, ∀ y, fnPos(x) → fnPos(y) → fnLe(x, y) ∨ fnLe(y, x)) ∧
    (∀ e, ∀ u, fnSrc(e, u) → fnEdge(e) ∧ fnNode(u)) ∧
    (∀ e, ∀ u, fnTgt(e, u) → fnEdge(e) ∧ fnNode(u)) ∧
    (∀ x, fnNeg(x) → fnNode(x) ∨ fnEdge(x)) ∧
    (∀ x, ∀ p, fnNum(x, p) → (fnNode(x) ∨ fnEdge(x)) ∧ fnPos(p)) ∧
    (∀ x, ∀ p, fnDen(x, p) → (fnNode(x) ∨ fnEdge(x)) ∧ fnPos(p))

/-- The network conditions `NetOK`, as a first-order sentence. -/
noncomputable def netSentence : L.Sentence :=
  fo% (∀ e, fnEdge(e) → ∃ u, fnSrc(e, u) ∧ ∀ v, fnSrc(e, v) → v ≐ u) ∧
    (∀ e, fnEdge(e) → ∃ u, fnTgt(e, u) ∧ ∀ v, fnTgt(e, v) → v ≐ u) ∧
    (∀ x, fnNode(x) ∨ fnEdge(x) → ∃ p, fnDen(x, p)) ∧
    (∀ e, ∀ f, ∀ u, ∀ v, fnSrc(e, u) → fnTgt(e, v) → fnSrc(f, u) → fnTgt(f, v) → e ≐ f) ∧
    (∃ s, (fnNode(s) ∧ ∀ e, ¬ fnTgt(e, s)) ∧
      ∀ r, (fnNode(r) ∧ ∀ e, ¬ fnTgt(e, r)) → r ≐ s) ∧
    (∃ t, (fnNode(t) ∧ ∀ e, ¬ fnSrc(e, t)) ∧
      ∀ r, (fnNode(r) ∧ ∀ e, ¬ fnSrc(e, r)) → r ≐ t) ∧
    (∀ u, fnNode(u) → ¬ ((∀ e, ¬ fnTgt(e, u)) ∧ ∀ e, ¬ fnSrc(e, u)))

/-- **The well-formedness sentence**: the shape of an encoded network and the
first-order conditions of an FNN in `K(1, 1)`. -/
noncomputable def wfSentence : L.Sentence := shapeSentence ⊓ netSentence

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, shapeSentence, netSentence, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]
  rfl

/-! ### A correspondence between an instance and a structure

`Corr N A` matches the nodes and the edges of the instance `N` with the node and
edge elements of the structure `A`, the endpoints and the weights agreeing. An
instance and its encoding are matched by `encCorr`, a well-formed presentation
and its decoding by `decCorr`. -/

/-- Every edge of the instance joins two existing nodes. -/
def InRange (N : Problem.Instance) : Prop :=
  ∀ j : Fin N.edges.length,
    (N.edges.get j).src < N.bias.length ∧ (N.edges.get j).tgt < N.bias.length

/-- A correspondence between the instance `N` and the structure `A`: the nodes
and edges of `N` are matched bijectively with the node and edge elements of `A`,
with the same endpoints and the same weights. -/
structure Corr (N : Problem.Instance) (A : Type) [L.Structure A] where
  /-- The node element matched with each node. -/
  node : Fin N.bias.length → A
  /-- The edge element matched with each list entry of `N.edges`. -/
  edge : Fin N.edges.length → A
  /-- Distinct nodes are matched with distinct elements. -/
  node_inj : Function.Injective node
  /-- Distinct edge entries are matched with distinct elements. -/
  edge_inj : Function.Injective edge
  /-- The node elements are exactly the matched ones. -/
  node_iff : ∀ a : A, FNNode a ↔ ∃ k, node k = a
  /-- The edge elements are exactly the matched ones. -/
  edge_iff : ∀ a : A, FNEdge a ↔ ∃ j, edge j = a
  /-- The source of an edge element is the node matched with the source index
  of the edge, if that index is a node. -/
  src_iff : ∀ j (a : A), FNSrc (edge j) a ↔ ∃ k, node k = a ∧ (k : ℕ) = (N.edges.get j).src
  /-- The target of an edge element is the node matched with the target index
  of the edge, if that index is a node. -/
  tgt_iff : ∀ j (a : A), FNTgt (edge j) a ↔ ∃ k, node k = a ∧ (k : ℕ) = (N.edges.get j).tgt
  /-- Only edge elements have a source. -/
  src_edge : ∀ e a : A, FNSrc e a → FNEdge e
  /-- Only edge elements have a target. -/
  tgt_edge : ∀ e a : A, FNTgt e a → FNEdge e
  /-- A node element carries the bias of its node. -/
  bias_eq : ∀ k, weightOf (node k) = N.bias.get k
  /-- An edge element carries the weight of its edge. -/
  weight_eq : ∀ j, weightOf (edge j) = (N.edges.get j).weight

private theorem forall_mem_iff_get {α : Type} {l : List α} {p : α → Prop} :
    (∀ x ∈ l, p x) ↔ ∀ k : Fin l.length, p (l.get k) := by
  constructor
  · intro h k
    exact h _ (List.mem_iff_get.mpr ⟨k, rfl⟩)
  · intro h x hx
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hx
    exact h k

private theorem sum_filter_map {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

/-- On a finite structure whose denominator bits sit on positions, a
denominator is non-zero exactly when one of its bits is set. -/
private theorem den_ne_zero_iff {A : Type} [L.Structure A] [Finite A]
    (hden : ∀ x p : A, FNDen x p → FNPos p) (x : A) :
    (weightOf x).den ≠ 0 ↔ ∃ p, FNDen x p := by
  change binNum FNLe FNPos (FNDen x) ≠ 0 ↔ _
  have hfin : {p : A | FNPos p ∧ FNDen x p}.Finite := Set.toFinite _
  unfold binNum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Ne, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h fun p hp => absurd ((Set.Finite.mem_toFinset hfin).mp hp).2 (hn p)
  · rintro ⟨p, hp⟩ h
    have := h p ((Set.Finite.mem_toFinset hfin).mpr ⟨hden x p hp, hp⟩)
    exact absurd this (pow_ne_zero _ two_ne_zero)

/-- The source node of an edge, for an instance whose edges are in range. -/
def srcF {N : Problem.Instance} (hr : InRange N) (j : Fin N.edges.length) :
    Fin N.bias.length := ⟨_, (hr j).1⟩

/-- The target node of an edge, for an instance whose edges are in range. -/
def tgtF {N : Problem.Instance} (hr : InRange N) (j : Fin N.edges.length) :
    Fin N.bias.length := ⟨_, (hr j).2⟩

theorem nadj_iff {N : Problem.Instance} (u v : ℕ) :
    N.Adj u v ↔ ∃ j : Fin N.edges.length, (N.edges.get j).src = u ∧ (N.edges.get j).tgt = v := by
  constructor
  · rintro ⟨e, he, hs, ht⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    exact ⟨j, hs, ht⟩
  · rintro ⟨j, hs, ht⟩
    exact ⟨_, List.mem_iff_get.mpr ⟨j, rfl⟩, hs, ht⟩

namespace Corr

variable {N : Problem.Instance} {A : Type} [L.Structure A] (c : Corr N A)
include c

theorem node_node (k : Fin N.bias.length) : FNNode (c.node k) := (c.node_iff _).mpr ⟨k, rfl⟩

theorem edge_edge (j : Fin N.edges.length) : FNEdge (c.edge j) := (c.edge_iff _).mpr ⟨j, rfl⟩

theorem src_node {j : Fin N.edges.length} {k : Fin N.bias.length} :
    FNSrc (c.edge j) (c.node k) ↔ (k : ℕ) = (N.edges.get j).src := by
  rw [c.src_iff]
  constructor
  · rintro ⟨k', hk', h⟩
    rw [c.node_inj hk'] at h
    exact h
  · intro h
    exact ⟨k, rfl, h⟩

theorem tgt_node {j : Fin N.edges.length} {k : Fin N.bias.length} :
    FNTgt (c.edge j) (c.node k) ↔ (k : ℕ) = (N.edges.get j).tgt := by
  rw [c.tgt_iff]
  constructor
  · rintro ⟨k', hk', h⟩
    rw [c.node_inj hk'] at h
    exact h
  · intro h
    exact ⟨k, rfl, h⟩

theorem isInput_iff (k : Fin N.bias.length) : IsInput (c.node k) ↔ N.IsSource k := by
  unfold IsInput Problem.Instance.IsSource
  constructor
  · intro h e he heq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    exact h (c.edge j) (c.tgt_node.mpr heq.symm)
  · intro h e he
    obtain ⟨j, rfl⟩ := (c.edge_iff e).mp (c.tgt_edge e _ he)
    exact h _ (List.mem_iff_get.mpr ⟨j, rfl⟩) (c.tgt_node.mp he).symm

theorem isOutput_iff (k : Fin N.bias.length) : IsOutput (c.node k) ↔ N.IsSink k := by
  unfold IsOutput Problem.Instance.IsSink
  constructor
  · intro h e he heq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    exact h (c.edge j) (c.src_node.mpr heq.symm)
  · intro h e he
    obtain ⟨j, rfl⟩ := (c.edge_iff e).mp (c.src_edge e _ he)
    exact h _ (List.mem_iff_get.mpr ⟨j, rfl⟩) (c.src_node.mp he).symm

/-- A unique node of a property, transferred along the node matching. -/
theorem existsUnique_iff (P : ℕ → Prop) (Q : A → Prop)
    (hPQ : ∀ k : Fin N.bias.length, P k ↔ Q (c.node k)) :
    (∃! s, s < N.bias.length ∧ P s) ↔
      ∃ s, (FNNode s ∧ Q s) ∧ ∀ s', (FNNode s' ∧ Q s') → s' = s := by
  constructor
  · rintro ⟨s, ⟨hs, hP⟩, hu⟩
    refine ⟨c.node ⟨s, hs⟩, ⟨c.node_node _, (hPQ ⟨s, hs⟩).mp hP⟩, ?_⟩
    rintro s' ⟨hn, hQ⟩
    obtain ⟨k, rfl⟩ := (c.node_iff s').mp hn
    have := hu k ⟨k.isLt, (hPQ k).mpr hQ⟩
    congr 1
    exact Fin.ext this
  · rintro ⟨s, ⟨hn, hQ⟩, hu⟩
    obtain ⟨k, rfl⟩ := (c.node_iff s).mp hn
    refine ⟨k, ⟨k.isLt, (hPQ k).mpr hQ⟩, ?_⟩
    rintro s' ⟨hs', hP⟩
    have := hu (c.node ⟨s', hs'⟩) ⟨c.node_node _, (hPQ ⟨s', hs'⟩).mp hP⟩
    exact congrArg Fin.val (c.node_inj this)

theorem inRange_iff :
    InRange N ↔ (∀ e : A, FNEdge e → ∃ u, FNSrc e u ∧ ∀ v, FNSrc e v → v = u) ∧
      (∀ e : A, FNEdge e → ∃ u, FNTgt e u ∧ ∀ v, FNTgt e v → v = u) := by
  constructor
  · intro hr
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨j, rfl⟩ := (c.edge_iff e).mp he
      refine ⟨c.node ⟨_, (hr j).1⟩, c.src_node.mpr rfl, fun v hv => ?_⟩
      obtain ⟨k, rfl, hk⟩ := (c.src_iff j v).mp hv
      congr 1
      exact Fin.ext hk
    · obtain ⟨j, rfl⟩ := (c.edge_iff e).mp he
      refine ⟨c.node ⟨_, (hr j).2⟩, c.tgt_node.mpr rfl, fun v hv => ?_⟩
      obtain ⟨k, rfl, hk⟩ := (c.tgt_iff j v).mp hv
      congr 1
      exact Fin.ext hk
  · rintro ⟨hs, ht⟩ j
    obtain ⟨u, hu, -⟩ := hs _ (c.edge_edge j)
    obtain ⟨v, hv, -⟩ := ht _ (c.edge_edge j)
    obtain ⟨k, -, hk⟩ := (c.src_iff j u).mp hu
    obtain ⟨k', -, hk'⟩ := (c.tgt_iff j v).mp hv
    exact ⟨hk ▸ k.isLt, hk' ▸ k'.isLt⟩

theorem src_iff' (hr : InRange N) (j : Fin N.edges.length) (a : A) :
    FNSrc (c.edge j) a ↔ a = c.node (srcF hr j) := by
  rw [c.src_iff]
  constructor
  · rintro ⟨k, rfl, hk⟩
    congr 1
    exact Fin.ext hk
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

theorem tgt_iff' (hr : InRange N) (j : Fin N.edges.length) (a : A) :
    FNTgt (c.edge j) a ↔ a = c.node (tgtF hr j) := by
  rw [c.tgt_iff]
  constructor
  · rintro ⟨k, rfl, hk⟩
    congr 1
    exact Fin.ext hk
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

theorem nodup_iff (hr : InRange N) :
    (N.edges.map fun e => (e.src, e.tgt)).Nodup ↔
      ∀ e e' u v : A, FNSrc e u → FNTgt e v → FNSrc e' u → FNTgt e' v → e = e' := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h e e' u v h1 h2 h3 h4
    obtain ⟨i, rfl⟩ := (c.edge_iff e).mp (c.src_edge _ _ h1)
    obtain ⟨j, rfl⟩ := (c.edge_iff e').mp (c.src_edge _ _ h3)
    rw [c.src_iff' hr] at h1 h3
    rw [c.tgt_iff' hr] at h2 h4
    have hs := congrArg Fin.val (c.node_inj (h1.symm.trans h3))
    have ht := congrArg Fin.val (c.node_inj (h2.symm.trans h4))
    simp only [srcF, tgtF] at hs ht
    have := @h ⟨i, by simp⟩ ⟨j, by simp⟩ (by
      simp only [List.get_eq_getElem] at hs ht
      simp [hs, ht])
    congr 1
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro h i j hij
    simp only [List.get_eq_getElem, List.getElem_map, Prod.mk.injEq] at hij
    let i' : Fin N.edges.length := ⟨i, by simpa using i.isLt⟩
    let j' : Fin N.edges.length := ⟨j, by simpa using j.isLt⟩
    have hs : srcF hr i' = srcF hr j' := Fin.ext hij.1
    have ht : tgtF hr i' = tgtF hr j' := Fin.ext hij.2
    have := h (c.edge i') (c.edge j') (c.node (srcF hr i')) (c.node (tgtF hr i'))
      ((c.src_iff' hr _ _).mpr rfl) ((c.tgt_iff' hr _ _).mpr rfl)
      ((c.src_iff' hr _ _).mpr (by rw [hs])) ((c.tgt_iff' hr _ _).mpr (by rw [ht]))
    exact Fin.ext (by simpa [i', j'] using congrArg Fin.val (c.edge_inj this))

theorem adj_iff (hr : InRange N) (a b : A) :
    Adj a b ↔ ∃ j, a = c.node (srcF hr j) ∧ b = c.node (tgtF hr j) := by
  constructor
  · rintro ⟨e, he, hs, ht⟩
    obtain ⟨j, rfl⟩ := (c.edge_iff e).mp he
    exact ⟨j, (c.src_iff' hr j a).mp hs, (c.tgt_iff' hr j b).mp ht⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨c.edge j, c.edge_edge j, (c.src_iff' hr _ _).mpr rfl, (c.tgt_iff' hr _ _).mpr rfl⟩

open Classical in
/-- The index of a node element. -/
noncomputable def idx (a : A) : ℕ :=
  if h : ∃ k, c.node k = a then ((Classical.choose h : Fin N.bias.length) : ℕ) else 0

theorem idx_node (k : Fin N.bias.length) : c.idx (c.node k) = k := by
  have h : ∃ k', c.node k' = c.node k := ⟨k, rfl⟩
  simp only [idx, h, ↓reduceDIte, c.node_inj (Classical.choose_spec h)]

theorem acyclic_iff (hr : InRange N) :
    (∀ u, ¬ Relation.TransGen N.Adj u u) ↔ Acyclic A := by
  constructor
  · intro h a ha
    refine h (c.idx a) (ha.lift c.idx fun a b hab => ?_)
    obtain ⟨j, rfl, rfl⟩ := (c.adj_iff hr a b).mp hab
    show N.Adj (c.idx _) (c.idx _)
    rw [c.idx_node, c.idx_node]
    exact (nadj_iff _ _).mpr ⟨j, rfl, rfl⟩
  · intro h u hu
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hu
    obtain ⟨j, hj, -⟩ := (nadj_iff u b).mp hb
    let f : ℕ → A := fun n => if h : n < N.bias.length then c.node ⟨n, h⟩ else c.edge j
    refine h (f u) (hu.lift f fun a b hab => ?_)
    obtain ⟨j', rfl, rfl⟩ := (nadj_iff _ _).mp hab
    show Adj (f _) (f _)
    refine (c.adj_iff hr _ _).mpr ⟨j', ?_, ?_⟩
    · simp only [f, (hr j').1, ↓reduceDIte]
      rfl
    · simp only [f, (hr j').2, ↓reduceDIte]
      rfl

theorem preact_eq (hr : InRange N) (g : ℕ → ℝ) (gA : A → ℝ)
    (hg : ∀ k : Fin N.bias.length, gA (c.node k) = g k) (k : Fin N.bias.length) :
    N.preact g k = preact gA (c.node k) := by
  unfold Problem.Instance.preact preact
  congr 1
  · rw [Problem.Instance.biasOf, List.getD_eq_getElem _ _ k.isLt, weightVal, c.bias_eq]
    rfl
  · rw [sum_filter_map, ← Fin.sum_univ_fun_getElem]
    have hset : {q : A × A | FNEdge q.1 ∧ FNSrc q.1 q.2 ∧ FNTgt q.1 (c.node k)} =
        (fun j => (c.edge j, c.node (srcF hr j))) ''
          ↑(Finset.univ.filter fun j : Fin N.edges.length => (N.edges.get j).tgt = k) := by
      ext ⟨e, a⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨he, hs, ht⟩
        obtain ⟨j, rfl⟩ := (c.edge_iff e).mp he
        exact ⟨j, (c.tgt_node.mp ht).symm, rfl, ((c.src_iff' hr j a).mp hs).symm⟩
      · rintro ⟨j, hj, rfl, rfl⟩
        exact ⟨c.edge_edge j, (c.src_iff' hr _ _).mpr rfl, c.tgt_node.mpr hj.symm⟩
    rw [hset, finsum_mem_image, finsum_mem_coe_finset, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.get_eq_getElem, decide_eq_true_eq]
      split_ifs
      · rw [weightVal, c.weight_eq, hg]
        rfl
      · rfl
    · intro i _ j _ hij
      exact c.edge_inj (Prod.mk.inj hij).1

theorem computesNonZero_iff (hr : InRange N) : N.ComputesNonZero ↔ ComputesNonZero A := by
  constructor
  · rintro ⟨x, g, hg, hout⟩
    have hgA : ∀ k : Fin N.bias.length, (fun a => g (c.idx a)) (c.node k) = g k := fun k => by
      simp only [c.idx_node]
    refine ⟨x, fun a => g (c.idx a), fun u hu => ?_, fun t ht hto => ?_⟩
    · obtain ⟨k, rfl⟩ := (c.node_iff u).mp hu
      obtain ⟨h1, h2, h3⟩ := hg k k.isLt
      rw [hgA, c.isInput_iff, c.isOutput_iff, ← c.preact_eq hr g _ hgA]
      exact ⟨h1, h2, h3⟩
    · obtain ⟨k, rfl⟩ := (c.node_iff t).mp ht
      rw [hgA]
      exact hout k k.isLt ((c.isOutput_iff k).mp hto)
  · rintro ⟨x, gA, hg, hout⟩
    let g : ℕ → ℝ := fun n => if h : n < N.bias.length then gA (c.node ⟨n, h⟩) else 0
    have hgA : ∀ k : Fin N.bias.length, gA (c.node k) = g k := fun k => by
      simp only [g, k.isLt, ↓reduceDIte]
    refine ⟨x, g, fun u hu => ?_, fun t ht hto => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hg (c.node ⟨u, hu⟩) (c.node_node _)
      have e1 : g u = gA (c.node ⟨u, hu⟩) := (hgA ⟨u, hu⟩).symm
      have e2 : N.preact g u = preact gA (c.node ⟨u, hu⟩) := c.preact_eq hr g gA hgA ⟨u, hu⟩
      have e3 : N.IsSource u ↔ IsInput (c.node ⟨u, hu⟩) := (c.isInput_iff ⟨u, hu⟩).symm
      have e4 : N.IsSink u ↔ IsOutput (c.node ⟨u, hu⟩) := (c.isOutput_iff ⟨u, hu⟩).symm
      rw [e1, e2, e3, e4]
      exact ⟨h1, h2, h3⟩
    · have := hout (c.node ⟨t, ht⟩) (c.node_node _) ((c.isOutput_iff ⟨t, ht⟩).mpr hto)
      rwa [hgA] at this

theorem wellFormed_iff [Finite A] (hden : ∀ x p : A, FNDen x p → FNPos p) :
    N.WellFormed ↔ NetOK A ∧ Acyclic A := by
  have hrange : (∀ e ∈ N.edges, e.src < N.numNodes ∧ e.tgt < N.numNodes) ↔ InRange N := by
    rw [forall_mem_iff_get]
    rfl
  have hbias : (∀ w ∈ N.bias, w.den ≠ 0) ↔ ∀ x : A, FNNode x → ∃ p, FNDen x p := by
    rw [forall_mem_iff_get]
    constructor
    · intro h x hx
      obtain ⟨k, rfl⟩ := (c.node_iff x).mp hx
      exact (den_ne_zero_iff hden _).mp (by rw [c.bias_eq]; exact h k)
    · intro h k
      rw [← c.bias_eq]
      exact (den_ne_zero_iff hden _).mpr (h _ (c.node_node k))
  have hedge : (∀ e ∈ N.edges, e.weight.den ≠ 0) ↔ ∀ x : A, FNEdge x → ∃ p, FNDen x p := by
    rw [forall_mem_iff_get]
    constructor
    · intro h x hx
      obtain ⟨j, rfl⟩ := (c.edge_iff x).mp hx
      exact (den_ne_zero_iff hden _).mp (by rw [c.weight_eq]; exact h j)
    · intro h j
      rw [← c.weight_eq]
      exact (den_ne_zero_iff hden _).mpr (h _ (c.edge_edge j))
  have hsrc : (∃! s, s < N.numNodes ∧ N.IsSource s) ↔
      ∃ s : A, (FNNode s ∧ IsInput s) ∧ ∀ s', (FNNode s' ∧ IsInput s') → s' = s :=
    c.existsUnique_iff _ IsInput fun k => (c.isInput_iff k).symm
  have hsnk : (∃! t, t < N.numNodes ∧ N.IsSink t) ↔
      ∃ t : A, (FNNode t ∧ IsOutput t) ∧ ∀ t', (FNNode t' ∧ IsOutput t') → t' = t :=
    c.existsUnique_iff _ IsOutput fun k => (c.isOutput_iff k).symm
  have hio : (∀ u, u < N.numNodes → ¬ (N.IsSource u ∧ N.IsSink u)) ↔
      ∀ u : A, FNNode u → ¬ (IsInput u ∧ IsOutput u) := by
    constructor
    · intro h u hu
      obtain ⟨k, rfl⟩ := (c.node_iff u).mp hu
      rw [c.isInput_iff, c.isOutput_iff]
      exact h k k.isLt
    · intro h u hu
      have := h _ (c.node_node ⟨u, hu⟩)
      rwa [c.isInput_iff, c.isOutput_iff] at this
  unfold Problem.Instance.WellFormed NetOK
  rw [hrange, hbias, hedge, hsrc, hsnk, hio]
  constructor
  · rintro ⟨h1, h2, hr, h4, h5, h6, h7, h8⟩
    obtain ⟨hs, ht⟩ := c.inRange_iff.mp hr
    refine ⟨⟨hs, ht, ?_, (c.nodup_iff hr).mp h4, h6, h7, h8⟩, (c.acyclic_iff hr).mp h5⟩
    rintro x (hx | hx)
    exacts [h1 x hx, h2 x hx]
  · rintro ⟨⟨hs, ht, hd, h4, h6, h7, h8⟩, h5⟩
    have hr := c.inRange_iff.mpr ⟨hs, ht⟩
    exact ⟨fun x hx => hd x (Or.inl hx), fun x hx => hd x (Or.inr hx), hr, (c.nodup_iff hr).mpr h4,
      (c.acyclic_iff hr).mpr h5, h6, h7, h8⟩

end Corr

/-! ### The encoding -/

/-- The universe of an encoded instance: one element per node, one element per
entry of the edge list, and `Problem.size N` bit positions. -/
abbrev Univ (N : Problem.Instance) : Type :=
  Fin N.bias.length ⊕ Fin N.edges.length ⊕ Fin (Problem.size N)

/-- The weight carried by an element of an encoded instance: the bias of a
node, the weight of an edge, nothing for a bit position. -/
def encWeight (N : Problem.Instance) : Univ N → Option Problem.Weight
  | .inl k => some (N.bias.get k)
  | .inr (.inl j) => some (N.edges.get j).weight
  | .inr (.inr _) => none

/-- The encoder: the relations of an encoded instance, as computations. Nodes
are the `Sum.inl` elements, edges the `Sum.inr (Sum.inl _)` elements, and bit
positions the `Sum.inr (Sum.inr _)` elements, ordered by index. An edge whose
endpoint is not a node index has no source (or target) element. The weight of a
node or an edge is written in binary: its sign by `neg`, the bits of the
absolute value of its numerator by `num`, those of its denominator by `den`. -/
def encRel (N : Problem.Instance) : ∀ {n}, L.Relations n → (Fin n → Univ N) → Bool
  | _, .node, x => (x 0).isLeft
  | _, .edge, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos, x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .src, x => match x 0, x 1 with
    | .inr (.inl j), .inl k => decide ((N.edges.get j).src = k)
    | _, _ => false
  | _, .tgt, x => match x 0, x 1 with
    | .inr (.inl j), .inl k => decide ((N.edges.get j).tgt = k)
    | _, _ => false
  | _, .le, x => match x 0, x 1 with
    | .inr (.inr p), .inr (.inr q) => decide (p ≤ q)
    | _, _ => false
  | _, .neg, x => match encWeight N (x 0) with
    | some w => decide (w.num < 0)
    | none => false
  | _, .num, x => match encWeight N (x 0), x 1 with
    | some w, .inr (.inr p) => w.num.natAbs.testBit p
    | _, _ => false
  | _, .den, x => match encWeight N (x 0), x 1 with
    | some w, .inr (.inr p) => w.den.testBit p
    | _, _ => false

private theorem length_edges_le (N : Problem.Instance) : N.edges.length ≤ Problem.size N := by
  have h : N.edges.length ≤ (N.edges.map Problem.Edge.bits).sum := by
    have := List.length_le_sum_of_one_le (N.edges.map Problem.Edge.bits) (by
      intro i hi
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hi
      simp only [Problem.Edge.bits, Problem.bitLen]
      omega)
    simpa using this
  simp only [Problem.size]
  omega

/-- **The encoding** of instances by `L`-structures, with the instance size of
`Problem.size`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun N {_} R => encRel N R
  card_le := Encoding.linear_bound (c := 3) fun N => by
    have h1 := length_edges_le N
    have h2 : N.bias.length ≤ Problem.size N := by
      simp only [Problem.size, Problem.Instance.numNodes]
      omega
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun N => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

section EncodedInstance

/-- Unfold the relations of an encoded instance to the encoder's computation. -/
local macro "enc_simp" : tactic =>
  `(tactic| (simp only [FNNode, FNEdge, FNPos, FNSrc, FNTgt, FNLe, FNNeg, FNNum, FNDen,
      Encoding.relMap_iff] <;> simp [encoding, encRel, encWeight]))

variable (N : Problem.Instance)

theorem shape_enc : Shape (encoding.Univ N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with k | j | p <;> enc_simp
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
  · intro x
    rcases x with k | j | p <;> enc_simp
  · intro x y z
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> rcases z with k'' | j'' | p'' <;>
      enc_simp
    exact le_trans
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
    exact le_antisymm
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
    exact le_total _ _
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
  · intro x
    rcases x with k | j | p <;> enc_simp
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp
  · intro x y
    rcases x with k | j | p <;> rcases y with k' | j' | p' <;> enc_simp

/-- The bit position of index `p` of an encoded instance. -/
def posPt (p : Fin (Problem.size N)) : encoding.Univ N := Sum.inr (Sum.inr p)

private theorem binEnum_enc :
    BinEnum (FNLe (A := encoding.Univ N)) FNPos (posPt N) where
  injective _ _ h := Sum.inr_injective (Sum.inr_injective h)
  posn_iff q := by
    rcases q with k | j | p <;> enc_simp <;> simp [posPt]
  le_iff p p' := by simp only [posPt]; enc_simp

private theorem bits_le_size (w : Problem.Weight)
    (hw : w ∈ N.bias ∨ ∃ e ∈ N.edges, e.weight = w) :
    w.num.natAbs < 2 ^ Problem.size N ∧ w.den < 2 ^ Problem.size N := by
  have hb : w.bits ≤ Problem.size N := by
    rcases hw with hw | ⟨e, he, rfl⟩
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.Weight.bits) hw)
      simp only [Problem.size]
      omega
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.Edge.bits) he)
      simp only [Problem.size, Problem.Edge.bits] at *
      omega
  simp only [Problem.Weight.bits, Problem.intBits, Problem.bitLen] at hb
  exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩

private theorem weightOf_enc (x : encoding.Univ N) (w : Problem.Weight)
    (hx : encWeight N x = some w) : weightOf x = w := by
  have hw : w ∈ N.bias ∨ ∃ e ∈ N.edges, e.weight = w := by
    rcases x with k | j | p <;> simp only [encWeight, Option.some.injEq, reduceCtorEq] at hx
    · exact Or.inl (hx ▸ List.mem_iff_get.mpr ⟨k, rfl⟩)
    · exact Or.inr ⟨_, List.mem_iff_get.mpr ⟨j, rfl⟩, hx⟩
  obtain ⟨hn, hd⟩ := bits_le_size N w hw
  have hnum : numVal x = w.num.natAbs :=
    (binEnum_enc N).binNum_eq_of_testBit _ hn _ fun p => by
      change encRel N fnNum ![x, posPt N p] = true ↔ _
      simp [encRel, hx, posPt]
  have hden : denVal x = w.den :=
    (binEnum_enc N).binNum_eq_of_testBit _ hd _ fun p => by
      change encRel N fnDen ![x, posPt N p] = true ↔ _
      simp [encRel, hx, posPt]
  have hneg : FNNeg x ↔ w.num < 0 := by
    change encRel N fnNeg ![x] = true ↔ _
    simp [encRel, hx]
  obtain ⟨num, den⟩ := w
  simp only [weightOf, hnum, hden, Problem.Weight.mk.injEq, and_true]
  by_cases h : num < 0
  · simp only [hneg, h, ↓reduceIte]
    omega
  · simp only [hneg, h, ↓reduceIte]
    omega

/-- The correspondence between an instance and its encoding. -/
def encCorr : Corr N (encoding.Univ N) where
  node k := Sum.inl k
  edge j := Sum.inr (Sum.inl j)
  node_inj _ _ h := Sum.inl_injective h
  edge_inj _ _ h := Sum.inl_injective (Sum.inr_injective h)
  node_iff a := by rcases a with k | j | p <;> enc_simp
  edge_iff a := by rcases a with k | j | p <;> enc_simp
  src_iff j a := by
    rcases a with k | j' | p <;> enc_simp
    exact eq_comm
  tgt_iff j a := by
    rcases a with k | j' | p <;> enc_simp
    exact eq_comm
  src_edge e a := by rcases e with k | j | p <;> rcases a with k' | j' | p' <;> enc_simp
  tgt_edge e a := by rcases e with k | j | p <;> rcases a with k' | j' | p' <;> enc_simp
  bias_eq k := weightOf_enc N _ _ rfl
  weight_eq j := weightOf_enc N _ _ rfl

end EncodedInstance

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun N => by
  let c := encCorr N
  change N.WellFormed ∧ N.ComputesNonZero ↔ (encoding.Univ N ⊨ wfSentence) ∧ Holds (encoding.Univ N)
  rw [realize_wfSentence]
  have hshape := shape_enc N
  have hden : ∀ x p : encoding.Univ N, FNDen x p → FNPos p :=
    fun x p h => (hshape.2.2.2.2.2.2.2.2.2.2 x p h).2
  rw [c.wellFormed_iff hden]
  constructor
  · rintro ⟨⟨hnet, hac⟩, hcnz⟩
    have hr : InRange N := c.inRange_iff.mpr ⟨hnet.1, hnet.2.1⟩
    exact ⟨⟨hshape, hnet⟩, hac, (c.computesNonZero_iff hr).mp hcnz⟩
  · rintro ⟨⟨-, hnet⟩, hac, hcnz⟩
    have hr : InRange N := c.inRange_iff.mpr ⟨hnet.1, hnet.2.1⟩
    exact ⟨⟨hnet, hac⟩, (c.computesNonZero_iff hr).mpr hcnz⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

/-! The relations of a presentation are tables of `Bool`s, hence decidable. -/

instance : DecidablePred (FNNode (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool fnNode ![a] = true))
instance : DecidablePred (FNEdge (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool fnEdge ![a] = true))
instance : DecidablePred (FNPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool fnPos ![a] = true))
instance : DecidablePred (FNNeg (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool fnNeg ![a] = true))
instance : DecidableRel (FNSrc (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool fnSrc ![a, b] = true))
instance : DecidableRel (FNTgt (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool fnTgt ![a, b] = true))
instance : DecidableRel (FNLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool fnLe ![a, b] = true))
instance : DecidableRel (FNNum (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool fnNum ![a, b] = true))
instance : DecidableRel (FNDen (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool fnDen ![a, b] = true))

set_option synthInstance.maxSize 4096 in
/-- The shape of a presentation is decidable. -/
instance : Decidable (Shape (Fin S.card)) := by
  unfold Shape
  infer_instance

set_option synthInstance.maxSize 4096 in
/-- The network conditions of a presentation are decidable. -/
instance : Decidable (NetOK (Fin S.card)) := by
  unfold NetOK
  infer_instance

/-- Well-formedness of a presentation is decidable. -/
instance : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp
  infer_instance

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => FNPos q ∧ FNLe q p ∧ q ≠ p).card

/-- The number written in binary by the set of positions `b`. -/
def bitsB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => FNPos p ∧ b p), 2 ^ rankB S p

/-- The weight carried by an element of a presentation. -/
def weightB (x : Fin S.card) : Problem.Weight :=
  ⟨if FNNeg x then -(bitsB S (FNNum x) : ℤ) else (bitsB S (FNNum x) : ℤ), bitsB S (FNDen x)⟩

/-- The node elements of a presentation, in increasing order. -/
def nodesL : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (FNNode a)

/-- The edge elements of a presentation, in increasing order. -/
def edgesL : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (FNEdge a)

/-- The instance read off a presentation: node `k` is the `k`-th node element,
with the weight it carries as bias; every edge element becomes an edge between
the indices of its source and target nodes, with the weight it carries. -/
def decodeRaw : Problem.Instance where
  bias := (nodesL S).map (weightB S)
  edges := (edgesL S).map fun e =>
    ⟨(nodesL S).findIdx (fun u => decide (FNSrc e u)),
      (nodesL S).findIdx (fun u => decide (FNTgt e u)), weightB S e⟩

/-- The decoder: `none` unless the presentation is well-formed. -/
def decode : Option Problem.Instance :=
  if WFProp (Fin S.card) then some (decodeRaw S) else none

theorem bitsB_eq (b : Fin S.card → Prop) [DecidablePred b] :
    bitsB S b = binNum FNLe FNPos b := by
  unfold binNum bitsB
  rw [show {p : Fin S.card | FNPos p ∧ b p} = ↑(Finset.univ.filter fun p => FNPos p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, rankB, show {q : Fin S.card | FNPos q ∧ FNLe q p ∧ q ≠ p}
    = ↑(Finset.univ.filter fun q => FNPos q ∧ FNLe q p ∧ q ≠ p) by ext q; simp,
    Set.ncard_coe_finset]

theorem weightB_eq (x : Fin S.card) : weightB S x = weightOf x := by
  unfold weightB weightOf numVal denVal
  rw [bitsB_eq, bitsB_eq]
  by_cases h : FNNeg x <;> simp [h]

variable {S}

theorem mem_nodesL {a : Fin S.card} : a ∈ nodesL S ↔ FNNode a := by
  simp [nodesL]

theorem mem_edgesL {a : Fin S.card} : a ∈ edgesL S ↔ FNEdge a := by
  simp [edgesL]

theorem nodup_nodesL : (nodesL S).Nodup := (List.nodup_finRange _).filter _

theorem nodup_edgesL : (edgesL S).Nodup := (List.nodup_finRange _).filter _

/-- The index of the unique node related to `e` by `R`, when there is one. -/
theorem findIdx_eq_of_unique (R : Fin S.card → Fin S.card → Prop) [DecidableRel R]
    (e u : Fin S.card) (hR : R e u) (huniq : ∀ v, R e v → v = u)
    (i : ℕ) (hi : i < (nodesL S).length) (hiu : (nodesL S)[i] = u) :
    (nodesL S).findIdx (fun v => decide (R e v)) = i := by
  rw [List.findIdx_eq hi]
  refine ⟨by simpa [hiu] using hR, fun j hji => ?_⟩
  simp only [decide_eq_false_iff_not]
  intro hj
  have h1 := huniq _ hj
  rw [← hiu] at h1
  have := (List.Nodup.getElem_inj_iff nodup_nodesL).mp h1
  omega

theorem length_bias_decodeRaw : (decodeRaw S).bias.length = (nodesL S).length := by
  simp [decodeRaw]

theorem length_edges_decodeRaw : (decodeRaw S).edges.length = (edgesL S).length := by
  simp [decodeRaw]

/-- The correspondence between a well-formed presentation and the instance
decoded from it. -/
def decCorr (hwf : WFProp (Fin S.card)) : Corr (decodeRaw S) (Fin S.card) where
  node k := (nodesL S)[k.val]'(length_bias_decodeRaw ▸ k.isLt)
  edge j := (edgesL S)[j.val]'(length_edges_decodeRaw ▸ j.isLt)
  node_inj _ _ h := Fin.ext ((List.Nodup.getElem_inj_iff nodup_nodesL).mp h)
  edge_inj _ _ h := Fin.ext ((List.Nodup.getElem_inj_iff nodup_edgesL).mp h)
  node_iff a := by
    rw [← mem_nodesL, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, length_bias_decodeRaw ▸ hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, _, rfl⟩
  edge_iff a := by
    rw [← mem_edgesL, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, length_edges_decodeRaw ▸ hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, _, rfl⟩
  src_iff j a := by
    have he : FNEdge ((edgesL S)[j.val]'(length_edges_decodeRaw ▸ j.isLt)) :=
      mem_edgesL.mp (List.getElem_mem _)
    obtain ⟨u, hu, huniq⟩ := hwf.2.1 _ he
    have hun : FNNode u := (hwf.1.2.2.2.2.2.2.1 _ u hu).2
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem_nodesL.mpr hun)
    have hsrc : ((decodeRaw S).edges.get j).src = i := by
      rw [List.get_eq_getElem]
      simp only [decodeRaw, List.getElem_map]
      exact findIdx_eq_of_unique _ _ u hu huniq i hi hiu
    rw [hsrc]
    constructor
    · intro ha
      obtain rfl := huniq a ha
      exact ⟨⟨i, length_bias_decodeRaw ▸ hi⟩, hiu, rfl⟩
    · rintro ⟨k, rfl, hk⟩
      have : (nodesL S)[k.val]'(length_bias_decodeRaw ▸ k.isLt) = u := by
        rw [← hiu]
        simp only [hk]
      rw [this]
      exact hu
  tgt_iff j a := by
    have he : FNEdge ((edgesL S)[j.val]'(length_edges_decodeRaw ▸ j.isLt)) :=
      mem_edgesL.mp (List.getElem_mem _)
    obtain ⟨u, hu, huniq⟩ := hwf.2.2.1 _ he
    have hun : FNNode u := (hwf.1.2.2.2.2.2.2.2.1 _ u hu).2
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem_nodesL.mpr hun)
    have htgt : ((decodeRaw S).edges.get j).tgt = i := by
      rw [List.get_eq_getElem]
      simp only [decodeRaw, List.getElem_map]
      exact findIdx_eq_of_unique _ _ u hu huniq i hi hiu
    rw [htgt]
    constructor
    · intro ha
      obtain rfl := huniq a ha
      exact ⟨⟨i, length_bias_decodeRaw ▸ hi⟩, hiu, rfl⟩
    · rintro ⟨k, rfl, hk⟩
      have : (nodesL S)[k.val]'(length_bias_decodeRaw ▸ k.isLt) = u := by
        rw [← hiu]
        simp only [hk]
      rw [this]
      exact hu
  src_edge e a h := (hwf.1.2.2.2.2.2.2.1 e a h).1
  tgt_edge e a h := (hwf.1.2.2.2.2.2.2.2.1 e a h).1
  bias_eq k := by
    rw [List.get_eq_getElem]
    simp [decodeRaw, weightB_eq]
  weight_eq j := by
    rw [List.get_eq_getElem]
    simp [decodeRaw, weightB_eq]

end Decoder

theorem decode_sound (S : FinPresentation L) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next hwf =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    let c := decCorr hwf
    have hden : ∀ x p : Fin S.card, FNDen x p → FNPos p :=
      fun x p h => (hwf.1.2.2.2.2.2.2.2.2.2.2 x p h).2
    have hr : InRange (decodeRaw S) := c.inRange_iff.mpr ⟨hwf.2.1, hwf.2.2.1⟩
    change (decodeRaw S).WellFormed ∧ (decodeRaw S).ComputesNonZero ↔ Holds (Fin S.card)
    rw [c.wellFormed_iff hden, c.computesNonZero_iff hr]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hwf.2, h1⟩, h2⟩⟩
  · simp at hi

theorem decode_total (S : FinPresentation L) (_hpos : 0 < S.card)
    (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hwf : WFProp (Fin S.card) := realize_wfSentence.mp hW
  unfold decode
  simp [hwf]

/-- **The decoding** of well-formed structures into instances: a computation
that reads the instance off a presented structure, `none` on structures that are
not well-formed. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- **Theorem 6.2**: it is NP-hard to decide whether an FNN in `K(1, 1)` computes
a non-zero function, on the well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
