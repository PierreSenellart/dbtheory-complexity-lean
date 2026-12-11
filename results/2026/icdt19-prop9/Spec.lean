import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy

/-!
# MinNodeMaxFlow on finite structures

The decision problem of `Problem.lean` (does some maximum flow of a network have at most
`κ` active nodes?) as a problem on finite relational structures of the vocabulary
`Spec.L`, together with

* `Spec.wfSentence`, the first-order well-formedness condition, and `Spec.wellFormed`;
* `Spec.encoding`, the encoding of concrete instances, of declared size `Problem.size`;
* `Spec.faithful`, the semantic equivalence of the encoding;
* `Spec.decoding`, the computable decoding of well-formed structures.

An instance is one structure whose universe has three sorts: the vertices, the edges and
a block of bit positions. Each edge points to its tail and its head; an edge of finite
capacity carries the binary digits of its capacity as a set of bit positions, the place
values being given by a linear order; the source and the sink are marked vertices; the
bound `κ` is the cardinality of a marked set of vertices.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The relational vocabulary of flow networks with a bound on active nodes. -/
fo_language L with mf where
  /-- `node a`: `a` is a vertex of the network. -/
  node : 1
  /-- `edge a`: `a` is an edge of the network. -/
  edge : 1
  /-- `pos a`: `a` is a bit position, used to write capacities in binary. -/
  pos : 1
  /-- `tail e v`: the edge `e` leaves the vertex `v`. -/
  tail : 2
  /-- `head e v`: the edge `e` enters the vertex `v`. -/
  head : 2
  /-- `src v`: `v` is the source. -/
  src : 1
  /-- `snk v`: `v` is the sink. -/
  snk : 1
  /-- `inf e`: the edge `e` has infinite capacity. -/
  inf : 1
  /-- `bit e p`: the binary digit of place value `2 ^ rank(p)` of the capacity of the
  edge `e` is `1`. -/
  bit : 2
  /-- `le a b`: the linear order giving the place values of the bit positions. -/
  le : 2
  /-- `kappa a`: `a` belongs to the marked set whose cardinality is the bound `κ`. -/
  kappa : 1

/-! ### Reading the vocabulary off a structure -/

section Shorthands

variable {A : Type} [Spec.L.Structure A]

/-- Being a vertex. -/
def MFNode (a : A) : Prop := RelMap mfNode ![a]
/-- Being an edge. -/
def MFEdge (a : A) : Prop := RelMap mfEdge ![a]
/-- Being a bit position. -/
def MFPos (a : A) : Prop := RelMap mfPos ![a]
/-- The edge `e` leaves the vertex `v`. -/
def MFTail (e v : A) : Prop := RelMap mfTail ![e, v]
/-- The edge `e` enters the vertex `v`. -/
def MFHead (e v : A) : Prop := RelMap mfHead ![e, v]
/-- Being the source. -/
def MFSrc (a : A) : Prop := RelMap mfSrc ![a]
/-- Being the sink. -/
def MFSnk (a : A) : Prop := RelMap mfSnk ![a]
/-- Having infinite capacity. -/
def MFInf (a : A) : Prop := RelMap mfInf ![a]
/-- The bit at position `p` of the capacity of `e` is set. -/
def MFBit (e p : A) : Prop := RelMap mfBit ![e, p]
/-- The order of the structure. -/
def MFLe (a b : A) : Prop := RelMap mfLe ![a, b]
/-- Belonging to the marked set carrying the bound `κ`. -/
def MFKappa (a : A) : Prop := RelMap mfKappa ![a]

end Shorthands

/-! ### Flow networks, abstractly

A network on a type `A` is given by predicates; flows are real-valued functions on `A`,
of which only the values on edges matter. -/

/-- A flow network with a bound, on an arbitrary type: vertices, edges, their tails and
heads, source and sink marks, infinite-capacity marks, a capacity for every element, and
a marked set whose cardinality is the bound. -/
structure Net (A : Type) where
  /-- The vertices. -/
  node : A → Prop
  /-- The edges. -/
  edge : A → Prop
  /-- `tail e v`: the edge `e` leaves `v`. -/
  tail : A → A → Prop
  /-- `head e v`: the edge `e` enters `v`. -/
  head : A → A → Prop
  /-- The sources. -/
  src : A → Prop
  /-- The sinks. -/
  snk : A → Prop
  /-- The edges of infinite capacity. -/
  inf : A → Prop
  /-- The (finite) capacity of an edge not marked infinite. -/
  cap : A → ℕ
  /-- The marked set whose cardinality is the bound on active nodes. -/
  kap : A → Prop

namespace Net

variable {A : Type} (N : Net A)

/-- Total flow on the edges entering `v`. -/
noncomputable def inflow (F : A → ℝ) (v : A) : ℝ :=
  ∑ᶠ e ∈ {e | N.edge e ∧ N.head e v}, F e

/-- Total flow on the edges leaving `v`. -/
noncomputable def outflow (F : A → ℝ) (v : A) : ℝ :=
  ∑ᶠ e ∈ {e | N.edge e ∧ N.tail e v}, F e

/-- A feasible flow: nonnegative on edges, at most the capacity on edges not marked
infinite, and conserved at every vertex that is neither a source nor a sink. -/
def IsFlow (F : A → ℝ) : Prop :=
  (∀ e, N.edge e → 0 ≤ F e) ∧
  (∀ e, N.edge e → ¬ N.inf e → F e ≤ N.cap e) ∧
  (∀ v, N.node v → ¬ N.src v → ¬ N.snk v → N.inflow F v = N.outflow F v)

/-- The value of a flow: the net flow leaving the source (summed over the sources). -/
noncomputable def value (F : A → ℝ) : ℝ :=
  ∑ᶠ s ∈ {s | N.src s}, (N.outflow F s - N.inflow F s)

/-- A maximum flow: a feasible flow of value at least that of every feasible flow. -/
def IsMaxFlow (F : A → ℝ) : Prop :=
  N.IsFlow F ∧ ∀ G, N.IsFlow G → N.value G ≤ N.value F

/-- An active element: positive incoming and positive outgoing flow. -/
def IsActive (F : A → ℝ) (v : A) : Prop :=
  0 < N.inflow F v ∧ 0 < N.outflow F v

/-- Some maximum flow has at most as many active vertices as the marked set has
elements. -/
def Yes : Prop :=
  ∃ F, N.IsMaxFlow F ∧ {v | N.node v ∧ N.IsActive F v}.ncard ≤ {x | N.kap x}.ncard

/-- Two networks corresponding along an equivalence of their carriers. -/
structure Corr {B : Type} (u : B ≃ A) (N' : Net B) (N : Net A) : Prop where
  node : ∀ b, N'.node b ↔ N.node (u b)
  edge : ∀ b, N'.edge b ↔ N.edge (u b)
  tail : ∀ b b', N'.tail b b' ↔ N.tail (u b) (u b')
  head : ∀ b b', N'.head b b' ↔ N.head (u b) (u b')
  src : ∀ b, N'.src b ↔ N.src (u b)
  snk : ∀ b, N'.snk b ↔ N.snk (u b)
  inf : ∀ b, N'.inf b ↔ N.inf (u b)
  cap : ∀ b, N'.cap b = N.cap (u b)
  kap : ∀ b, N'.kap b ↔ N.kap (u b)

section Transport

variable {B : Type} {u : B ≃ A} {N' : Net B} {N}

theorem Corr.inflow (h : Corr u N' N) (F : A → ℝ) (b : B) :
    N'.inflow (F ∘ u) b = N.inflow F (u b) := by
  refine finsum_mem_eq_of_bijOn u ⟨?_, u.injective.injOn, ?_⟩ fun x _ => rfl
  · intro e he
    exact ⟨(h.edge e).mp he.1, (h.head e b).mp he.2⟩
  · intro a ha
    refine ⟨u.symm a, ⟨(h.edge _).mpr ?_, (h.head _ _).mpr ?_⟩, by simp⟩
    · simpa using ha.1
    · simpa using ha.2

theorem Corr.outflow (h : Corr u N' N) (F : A → ℝ) (b : B) :
    N'.outflow (F ∘ u) b = N.outflow F (u b) := by
  refine finsum_mem_eq_of_bijOn u ⟨?_, u.injective.injOn, ?_⟩ fun x _ => rfl
  · intro e he
    exact ⟨(h.edge e).mp he.1, (h.tail e b).mp he.2⟩
  · intro a ha
    refine ⟨u.symm a, ⟨(h.edge _).mpr ?_, (h.tail _ _).mpr ?_⟩, by simp⟩
    · simpa using ha.1
    · simpa using ha.2

theorem Corr.isFlow (h : Corr u N' N) (F : A → ℝ) :
    N'.IsFlow (F ∘ u) ↔ N.IsFlow F := by
  unfold IsFlow
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine ⟨fun H a ha => ?_, fun H b hb => H _ ((h.edge b).mp hb)⟩
    simpa using H (u.symm a) ((h.edge _).mpr (by simpa using ha))
  · refine ⟨fun H a ha hi => ?_, fun H b hb hi => ?_⟩
    · have := H (u.symm a) ((h.edge _).mpr (by simpa using ha))
        (fun h' => hi (by simpa using (h.inf _).mp h'))
      simpa [h.cap] using this
    · have := H (u b) ((h.edge b).mp hb) (fun h' => hi ((h.inf b).mpr h'))
      simpa [h.cap] using this
  · refine ⟨fun H a ha hs ht => ?_, fun H b hb hs ht => ?_⟩
    · have := H (u.symm a) ((h.node _).mpr (by simpa using ha))
        (fun h' => hs (by simpa using (h.src _).mp h'))
        (fun h' => ht (by simpa using (h.snk _).mp h'))
      rw [h.inflow, h.outflow] at this
      simpa using this
    · rw [h.inflow, h.outflow]
      exact H (u b) ((h.node b).mp hb) (fun h' => hs ((h.src b).mpr h'))
        (fun h' => ht ((h.snk b).mpr h'))

theorem Corr.value (h : Corr u N' N) (F : A → ℝ) :
    N'.value (F ∘ u) = N.value F := by
  refine finsum_mem_eq_of_bijOn u ⟨?_, u.injective.injOn, ?_⟩ fun x _ => ?_
  · intro s hs
    exact (h.src s).mp hs
  · intro a ha
    exact ⟨u.symm a, (h.src _).mpr (by simpa using ha), by simp⟩
  · rw [h.inflow, h.outflow]

theorem Corr.isMaxFlow (h : Corr u N' N) (F : A → ℝ) :
    N'.IsMaxFlow (F ∘ u) ↔ N.IsMaxFlow F := by
  unfold IsMaxFlow
  refine and_congr (h.isFlow F) ⟨fun H G hG => ?_, fun H G hG => ?_⟩
  · have := H (G ∘ u) ((h.isFlow G).mpr hG)
    rwa [h.value, h.value] at this
  · have hGu : G = (G ∘ u.symm) ∘ u := by
      funext b
      simp
    rw [hGu] at hG ⊢
    rw [h.value, h.value]
    exact H _ ((h.isFlow _).mp hG)

theorem Corr.ncard_active (h : Corr u N' N) (F : A → ℝ) :
    {b | N'.node b ∧ N'.IsActive (F ∘ u) b}.ncard = {a | N.node a ∧ N.IsActive F a}.ncard :=
  ncard_setOf_equiv u fun b => by
    unfold IsActive
    rw [h.inflow, h.outflow, h.node]

theorem Corr.yes_iff (h : Corr u N' N) : N'.Yes ↔ N.Yes := by
  constructor
  · rintro ⟨F, hF, hc⟩
    have hFu : F = (F ∘ u.symm) ∘ u := by
      funext b
      simp
    rw [hFu] at hF hc
    refine ⟨F ∘ u.symm, (h.isMaxFlow _).mp hF, ?_⟩
    rw [← h.ncard_active, ← ncard_setOf_equiv u h.kap]
    exact hc
  · rintro ⟨F, hF, hc⟩
    refine ⟨F ∘ u, (h.isMaxFlow F).mpr hF, ?_⟩
    rw [h.ncard_active, ncard_setOf_equiv u h.kap]
    exact hc

end Transport

end Net

/-! ### The problem on structures -/

/-- The network read off a structure: the capacity of an element `e` is the number
whose binary digits are the positions `p` with `bit e p`, the place value of a position
being `2` to the number of positions strictly below it in the order `le`. -/
noncomputable def netOf (A : Type) [Spec.L.Structure A] : Net A where
  node := MFNode
  edge := MFEdge
  tail := MFTail
  head := MFHead
  src := MFSrc
  snk := MFSnk
  inf := MFInf
  cap := fun e => binNum MFLe MFPos (MFBit e)
  kap := MFKappa

/-- The yes-instances on structures: a finite structure whose network has a maximum
flow with at most as many active vertices as the marked set `kappa` has elements. -/
def Holds (A : Type) [Spec.L.Structure A] : Prop :=
  Finite A ∧ (netOf A).Yes

theorem netOf_corr {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]
    (e : A ≃[Spec.L] B) : (netOf A).Corr e.toEquiv (netOf B) where
  node a := relMap_equiv₁ e mfNode a
  edge a := relMap_equiv₁ e mfEdge a
  tail a b := relMap_equiv₂ e mfTail a b
  head a b := relMap_equiv₂ e mfHead a b
  src a := relMap_equiv₁ e mfSrc a
  snk a := relMap_equiv₁ e mfSnk a
  inf a := relMap_equiv₁ e mfInf a
  cap a := binNum_equiv e.toEquiv (fun x y => relMap_equiv₂ e mfLe x y)
    (fun x => relMap_equiv₁ e mfPos x) (fun x => relMap_equiv₂ e mfBit a x)
  kap a := relMap_equiv₁ e mfKappa a

/-- MinNodeMaxFlow on finite structures of `Spec.L`: is there a maximum flow (real
valued, nonnegative, within the finite capacities, conserved at every vertex other than
the source and the sink) whose number of active vertices (positive inflow and positive
outflow) is at most the number of elements marked `kappa`? -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => and_congr e.toEquiv.finite_iff (netOf_corr e).yes_iff

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [Spec.L.Structure A]

/-- Well-formedness of a structure, the property `wfSentence` expresses: `le` is a linear
order; every element is exactly one of a vertex, an edge or a bit position; `tail` and
`head` relate edges to vertices, and every edge has exactly one tail and exactly one
head; there is exactly one source and exactly one sink, both vertices, and they differ;
only edges are marked infinite; `bit` relates edges to positions; only vertices are
marked `kappa`. -/
def WF : Prop :=
  IsLinOrd (MFLe (A := A)) ∧
  (∀ x : A, (MFNode x ∨ MFEdge x ∨ MFPos x) ∧ ¬ (MFNode x ∧ MFEdge x) ∧
    ¬ (MFNode x ∧ MFPos x) ∧ ¬ (MFEdge x ∧ MFPos x) ∧
    (MFSrc x → MFNode x) ∧ (MFSnk x → MFNode x) ∧ ¬ (MFSrc x ∧ MFSnk x) ∧
    (MFInf x → MFEdge x) ∧ (MFKappa x → MFNode x)) ∧
  (∀ x y : A, (MFTail x y → MFEdge x ∧ MFNode y) ∧ (MFHead x y → MFEdge x ∧ MFNode y) ∧
    (MFBit x y → MFEdge x ∧ MFPos y) ∧ (MFSrc x → MFSrc y → x = y) ∧
    (MFSnk x → MFSnk y → x = y)) ∧
  (∀ x y z : A, (MFTail x y → MFTail x z → y = z) ∧ (MFHead x y → MFHead x z → y = z)) ∧
  (∀ x : A, MFEdge x → ∃ y, MFTail x y) ∧
  (∀ x : A, MFEdge x → ∃ y, MFHead x y) ∧
  (∃ x : A, MFSrc x) ∧
  (∃ x : A, MFSnk x)

end WellFormed

/-- The conditions on single elements: sorts, and where the unary marks may sit. -/
noncomputable def wfUnary : Spec.L.Sentence :=
  fo% ∀ x, ((mfNode(x) ∨ mfEdge(x) ∨ mfPos(x)) ∧ ¬ (mfNode(x) ∧ mfEdge(x)) ∧
    ¬ (mfNode(x) ∧ mfPos(x)) ∧ ¬ (mfEdge(x) ∧ mfPos(x)) ∧
    (mfSrc(x) → mfNode(x)) ∧ (mfSnk(x) → mfNode(x)) ∧ ¬ (mfSrc(x) ∧ mfSnk(x)) ∧
    (mfInf(x) → mfEdge(x)) ∧ (mfKappa(x) → mfNode(x)))

/-- The conditions on pairs: typing of `tail`, `head`, `bit`; at most one source and
one sink. -/
noncomputable def wfBinary : Spec.L.Sentence :=
  fo% ∀ x y, ((mfTail(x, y) → mfEdge(x) ∧ mfNode(y)) ∧ (mfHead(x, y) → mfEdge(x) ∧ mfNode(y)) ∧
    (mfBit(x, y) → mfEdge(x) ∧ mfPos(y)) ∧ (mfSrc(x) → mfSrc(y) → x ≐ y) ∧
    (mfSnk(x) → mfSnk(y) → x ≐ y))

/-- At most one tail and at most one head per edge. -/
noncomputable def wfTernary : Spec.L.Sentence :=
  fo% ∀ x y z, ((mfTail(x, y) → mfTail(x, z) → y ≐ z) ∧ (mfHead(x, y) → mfHead(x, z) → y ≐ z))

/-- Every edge has a tail. -/
noncomputable def wfTail : Spec.L.Sentence := fo% ∀ x, (mfEdge(x) → ∃ y, mfTail(x, y))

/-- Every edge has a head. -/
noncomputable def wfHead : Spec.L.Sentence := fo% ∀ x, (mfEdge(x) → ∃ y, mfHead(x, y))

/-- There is a source. -/
noncomputable def wfSrc : Spec.L.Sentence := fo% ∃ x, mfSrc(x)

/-- There is a sink. -/
noncomputable def wfSnk : Spec.L.Sentence := fo% ∃ x, mfSnk(x)

/-- `le` is a linear order: reflexive, transitive, antisymmetric and total. -/
noncomputable def wfOrder : Spec.L.Sentence :=
  fo% ∀ x y z, (mfLe(x, x) ∧ (mfLe(x, y) → mfLe(y, z) → mfLe(x, z)) ∧
    (mfLe(x, y) → mfLe(y, x) → x ≐ y) ∧ (mfLe(x, y) ∨ mfLe(y, x)))

/-- The well-formedness sentence: the conjunction of the conditions above. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  wfOrder ⊓ (wfUnary ⊓ (wfBinary ⊓ (wfTernary ⊓ (wfTail ⊓ (wfHead ⊓ (wfSrc ⊓ wfSnk))))))

/-- Well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

section Realize

variable {A : Type} [Spec.L.Structure A]

theorem realize_wfOrder : A ⊨ wfOrder ↔ IsLinOrd (MFLe (A := A)) := by
  simp only [wfOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun x => (h ![x, x, x]).1, fun x y z => (h ![x, y, z]).2.1,
      fun x y => (h ![x, y, y]).2.2.1, fun x y => (h ![x, y, y]).2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ i
    exact ⟨h1 _, h2 _ _ _, h3 _ _, h4 _ _⟩

theorem realize_wfUnary : A ⊨ wfUnary ↔
    ∀ x : A, (MFNode x ∨ MFEdge x ∨ MFPos x) ∧ ¬ (MFNode x ∧ MFEdge x) ∧
      ¬ (MFNode x ∧ MFPos x) ∧ ¬ (MFEdge x ∧ MFPos x) ∧
      (MFSrc x → MFNode x) ∧ (MFSnk x → MFNode x) ∧ ¬ (MFSrc x ∧ MFSnk x) ∧
      (MFInf x → MFEdge x) ∧ (MFKappa x → MFNode x) := by
  simp only [wfUnary, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x => h ![x], fun h i => h (i 0)⟩

theorem realize_wfBinary : A ⊨ wfBinary ↔
    ∀ x y : A, (MFTail x y → MFEdge x ∧ MFNode y) ∧ (MFHead x y → MFEdge x ∧ MFNode y) ∧
      (MFBit x y → MFEdge x ∧ MFPos y) ∧ (MFSrc x → MFSrc y → x = y) ∧
      (MFSnk x → MFSnk y → x = y) := by
  simp only [wfBinary, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

theorem realize_wfTernary : A ⊨ wfTernary ↔
    ∀ x y z : A, (MFTail x y → MFTail x z → y = z) ∧ (MFHead x y → MFHead x z → y = z) := by
  simp only [wfTernary, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y z => h ![x, y, z], fun h i => h (i 0) (i 1) (i 2)⟩

theorem realize_wfTail : A ⊨ wfTail ↔ ∀ x : A, MFEdge x → ∃ y, MFTail x y := by
  simp only [wfTail, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h x hx
    obtain ⟨j, hj⟩ := h ![x] hx
    exact ⟨j 0, hj⟩
  · intro h i hi
    obtain ⟨y, hy⟩ := h (i 0) hi
    exact ⟨fun _ => y, hy⟩

theorem realize_wfHead : A ⊨ wfHead ↔ ∀ x : A, MFEdge x → ∃ y, MFHead x y := by
  simp only [wfHead, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h x hx
    obtain ⟨j, hj⟩ := h ![x] hx
    exact ⟨j 0, hj⟩
  · intro h i hi
    obtain ⟨y, hy⟩ := h (i 0) hi
    exact ⟨fun _ => y, hy⟩

theorem realize_wfSrc : A ⊨ wfSrc ↔ ∃ x : A, MFSrc x := by
  simp only [wfSrc, Sentence.Realize, Formula.realize_iExs, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun ⟨i, hi⟩ => ⟨i 0, hi⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem realize_wfSnk : A ⊨ wfSnk ↔ ∃ x : A, MFSnk x := by
  simp only [wfSnk, Sentence.Realize, Formula.realize_iExs, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun ⟨i, hi⟩ => ⟨i 0, hi⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

/-- The well-formedness sentence expresses `WF`. -/
theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.realize_inf, realize_wfOrder, realize_wfUnary,
    realize_wfBinary, realize_wfTernary, realize_wfTail, realize_wfHead, realize_wfSrc,
    realize_wfSnk, WF]

theorem wellFormed_iff : wellFormed A ↔ WF A := realize_wfSentence

end Realize

/-! ### Concrete instances and the networks matching them -/

section Bridge

variable {A : Type} (N : Net A) (I : Problem.Instance)
  (nodeOf : Fin I.numNodes → A) (edgeOf : Fin I.edges.length → A)

/-- A network `N` on `A` matches the concrete instance `I` along the injections `nodeOf`
(vertices) and `edgeOf` (edges, by list position): `I` is well formed, the vertices and
edges of `N` are exactly the images, tails, heads, source, sink and capacities agree,
and the marked set of `N` compares with every possible number of active vertices as
`I.κ` does. -/
structure Matches : Prop where
  wf : Problem.WellFormed I
  node_inj : Function.Injective nodeOf
  node_iff : ∀ x, N.node x ↔ ∃ v, nodeOf v = x
  edge_inj : Function.Injective edgeOf
  edge_iff : ∀ x, N.edge x ↔ ∃ i, edgeOf i = x
  tail : ∀ i v, N.tail (edgeOf i) (nodeOf v) ↔ (I.edges.get i).1 = v
  head : ∀ i v, N.head (edgeOf i) (nodeOf v) ↔ (I.edges.get i).2.1 = v
  src : ∀ x, N.src x ↔ ∃ v, nodeOf v = x ∧ (v : ℕ) = I.source
  snk : ∀ x, N.snk x ↔ ∃ v, nodeOf v = x ∧ (v : ℕ) = I.sink
  inf : ∀ i, N.inf (edgeOf i) ↔ (I.edges.get i).2.2 = none
  cap : ∀ i c, (I.edges.get i).2.2 = some c → N.cap (edgeOf i) = c
  kap : ∀ k ≤ I.numNodes, k ≤ I.κ ↔ k ≤ {x | N.kap x}.ncard

theorem finsum_setOf_eq_sum {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (g : ι → ℝ) : ∑ᶠ i ∈ {i | P i}, g i = ∑ i, if P i then g i else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

variable {N I nodeOf edgeOf}

namespace Matches

variable (hM : Matches N I nodeOf edgeOf)
include hM

theorem inflow_eq (F : A → ℝ) (v : Fin I.numNodes) :
    N.inflow F (nodeOf v) = Problem.inflow I (F ∘ edgeOf) v := by
  classical
  have h : N.inflow F (nodeOf v) =
      ∑ᶠ i ∈ {i : Fin I.edges.length | (I.edges.get i).2.1 = v}, F (edgeOf i) := by
    symm
    refine finsum_mem_eq_of_bijOn edgeOf ⟨?_, hM.edge_inj.injOn, ?_⟩ fun _ _ => rfl
    · intro i hi
      exact ⟨(hM.edge_iff _).mpr ⟨i, rfl⟩, (hM.head i v).mpr hi⟩
    · rintro x ⟨hx, hh⟩
      obtain ⟨i, rfl⟩ := (hM.edge_iff x).mp hx
      exact ⟨i, (hM.head i v).mp hh, rfl⟩
  rw [h, finsum_setOf_eq_sum]
  rfl

theorem outflow_eq (F : A → ℝ) (v : Fin I.numNodes) :
    N.outflow F (nodeOf v) = Problem.outflow I (F ∘ edgeOf) v := by
  classical
  have h : N.outflow F (nodeOf v) =
      ∑ᶠ i ∈ {i : Fin I.edges.length | (I.edges.get i).1 = v}, F (edgeOf i) := by
    symm
    refine finsum_mem_eq_of_bijOn edgeOf ⟨?_, hM.edge_inj.injOn, ?_⟩ fun _ _ => rfl
    · intro i hi
      exact ⟨(hM.edge_iff _).mpr ⟨i, rfl⟩, (hM.tail i v).mpr hi⟩
    · rintro x ⟨hx, hh⟩
      obtain ⟨i, rfl⟩ := (hM.edge_iff x).mp hx
      exact ⟨i, (hM.tail i v).mp hh, rfl⟩
  rw [h, finsum_setOf_eq_sum]
  rfl

theorem src_nodeOf (v : Fin I.numNodes) : N.src (nodeOf v) ↔ (v : ℕ) = I.source := by
  rw [hM.src]
  exact ⟨fun ⟨w, hw, hs⟩ => hM.node_inj hw ▸ hs, fun h => ⟨v, rfl, h⟩⟩

theorem snk_nodeOf (v : Fin I.numNodes) : N.snk (nodeOf v) ↔ (v : ℕ) = I.sink := by
  rw [hM.snk]
  exact ⟨fun ⟨w, hw, hs⟩ => hM.node_inj hw ▸ hs, fun h => ⟨v, rfl, h⟩⟩

theorem isFlow_iff (F : A → ℝ) : Problem.IsFlow I (F ∘ edgeOf) ↔ N.IsFlow F := by
  unfold Problem.IsFlow Net.IsFlow
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro H x hx
      obtain ⟨i, rfl⟩ := (hM.edge_iff x).mp hx
      exact H i
    · intro H i
      exact H _ ((hM.edge_iff _).mpr ⟨i, rfl⟩)
  · constructor
    · intro H x hx hi
      obtain ⟨i, rfl⟩ := (hM.edge_iff x).mp hx
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp fun h => hi ((hM.inf i).mpr h)
      rw [hM.cap i c hc]
      exact H i c hc
    · intro H i c hc
      have := H (edgeOf i) ((hM.edge_iff _).mpr ⟨i, rfl⟩)
        (fun h => by rw [hM.inf i, hc] at h; simp at h)
      rwa [hM.cap i c hc] at this
  · constructor
    · intro H x hx hs ht
      obtain ⟨v, rfl⟩ := (hM.node_iff x).mp hx
      rw [hM.inflow_eq, hM.outflow_eq]
      exact H v v.isLt (fun h => hs ((hM.src_nodeOf v).mpr h))
        (fun h => ht ((hM.snk_nodeOf v).mpr h))
    · intro H v hv hs ht
      have := H (nodeOf ⟨v, hv⟩) ((hM.node_iff _).mpr ⟨_, rfl⟩)
        (fun h => hs ((hM.src_nodeOf _).mp h)) (fun h => ht ((hM.snk_nodeOf _).mp h))
      rwa [hM.inflow_eq, hM.outflow_eq] at this

theorem value_eq (F : A → ℝ) : N.value F = Problem.value I (F ∘ edgeOf) := by
  have hset : {s | N.src s} = {nodeOf ⟨I.source, hM.wf.1⟩} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hM.src]
    constructor
    · rintro ⟨v, rfl, hv⟩
      congr
      exact Fin.ext hv
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  unfold Net.value
  rw [hset, finsum_mem_singleton, hM.inflow_eq, hM.outflow_eq]
  rfl

theorem exists_comp (f : Problem.Flow I) : ∃ F : A → ℝ, F ∘ edgeOf = f :=
  ⟨Function.extend edgeOf f 0, funext fun i => hM.edge_inj.extend_apply f 0 i⟩

theorem isMaxFlow_iff (F : A → ℝ) : Problem.IsMaxFlow I (F ∘ edgeOf) ↔ N.IsMaxFlow F := by
  unfold Problem.IsMaxFlow Net.IsMaxFlow
  refine and_congr (hM.isFlow_iff F) ⟨fun H G hG => ?_, fun H g hg => ?_⟩
  · rw [hM.value_eq, hM.value_eq]
    exact H _ ((hM.isFlow_iff G).mpr hG)
  · obtain ⟨G, rfl⟩ := hM.exists_comp g
    rw [← hM.value_eq, ← hM.value_eq]
    exact H G ((hM.isFlow_iff G).mp hg)

theorem isActive_iff (F : A → ℝ) (v : Fin I.numNodes) :
    Problem.IsActive I (F ∘ edgeOf) v ↔ N.IsActive F (nodeOf v) := by
  unfold Problem.IsActive Net.IsActive
  rw [hM.inflow_eq, hM.outflow_eq]

open Classical in
theorem ncard_active (F : A → ℝ) :
    {x | N.node x ∧ N.IsActive F x}.ncard =
      (Finset.univ.filter fun v : Fin I.numNodes => Problem.IsActive I (F ∘ edgeOf) v).card := by
  have hset : {x | N.node x ∧ N.IsActive F x} =
      nodeOf '' ↑(Finset.univ.filter fun v : Fin I.numNodes =>
        Problem.IsActive I (F ∘ edgeOf) v) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, ha⟩
      obtain ⟨v, rfl⟩ := (hM.node_iff x).mp hx
      exact ⟨v, (hM.isActive_iff F v).mpr ha, rfl⟩
    · rintro ⟨v, ha, rfl⟩
      exact ⟨(hM.node_iff _).mpr ⟨v, rfl⟩, (hM.isActive_iff F v).mp ha⟩
  rw [hset, Set.ncard_image_of_injective _ hM.node_inj, Set.ncard_coe_finset]

end Matches

open Classical in
theorem exists_cover_iff (f : Problem.Flow I) :
    (∃ S : Finset ℕ, S.card ≤ I.κ ∧ ∀ v < I.numNodes, Problem.IsActive I f v → v ∈ S) ↔
      (Finset.univ.filter fun v : Fin I.numNodes => Problem.IsActive I f v).card ≤ I.κ := by
  constructor
  · rintro ⟨S, hS, hcov⟩
    refine le_trans ?_ hS
    rw [← Finset.card_map Fin.valEmbedding]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact hcov w w.isLt (Finset.mem_filter.mp hw).2
  · intro h
    refine ⟨(Finset.univ.filter fun v : Fin I.numNodes => Problem.IsActive I f v).map
      Fin.valEmbedding, by rwa [Finset.card_map], fun v hv ha => ?_⟩
    exact Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

/-- **The bridge**: a concrete instance is a yes-instance exactly when a network matching
it is one. -/
theorem Matches.isYes_iff (hM : Matches N I nodeOf edgeOf) : Problem.IsYes I ↔ N.Yes := by
  classical
  unfold Problem.IsYes Net.Yes
  rw [and_iff_right hM.wf]
  constructor
  · rintro ⟨f, hf, hcov⟩
    obtain ⟨F, rfl⟩ := hM.exists_comp f
    refine ⟨F, (hM.isMaxFlow_iff F).mp hf, ?_⟩
    rw [hM.ncard_active]
    have h := (exists_cover_iff _).mp hcov
    exact (hM.kap _ (le_trans (Finset.card_le_univ _) (by simp))).mp h
  · rintro ⟨F, hF, hc⟩
    refine ⟨F ∘ edgeOf, (hM.isMaxFlow_iff F).mpr hF, (exists_cover_iff _).mpr ?_⟩
    rw [hM.ncard_active] at hc
    exact (hM.kap _ (le_trans (Finset.card_le_univ _) (by simp))).mpr hc

end Bridge

/-! ### The encoding -/

/-- The universe encoding an instance: its vertices, its edges (by list position), and
`Problem.size I` bit positions. -/
abbrev EncUniv (I : Problem.Instance) : Type :=
  Fin I.numNodes ⊕ (Fin I.edges.length ⊕ Fin (Problem.size I))

/-- The place of an element in the order of the encoded structure: the vertices by index,
then the edges by list position, then the bit positions by index. -/
def encRank (I : Problem.Instance) : EncUniv I → ℕ
  | .inl v => v
  | .inr (.inl i) => I.numNodes + i
  | .inr (.inr p) => I.numNodes + I.edges.length + p

/-- The encoder. Vertex `v` is a vertex, the source if `v = I.source`, the sink if
`v = I.sink`, and is marked `kappa` if `v < I.κ` (so that `min I.κ I.numNodes` vertices
are marked). Edge `i` (the `i`-th entry `(u, w, c)` of the list) is an edge with tail the
vertex `u` and head the vertex `w` (when these are vertices); it is marked infinite when
`c = none`, and when `c = some k` it has `bit` to exactly the positions `p` such that
bit `p` of `k` is `1`. The order `le` compares `encRank`. -/
def encRel (I : Problem.Instance) {k : ℕ} (R : Spec.L.Relations k) (x : Fin k → EncUniv I) :
    Bool :=
  match k, R with
  | _, .node => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .edge => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .tail => match x 0, x 1 with
    | .inr (.inl i), .inl v => decide ((I.edges.get i).1 = v)
    | _, _ => false
  | _, .head => match x 0, x 1 with
    | .inr (.inl i), .inl v => decide ((I.edges.get i).2.1 = v)
    | _, _ => false
  | _, .src => match x 0 with
    | .inl v => decide ((v : ℕ) = I.source)
    | _ => false
  | _, .snk => match x 0 with
    | .inl v => decide ((v : ℕ) = I.sink)
    | _ => false
  | _, .inf => match x 0 with
    | .inr (.inl i) => decide ((I.edges.get i).2.2 = none)
    | _ => false
  | _, .bit => match x 0, x 1 with
    | .inr (.inl i), .inr (.inr p) => ((I.edges.get i).2.2.getD 0).testBit p
    | _, _ => false
  | _, .le => decide (encRank I (x 0) ≤ encRank I (x 1))
  | _, .kappa => match x 0 with
    | .inl v => decide ((v : ℕ) < I.κ)
    | _ => false

theorem one_le_edgeSize (e : Problem.Edge) : 1 ≤ Problem.edgeSize e := by
  unfold Problem.edgeSize Problem.bitLength
  omega

theorem length_le_size (I : Problem.Instance) : I.edges.length ≤ Problem.size I := by
  have h := List.length_le_sum_of_one_le (I.edges.map Problem.edgeSize)
    (fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      exact one_le_edgeSize e)
  rw [List.length_map] at h
  unfold Problem.size
  omega

/-- The encoding of MinNodeMaxFlow instances, of declared size `Problem.size`. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel I R x
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have h1 := length_le_size I
    have h2 : I.numNodes ≤ Problem.size I := by unfold Problem.size; omega
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

section Encoded

variable {I : Problem.Instance}

/-- The vertex `v` of an encoded instance. -/
def nodePt (I : Problem.Instance) (v : Fin I.numNodes) : encoding.Univ I := Sum.inl v
/-- The edge at list position `i` of an encoded instance. -/
def edgePt (I : Problem.Instance) (i : Fin I.edges.length) : encoding.Univ I :=
  Sum.inr (Sum.inl i)
/-- The bit position `p` of an encoded instance. -/
def posPt (I : Problem.Instance) (p : Fin (Problem.size I)) : encoding.Univ I :=
  Sum.inr (Sum.inr p)

theorem pt_cases (x : encoding.Univ I) :
    (∃ v, x = nodePt I v) ∨ (∃ i, x = edgePt I i) ∨ ∃ p, x = posPt I p := by
  rcases x with v | i | p
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

theorem nodePt_injective : Function.Injective (nodePt I) := fun _ _ h => Sum.inl_injective h
theorem edgePt_injective : Function.Injective (edgePt I) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
theorem posPt_injective : Function.Injective (posPt I) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

@[simp] theorem nodePt_inj {v w : Fin I.numNodes} : nodePt I v = nodePt I w ↔ v = w :=
  nodePt_injective.eq_iff
@[simp] theorem edgePt_inj {i j : Fin I.edges.length} : edgePt I i = edgePt I j ↔ i = j :=
  edgePt_injective.eq_iff
@[simp] theorem posPt_inj {p q : Fin (Problem.size I)} : posPt I p = posPt I q ↔ p = q :=
  posPt_injective.eq_iff
@[simp] theorem nodePt_ne_edgePt (v : Fin I.numNodes) (i : Fin I.edges.length) :
    nodePt I v ≠ edgePt I i := by
  intro h; cases h
@[simp] theorem nodePt_ne_posPt (v : Fin I.numNodes) (p : Fin (Problem.size I)) :
    nodePt I v ≠ posPt I p := by
  intro h; cases h
@[simp] theorem edgePt_ne_posPt (i : Fin I.edges.length) (p : Fin (Problem.size I)) :
    edgePt I i ≠ posPt I p := by
  intro h; cases h
@[simp] theorem edgePt_ne_nodePt (v : Fin I.numNodes) (i : Fin I.edges.length) :
    edgePt I i ≠ nodePt I v := by
  intro h; cases h
@[simp] theorem posPt_ne_nodePt (v : Fin I.numNodes) (p : Fin (Problem.size I)) :
    posPt I p ≠ nodePt I v := by
  intro h; cases h
@[simp] theorem posPt_ne_edgePt (i : Fin I.edges.length) (p : Fin (Problem.size I)) :
    posPt I p ≠ edgePt I i := by
  intro h; cases h

theorem relMap_enc {k : ℕ} (R : Spec.L.Relations k) (x : Fin k → encoding.Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

theorem enc_node (x : encoding.Univ I) : MFNode x ↔ ∃ v, x = nodePt I v := by
  rw [MFNode, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_edge (x : encoding.Univ I) : MFEdge x ↔ ∃ i, x = edgePt I i := by
  rw [MFEdge, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_pos (x : encoding.Univ I) : MFPos x ↔ ∃ p, x = posPt I p := by
  rw [MFPos, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_tail (x y : encoding.Univ I) : MFTail x y ↔
    ∃ i v, x = edgePt I i ∧ y = nodePt I v ∧ (I.edges.get i).1 = v := by
  rw [MFTail, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases y with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const,
      exists_and_left, true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_head (x y : encoding.Univ I) : MFHead x y ↔
    ∃ i v, x = edgePt I i ∧ y = nodePt I v ∧ (I.edges.get i).2.1 = v := by
  rw [MFHead, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases y with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const,
      exists_and_left, true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_src (x : encoding.Univ I) : MFSrc x ↔ ∃ v, x = nodePt I v ∧ (v : ℕ) = I.source := by
  rw [MFSrc, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_snk (x : encoding.Univ I) : MFSnk x ↔ ∃ v, x = nodePt I v ∧ (v : ℕ) = I.sink := by
  rw [MFSnk, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_inf (x : encoding.Univ I) :
    MFInf x ↔ ∃ i, x = edgePt I i ∧ (I.edges.get i).2.2 = none := by
  rw [MFInf, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_bit (x y : encoding.Univ I) : MFBit x y ↔
    ∃ i p, x = edgePt I i ∧ y = posPt I p ∧ ((I.edges.get i).2.2.getD 0).testBit p = true := by
  rw [MFBit, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases y with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const,
      exists_and_left, true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem enc_le (x y : encoding.Univ I) : MFLe x y ↔ encRank I x ≤ encRank I y := by
  rw [MFLe, relMap_enc]
  simp [encRel]

theorem enc_kappa (x : encoding.Univ I) : MFKappa x ↔ ∃ v, x = nodePt I v ∧ (v : ℕ) < I.κ := by
  rw [MFKappa, relMap_enc]
  rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
      edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
      and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const, exists_and_left,
      true_and, and_true] <;>
    simp [nodePt, edgePt, posPt, encRel]

theorem encRank_injective : Function.Injective (encRank I) := by
  intro x y h
  rcases x with v | i | p <;> rcases y with w | j | q <;> simp [encRank] at h ⊢ <;> omega

theorem get_mem_edges (i : Fin I.edges.length) : I.edges.get i ∈ I.edges := List.get_mem _ _

theorem enc_WF (h : Problem.WellFormed I) : WF (encoding.Univ I) := by
  obtain ⟨hs, ht, hst, he⟩ := h
  refine ⟨⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_, fun x y => ?_⟩,
    fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact (enc_le x x).mpr le_rfl
  · rw [enc_le] at *
    exact le_trans hxy hyz
  · rw [enc_le] at *
    exact encRank_injective (le_antisymm hxy hyx)
  · rw [enc_le, enc_le]
    exact le_total _ _
  · rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
      simp only [enc_node, enc_edge, enc_pos, enc_src, enc_snk, enc_inf, enc_kappa,
        nodePt_inj, edgePt_inj, posPt_inj, nodePt_ne_edgePt, nodePt_ne_posPt,
        edgePt_ne_posPt, edgePt_ne_nodePt, posPt_ne_nodePt, posPt_ne_edgePt, false_and,
        and_false, exists_false, exists_eq', exists_eq_left, exists_eq_left', exists_const,
        exists_and_left, true_and, and_true]
    all_goals simp
    all_goals omega
  · rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
      simp [enc_node, enc_edge, enc_pos, enc_src, enc_snk, enc_tail, enc_head, enc_bit]
    all_goals simp only [Fin.ext_iff]
    all_goals omega
  · rcases pt_cases x with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
      rcases pt_cases z with ⟨w', rfl⟩ | ⟨j', rfl⟩ | ⟨q', rfl⟩ <;>
      simp [enc_node, enc_edge, enc_pos, enc_src, enc_snk, enc_tail, enc_head, enc_bit]
    all_goals simp only [Fin.ext_iff]
    all_goals omega
  · obtain ⟨i, rfl⟩ := (enc_edge x).mp hx
    exact ⟨nodePt I ⟨_, (he _ (get_mem_edges i)).1⟩, (enc_tail _ _).mpr ⟨i, _, rfl, rfl, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := (enc_edge x).mp hx
    exact ⟨nodePt I ⟨_, (he _ (get_mem_edges i)).2⟩, (enc_head _ _).mpr ⟨i, _, rfl, rfl, rfl⟩⟩
  · exact ⟨nodePt I ⟨_, hs⟩, (enc_src _).mpr ⟨_, rfl, rfl⟩⟩
  · exact ⟨nodePt I ⟨_, ht⟩, (enc_snk _).mpr ⟨_, rfl, rfl⟩⟩

theorem wellFormed_of_enc_WF (h : WF (encoding.Univ I)) : Problem.WellFormed I := by
  obtain ⟨-, hu, -, -, htl, hhd, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  obtain ⟨v, rfl, hv⟩ := (enc_src s).mp hs
  obtain ⟨w, rfl, hw⟩ := (enc_snk t).mp ht
  refine ⟨hv ▸ v.isLt, hw ▸ w.isLt, fun heq => ?_, fun e he => ?_⟩
  · have h1 : MFSrc (nodePt I v) := (enc_src _).mpr ⟨v, rfl, hv⟩
    have h2 : MFSnk (nodePt I v) := (enc_snk _).mpr ⟨v, rfl, hv.trans heq⟩
    exact (hu (nodePt I v)).2.2.2.2.2.2.1 ⟨h1, h2⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨y, hy⟩ := htl (edgePt I i) ((enc_edge _).mpr ⟨i, rfl⟩)
    obtain ⟨y', hy'⟩ := hhd (edgePt I i) ((enc_edge _).mpr ⟨i, rfl⟩)
    obtain ⟨i₁, u₁, h₁, -, hu₁⟩ := (enc_tail _ _).mp hy
    obtain ⟨i₂, u₂, h₂, -, hu₂⟩ := (enc_head _ _).mp hy'
    rw [edgePt_inj] at h₁ h₂
    subst h₁ h₂
    exact ⟨hu₁ ▸ u₁.isLt, hu₂ ▸ u₂.isLt⟩

theorem size_lt_two_pow {i : Fin I.edges.length} {c : ℕ} (hc : (I.edges.get i).2.2 = some c) :
    c < 2 ^ Problem.size I := by
  refine Nat.size_le.mp ?_
  have hmem : Problem.edgeSize (I.edges.get i) ∈ I.edges.map Problem.edgeSize :=
    List.mem_map_of_mem (get_mem_edges i)
  have hle := List.le_sum_of_mem hmem
  have h1 : Nat.size c ≤ Problem.bitLength c := le_max_right _ _
  have h2 : Problem.capSize (I.edges.get i).2.2 = 1 + Problem.bitLength c := by rw [hc]; rfl
  have h3 : Problem.edgeSize (I.edges.get i) = Problem.bitLength (I.edges.get i).1 +
      Problem.bitLength (I.edges.get i).2.1 + Problem.capSize (I.edges.get i).2.2 := rfl
  unfold Problem.size
  omega

theorem binEnum_posPt : BinEnum (MFLe (A := encoding.Univ I)) MFPos (posPt I) where
  injective := posPt_injective
  posn_iff q := by
    rw [enc_pos]
  le_iff p q := by
    rw [enc_le]
    simp only [posPt, encRank, Fin.le_def]
    omega

theorem ncard_kappa : {x : encoding.Univ I | MFKappa x}.ncard = min I.κ I.numNodes := by
  have hset : {x : encoding.Univ I | MFKappa x} =
      nodePt I '' initSeg I.numNodes (min I.κ I.numNodes) := by
    ext x
    simp only [Set.mem_ofPred_eq, enc_kappa, Set.mem_image, initSeg]
    constructor
    · rintro ⟨v, rfl, hv⟩
      refine ⟨v, ?_, rfl⟩
      change (v : ℕ) < min I.κ I.numNodes
      have := v.isLt
      omega
    · rintro ⟨v, hv, rfl⟩
      change (v : ℕ) < min I.κ I.numNodes at hv
      exact ⟨v, rfl, by omega⟩
  rw [hset, Set.ncard_image_of_injective _ nodePt_injective,
    ncard_initSeg _ _ (min_le_right _ _)]

/-- An encoded well-formed instance matches its own encoding. -/
theorem enc_matches (h : Problem.WellFormed I) :
    Matches (netOf (encoding.Univ I)) I (nodePt I) (edgePt I) where
  wf := h
  node_inj := nodePt_injective
  node_iff x := by
    change MFNode x ↔ _
    rw [enc_node]
    exact exists_congr fun _ => eq_comm
  edge_inj := edgePt_injective
  edge_iff x := by
    change MFEdge x ↔ _
    rw [enc_edge]
    exact exists_congr fun _ => eq_comm
  tail i v := by
    change MFTail _ _ ↔ _
    rw [enc_tail]
    simp
  head i v := by
    change MFHead _ _ ↔ _
    rw [enc_head]
    simp
  src x := by
    change MFSrc x ↔ _
    rw [enc_src]
    exact exists_congr fun _ => and_congr_left' eq_comm
  snk x := by
    change MFSnk x ↔ _
    rw [enc_snk]
    exact exists_congr fun _ => and_congr_left' eq_comm
  inf i := by
    change MFInf _ ↔ _
    rw [enc_inf]
    simp
  cap i c hc := by
    change binNum MFLe MFPos (MFBit (edgePt I i)) = c
    refine binEnum_posPt.binNum_eq_of_testBit c (size_lt_two_pow hc) _ fun p => ?_
    have hc' : I.edges[(i : ℕ)].2.2 = some c := hc
    rw [enc_bit]
    simp [hc']
  kap k hk := by
    change k ≤ I.κ ↔ k ≤ {x : encoding.Univ I | MFKappa x}.ncard
    rw [ncard_kappa]
    omega

end Encoded

/-- **Faithfulness**: a concrete instance is a yes-instance exactly when its encoding is
well formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  change Problem.IsYes I ↔ wellFormed (encoding.Univ I) ∧ Holds (encoding.Univ I)
  rw [wellFormed_iff]
  constructor
  · intro hy
    exact ⟨enc_WF hy.1, Finite.of_fintype _, ((enc_matches hy.1).isYes_iff).mp hy⟩
  · rintro ⟨hW, -, hY⟩
    exact ((enc_matches (wellFormed_of_enc_WF hW)).isYes_iff).mpr hY

/-! ### The decoding -/

section Decoder

section Instances

variable (S : FinPresentation Spec.L)

instance : DecidablePred (MFNode (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfNode ![a] = true))
instance : DecidablePred (MFEdge (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfEdge ![a] = true))
instance : DecidablePred (MFPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfPos ![a] = true))
instance : DecidablePred (MFSrc (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfSrc ![a] = true))
instance : DecidablePred (MFSnk (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfSnk ![a] = true))
instance : DecidablePred (MFInf (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfInf ![a] = true))
instance : DecidablePred (MFKappa (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mfKappa ![a] = true))
instance : DecidableRel (MFTail (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mfTail ![a, b] = true))
instance : DecidableRel (MFHead (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mfHead ![a, b] = true))
instance : DecidableRel (MFBit (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mfBit ![a, b] = true))
instance : DecidableRel (MFLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mfLe ![a, b] = true))

set_option synthInstance.maxSize 2048 in
instance decidableWF : Decidable (WF (Fin S.card)) := by
  unfold WF IsLinOrd
  infer_instance

end Instances

/-- The vertices of a presentation, in increasing order; vertex number `k` of the decoded
instance is the `k`-th of them. -/
def nodesL (S : FinPresentation Spec.L) : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => decide (MFNode x)

/-- The edges of a presentation, in increasing order; they are listed in this order in the
decoded instance. -/
def edgesL (S : FinPresentation Spec.L) : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => decide (MFEdge x)

/-- The number of bit positions strictly below `p`. -/
def rankB (S : FinPresentation Spec.L) (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => MFPos q ∧ MFLe q p ∧ q ≠ p).card

/-- The capacity of an element: infinite (`none`) if it is marked `inf`, and otherwise the
sum of `2 ^ rankB p` over the bit positions `p` with `bit e p`. -/
def capB (S : FinPresentation Spec.L) (e : Fin S.card) : Option ℕ :=
  if MFInf e then none
  else some (∑ p ∈ Finset.univ.filter (fun p => MFPos p ∧ MFBit e p), 2 ^ rankB S p)

/-- The decoded edge of an element: the index of its tail among the vertices, the index of
its head, and its capacity. -/
def decEdge (S : FinPresentation Spec.L) (e : Fin S.card) : Problem.Edge :=
  ((nodesL S).findIdx fun v => decide (MFTail e v),
    (nodesL S).findIdx fun v => decide (MFHead e v), capB S e)

/-- The instance read off a presentation: the vertices and edges listed in increasing
order, the source and the sink by their index among the vertices, and `κ` the number of
elements marked `kappa`. -/
def decInst (S : FinPresentation Spec.L) : Problem.Instance where
  numNodes := (nodesL S).length
  edges := (edgesL S).map (decEdge S)
  source := (nodesL S).findIdx fun v => decide (MFSrc v)
  sink := (nodesL S).findIdx fun v => decide (MFSnk v)
  κ := (Finset.univ.filter fun x : Fin S.card => MFKappa x).card

/-- The decoder: the instance read off a presentation satisfying `WF`, `none` otherwise. -/
def decode (S : FinPresentation Spec.L) : Option Problem.Instance :=
  if WF (Fin S.card) then some (decInst S) else none

theorem binNum_eq_finsetSum {A : Type} [Fintype A] [DecidableEq A] {Le : A → A → Prop}
    [DecidableRel Le] {Posn : A → Prop} [DecidablePred Posn] (b : A → Prop) [DecidablePred b] :
    binNum Le Posn b = ∑ p ∈ Finset.univ.filter (fun p => Posn p ∧ b p),
      2 ^ (Finset.univ.filter fun q => Posn q ∧ Le q p ∧ q ≠ p).card := by
  rw [binNum, show {p | Posn p ∧ b p} = ↑(Finset.univ.filter fun p => Posn p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, show {q | Posn q ∧ Le q p ∧ q ≠ p} =
    ↑(Finset.univ.filter fun q => Posn q ∧ Le q p ∧ q ≠ p) by ext q; simp, Set.ncard_coe_finset]

theorem findIdx_eq_iff {α : Type} (l : List α) (p : α → Bool) (j : Fin l.length)
    (hj : p (l.get j) = true) (huniq : ∀ k : Fin l.length, p (l.get k) = true → k = j)
    (v : Fin l.length) : l.findIdx p = (v : ℕ) ↔ v = j := by
  have hf : l.findIdx p = j := by
    refine (List.findIdx_eq j.isLt).mpr ⟨hj, fun k hk => ?_⟩
    by_contra hpk
    have := huniq ⟨k, lt_trans hk j.isLt⟩ (by simpa using hpk)
    rw [Fin.ext_iff] at this
    simp only at this
    omega
  rw [hf, Fin.ext_iff, eq_comm]

section Sound

variable {S : FinPresentation Spec.L}

theorem mem_nodesL {x : Fin S.card} : x ∈ nodesL S ↔ MFNode x := by
  simp [nodesL]

theorem mem_edgesL {x : Fin S.card} : x ∈ edgesL S ↔ MFEdge x := by
  simp [edgesL]

theorem nodesL_injective : Function.Injective (nodesL S).get :=
  List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)

theorem edgesL_injective : Function.Injective (edgesL S).get :=
  List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)

/-- The index among the vertices of the unique vertex satisfying `p`. -/
theorem findIdx_nodesL_iff (p : Fin S.card → Prop) [DecidablePred p] (hex : ∃ x, p x)
    (hnode : ∀ x, p x → MFNode x) (huniq : ∀ x y, p x → p y → x = y)
    (v : Fin (nodesL S).length) :
    (nodesL S).findIdx (fun w => decide (p w)) = (v : ℕ) ↔ p ((nodesL S).get v) := by
  obtain ⟨x, hx⟩ := hex
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (mem_nodesL.mpr (hnode x hx))
  rw [findIdx_eq_iff _ _ j (decide_eq_true hx) fun k hk =>
    nodesL_injective (huniq _ _ (of_decide_eq_true hk) hx)]
  exact ⟨fun h => h ▸ hx, fun h => nodesL_injective (huniq _ _ h hx)⟩

theorem findIdx_nodesL_lt (p : Fin S.card → Prop) [DecidablePred p] (hex : ∃ x, p x)
    (hnode : ∀ x, p x → MFNode x) :
    (nodesL S).findIdx (fun w => decide (p w)) < (nodesL S).length := by
  obtain ⟨x, hx⟩ := hex
  exact List.findIdx_lt_length_of_exists ⟨x, mem_nodesL.mpr (hnode x hx), decide_eq_true hx⟩

/-- The edges of the decoded instance, as elements of the presentation. -/
def edgeOfD (S : FinPresentation Spec.L) (i : Fin (decInst S).edges.length) : Fin S.card :=
  (edgesL S).get ⟨i.1, by simpa [decInst] using i.2⟩

theorem decInst_edges_get (i : Fin (decInst S).edges.length) :
    (decInst S).edges.get i = decEdge S (edgeOfD S i) := by
  rw [List.get_eq_getElem]
  simp [decInst, edgeOfD]

variable (hW : WF (Fin S.card))
include hW

theorem dec_tail_iff (e : Fin S.card) (he : MFEdge e) (v : Fin (nodesL S).length) :
    (nodesL S).findIdx (fun w => decide (MFTail e w)) = (v : ℕ) ↔
      MFTail e ((nodesL S).get v) :=
  findIdx_nodesL_iff _ (hW.2.2.2.2.1 e he) (fun y hy => ((hW.2.2.1 e y).1 hy).2)
    (fun y z hy hz => (hW.2.2.2.1 e y z).1 hy hz) v

theorem dec_head_iff (e : Fin S.card) (he : MFEdge e) (v : Fin (nodesL S).length) :
    (nodesL S).findIdx (fun w => decide (MFHead e w)) = (v : ℕ) ↔
      MFHead e ((nodesL S).get v) :=
  findIdx_nodesL_iff _ (hW.2.2.2.2.2.1 e he) (fun y hy => ((hW.2.2.1 e y).2.1 hy).2)
    (fun y z hy hz => (hW.2.2.2.1 e y z).2 hy hz) v

theorem dec_src_iff (v : Fin (nodesL S).length) :
    (nodesL S).findIdx (fun w => decide (MFSrc w)) = (v : ℕ) ↔ MFSrc ((nodesL S).get v) :=
  findIdx_nodesL_iff _ hW.2.2.2.2.2.2.1 (fun y hy => (hW.2.1 y).2.2.2.2.1 hy)
    (fun y z hy hz => (hW.2.2.1 y z).2.2.2.1 hy hz) v

theorem dec_snk_iff (v : Fin (nodesL S).length) :
    (nodesL S).findIdx (fun w => decide (MFSnk w)) = (v : ℕ) ↔ MFSnk ((nodesL S).get v) :=
  findIdx_nodesL_iff _ hW.2.2.2.2.2.2.2 (fun y hy => (hW.2.1 y).2.2.2.2.2.1 hy)
    (fun y z hy hz => (hW.2.2.1 y z).2.2.2.2 hy hz) v

theorem dec_wellFormed : Problem.WellFormed (decInst S) := by
  have hs := findIdx_nodesL_lt (S := S) _ hW.2.2.2.2.2.2.1 (fun y hy => (hW.2.1 y).2.2.2.2.1 hy)
  have ht := findIdx_nodesL_lt (S := S) _ hW.2.2.2.2.2.2.2
    (fun y hy => (hW.2.1 y).2.2.2.2.2.1 hy)
  refine ⟨hs, ht, fun heq => ?_, fun e he => ?_⟩
  · have h1 := (dec_src_iff hW ⟨_, hs⟩).mp rfl
    have h2 := (dec_snk_iff hW ⟨_, ht⟩).mp rfl
    have : (⟨_, hs⟩ : Fin (nodesL S).length) = ⟨_, ht⟩ := Fin.ext heq
    rw [this] at h1
    exact (hW.2.1 _).2.2.2.2.2.2.1 ⟨h1, h2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have hxe := mem_edgesL.mp hx
    exact ⟨findIdx_nodesL_lt _ (hW.2.2.2.2.1 x hxe) (fun y hy => ((hW.2.2.1 x y).1 hy).2),
      findIdx_nodesL_lt _ (hW.2.2.2.2.2.1 x hxe) (fun y hy => ((hW.2.2.1 x y).2.1 hy).2)⟩

/-- A presentation satisfying `WF` matches its decoded instance. -/
theorem dec_matches :
    Matches (netOf (Fin S.card)) (decInst S) (nodesL S).get (edgeOfD S) where
  wf := dec_wellFormed hW
  node_inj := nodesL_injective
  node_iff x := by
    change MFNode x ↔ _
    rw [← mem_nodesL, List.mem_iff_get]
    rfl
  edge_inj i j h := by
    have := edgesL_injective h
    simp only [Fin.ext_iff] at this ⊢
    exact this
  edge_iff x := by
    change MFEdge x ↔ _
    rw [← mem_edgesL, List.mem_iff_get]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k.1, by simp [decInst]⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  tail i v := by
    change MFTail _ _ ↔ _
    rw [decInst_edges_get]
    exact (dec_tail_iff hW _ (mem_edgesL.mp (List.get_mem _ _)) v).symm
  head i v := by
    change MFHead _ _ ↔ _
    rw [decInst_edges_get]
    exact (dec_head_iff hW _ (mem_edgesL.mp (List.get_mem _ _)) v).symm
  src x := by
    change MFSrc x ↔ _
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := List.mem_iff_get.mp (mem_nodesL.mpr ((hW.2.1 x).2.2.2.2.1 hx))
      exact ⟨v, rfl, ((dec_src_iff hW v).mpr hx).symm⟩
    · rintro ⟨v, rfl, hv⟩
      exact (dec_src_iff hW v).mp hv.symm
  snk x := by
    change MFSnk x ↔ _
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := List.mem_iff_get.mp (mem_nodesL.mpr ((hW.2.1 x).2.2.2.2.2.1 hx))
      exact ⟨v, rfl, ((dec_snk_iff hW v).mpr hx).symm⟩
    · rintro ⟨v, rfl, hv⟩
      exact (dec_snk_iff hW v).mp hv.symm
  inf i := by
    change MFInf _ ↔ _
    rw [decInst_edges_get]
    simp only [decEdge, capB]
    split_ifs with h <;> simp [h]
  cap i c hc := by
    change binNum MFLe MFPos (MFBit (edgeOfD S i)) = c
    rw [decInst_edges_get] at hc
    simp only [decEdge, capB] at hc
    split_ifs at hc with h
    rw [Option.some.injEq] at hc
    rw [← hc, binNum_eq_finsetSum]
    rfl
  kap k hk := by
    change k ≤ (Finset.univ.filter fun x : Fin S.card => MFKappa x).card ↔
      k ≤ {x : Fin S.card | MFKappa x}.ncard
    rw [show {x : Fin S.card | MFKappa x} =
      ↑(Finset.univ.filter fun x : Fin S.card => MFKappa x) by ext; simp,
      Set.ncard_coe_finset]

end Sound

theorem decode_sound (S : FinPresentation Spec.L) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with hW
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ ↔ Holds (Fin S.card)
    rw [Holds, and_iff_right (Finite.of_fintype _)]
    exact (dec_matches hW).isYes_iff
  · simp at hi

theorem decode_total (S : FinPresentation Spec.L) (_hpos : 0 < S.card)
    (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  unfold decode
  split_ifs with h
  · rfl
  · exact absurd (wellFormed_iff.mp hW) h

end Decoder

/-- The computable decoding of well-formed structures into concrete instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Proposition 9: MinNodeMaxFlow, on well-formed structures, is NP-complete. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
