import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Hierarchy

/-!
# `RES_set(aa)` on finite structures

The decision problem of `Problem.lean` (given a set graph database `D` over the
alphabet `{a}` and `k ∈ ℕ`, is `RES_set(Q_{aa}, D) ≤ k`?) stated over finite
structures of a relational vocabulary, together with

* `Spec.encoding`: a computable, size-honest encoding of concrete instances;
* `Spec.wfSentence`: the first-order well-formedness condition;
* `Spec.faithful`: the encoding is faithful for `wellFormed ⊓ problem`;
* `Spec.decoding`: a computable decoding of structures into concrete instances.

An instance `(D, k)` is encoded on a three-sorted universe:

* one *node* element per node of the active domain of `D`, with a binary
  `edge` relation holding of `(u, v)` iff `u -a-> v` is a fact of `D`;
* `w` *position* elements, `w` being the largest binary length of a node
  identifier, linearly ordered by `lt`, with `bit(u, p)` iff bit number `p`
  of the identifier of `u` is `1` (so identifiers are written in binary);
* `min k (size (D, k))` *token* elements: the bound `k`, capped by the size
  of the instance, written in unary as the cardinality of the token sort.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- The relational vocabulary of encoded `RES_set(aa)` instances. -/
fo_language L with rs where
  /-- `node a`: `a` is a node of the database. -/
  node : 1
  /-- `pos a`: `a` is a bit position of node identifiers. -/
  pos : 1
  /-- `tok a`: `a` is a token; the number of tokens is the bound `k`. -/
  tok : 1
  /-- `edge a b`: the fact `a -a-> b` is in the database. -/
  edge : 2
  /-- `bit a p`: bit number `p` of the identifier of node `a` is `1`. -/
  bit : 2
  /-- `lt p q`: position `p` is less significant than position `q`. -/
  lt : 2

fo_predicates Spec.L rs

/-! ### The problem on structures -/

section Cut

variable {α : Type*}

/-- `CutWithin E k`: some finite set `C` of `E`-edges, of at most `k` edges,
meets every pair of consecutive edges `x → y → z` of `E`, i.e. removing `C`
from `E` leaves no walk of length `2`. -/
def CutWithin (E : α → α → Prop) (k : ℕ) : Prop :=
  ∃ C : Set (α × α), C.Finite ∧ (∀ p ∈ C, E p.1 p.2) ∧
    (∀ x y z, E x y → E y z → (x, y) ∈ C ∨ (y, z) ∈ C) ∧ C.ncard ≤ k

/-- `CutWithin` transports along an injection `f` that reflects and preserves
the relation, provided every edge of the target has both ends in the range
of `f`. -/
theorem cutWithin_map {β : Type*} (f : α → β) (hf : Function.Injective f)
    {E : α → α → Prop} {E' : β → β → Prop} (hE : ∀ x y, E x y ↔ E' (f x) (f y))
    (hrange : ∀ u v, E' u v → u ∈ Set.range f ∧ v ∈ Set.range f) (k : ℕ) :
    CutWithin E k ↔ CutWithin E' k := by
  have hF : Function.Injective (Prod.map f f) := hf.prodMap hf
  constructor
  · rintro ⟨C, hfin, hsub, hcov, hcard⟩
    refine ⟨Prod.map f f '' C, hfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hE _ _).mp (hsub p hp)
    · intro u v w huv hvw
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hrange u v huv
      obtain ⟨-, ⟨z, rfl⟩⟩ := hrange _ w hvw
      rcases hcov x y z ((hE _ _).mpr huv) ((hE _ _).mpr hvw) with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, rfl⟩
    · rwa [Set.ncard_image_of_injective _ hF]
  · rintro ⟨C, hfin, hsub, hcov, hcard⟩
    have hrg : C ⊆ Set.range (Prod.map f f) := by
      rintro ⟨u, v⟩ hp
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hrange u v (hsub _ hp)
      exact ⟨(x, y), rfl⟩
    refine ⟨Prod.map f f ⁻¹' C, hfin.preimage hF.injOn, ?_, ?_, ?_⟩
    · intro p hp
      exact (hE _ _).mpr (hsub _ hp)
    · intro x y z hxy hyz
      exact hcov _ _ _ ((hE _ _).mp hxy) ((hE _ _).mp hyz)
    · rwa [Set.ncard_preimage_of_injective_subset_range hF hrg]

/-- `CutWithin` is monotone in the bound. -/
theorem CutWithin.mono {E : α → α → Prop} {k k' : ℕ} (h : CutWithin E k) (hk : k ≤ k') :
    CutWithin E k' := by
  obtain ⟨C, hfin, hsub, hcov, hcard⟩ := h
  exact ⟨C, hfin, hsub, hcov, hcard.trans hk⟩

/-- Capping the bound by any number `s` of edges at least the number of edges
of `E` does not change `CutWithin`: all edges together always form a cut. -/
theorem cutWithin_min {E : α → α → Prop} (hfin : {p : α × α | E p.1 p.2}.Finite)
    {s : ℕ} (hs : {p : α × α | E p.1 p.2}.ncard ≤ s) (k : ℕ) :
    CutWithin E (min k s) ↔ CutWithin E k := by
  refine ⟨fun h => h.mono (min_le_left _ _), fun h => ?_⟩
  rcases le_total k s with hks | hsk
  · rwa [min_eq_left hks]
  · rw [min_eq_right hsk]
    exact ⟨_, hfin, fun p hp => hp, fun x y z hxy _ => Or.inl hxy, hs⟩

end Cut

/-- A structure is a yes-instance when it is finite and the `edge` relation
has a cut (a set of `edge` pairs meeting every walk of length `2`) of at most
as many pairs as there are tokens. -/
def HasSmallCut (A : Type) [Spec.L.Structure A] : Prop :=
  Finite A ∧ CutWithin (RSEdge (A := A)) {x : A | RSTok x}.ncard

/-- `HasSmallCut` transports along isomorphisms. -/
theorem hasSmallCut_iso {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]
    (e : A ≃[Spec.L] B) : HasSmallCut A ↔ HasSmallCut B := by
  unfold HasSmallCut
  have htok : {x : A | RSTok x}.ncard = {x : B | RSTok x}.ncard :=
    ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₁ e rsTok a
  rw [htok]
  exact and_congr e.toEquiv.finite_iff
    (cutWithin_map e e.toEquiv.injective (fun a b => relMap_equiv₂ e rsEdge a b)
      (fun u v _ => ⟨⟨e.symm u, by simp⟩, ⟨e.symm v, by simp⟩⟩) _)

/-- `RES_set(aa)` on finite structures: the `edge` relation can be cut, i.e.
made free of walks of length `2` by removing a set of `edge` pairs, removing
at most as many pairs as there are tokens. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => HasSmallCut A
  iso_invariant := fun e => hasSmallCut_iso e

/-! ### Well-formedness -/

/-- The well-formedness condition: the three sorts partition the universe,
`edge` relates nodes, `bit` relates nodes to positions, `lt` is a strict
linear order on the positions, distinct nodes have distinct bit vectors, the
most significant position is a `1` bit of some node (no leading positions),
and every node occurs in some fact. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  (fo% ∀ x, (rsNode(x) ∧ ¬ rsPos(x) ∧ ¬ rsTok(x)) ∨ (¬ rsNode(x) ∧ rsPos(x) ∧ ¬ rsTok(x)) ∨
      (¬ rsNode(x) ∧ ¬ rsPos(x) ∧ rsTok(x))) ⊓
  ((fo% ∀ x y, rsEdge(x, y) → rsNode(x) ∧ rsNode(y)) ⊓
  ((fo% ∀ x y, rsBit(x, y) → rsNode(x) ∧ rsPos(y)) ⊓
  ((fo% ∀ x y, rsLt(x, y) → rsPos(x) ∧ rsPos(y)) ⊓
  ((fo% ∀ x, ¬ rsLt(x, x)) ⊓
  ((fo% ∀ x y z, rsLt(x, y) ∧ rsLt(y, z) → rsLt(x, z)) ⊓
  ((fo% ∀ x y, rsPos(x) ∧ rsPos(y) → rsLt(x, y) ∨ x ≐ y ∨ rsLt(y, x)) ⊓
  ((fo% ∀ x y, rsNode(x) ∧ rsNode(y) ∧ ¬ x ≐ y →
      ∃ p, rsPos(p) ∧ ¬ (rsBit(x, p) ↔ rsBit(y, p))) ⊓
  ((fo% ∀ p, rsPos(p) → ∃ x q, rsBit(x, q) ∧ ¬ rsLt(q, p)) ⊓
  (fo% ∀ x, rsNode(x) → ∃ y, rsEdge(x, y) ∨ rsEdge(y, x))))))))))

/-- The well-formedness condition, as a Lean predicate on a structure. -/
structure WF (A : Type) [Spec.L.Structure A] : Prop where
  sorts : ∀ x : A, (RSNode x ∧ ¬RSPos x ∧ ¬RSTok x) ∨ (¬RSNode x ∧ RSPos x ∧ ¬RSTok x) ∨
    (¬RSNode x ∧ ¬RSPos x ∧ RSTok x)
  edge_sort : ∀ x y : A, RSEdge x y → RSNode x ∧ RSNode y
  bit_sort : ∀ x y : A, RSBit x y → RSNode x ∧ RSPos y
  lt_sort : ∀ x y : A, RSLt x y → RSPos x ∧ RSPos y
  lt_irrefl : ∀ x : A, ¬RSLt x x
  lt_trans : ∀ x y z : A, RSLt x y → RSLt y z → RSLt x z
  lt_total : ∀ x y : A, RSPos x → RSPos y → RSLt x y ∨ x = y ∨ RSLt y x
  bits_inj : ∀ x y : A, RSNode x → RSNode y → x ≠ y → ∃ p, RSPos p ∧ ¬(RSBit x p ↔ RSBit y p)
  top_used : ∀ p : A, RSPos p → ∃ x q, RSBit x q ∧ ¬RSLt q p
  node_active : ∀ x : A, RSNode x → ∃ y, RSEdge x y ∨ RSEdge y x

theorem realize_wfSentence {A : Type} [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  have h2 : ∀ a b c : A, (Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) : Fin 3 → A) 2 = c :=
    fun _ _ _ => rfl
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, h2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, h4, h5, fun x y z hxy hyz => h6 x y z ⟨hxy, hyz⟩,
      fun x y hx hy => h7 x y ⟨hx, hy⟩, fun x y hx hy hne => h8 x y ⟨hx, hy, hne⟩, h9, h10⟩
  · intro h
    exact ⟨h.sorts, h.edge_sort, h.bit_sort, h.lt_sort, h.lt_irrefl,
      fun x y z hxy => h.lt_trans x y z hxy.1 hxy.2, fun x y hxy => h.lt_total x y hxy.1 hxy.2,
      fun x y h' => h.bits_inj x y h'.1 h'.2.1 h'.2.2, h.top_used, h.node_active⟩

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-! ### The concrete problem as a cut problem -/

open Problem

/-- The edge relation of a database: `u -a-> v` is a fact. -/
def FactRel (D : Database) (u v : ℕ) : Prop := (u, Letter.a, v) ∈ D

/-- The two nodes of a fact. -/
def ends (f : Fact) : ℕ × ℕ := (f.1, f.2.2)

theorem ends_injective : Function.Injective ends := by
  rintro ⟨u, ⟨⟩, v⟩ ⟨u', ⟨⟩, v'⟩ h
  simp only [ends, Prod.mk.injEq] at h
  rw [h.1, h.2]

theorem satisfies_aa_iff (D : Database) :
    Satisfies langAA D ↔ ∃ u v w, FactRel D u v ∧ FactRel D v w := by
  simp [Satisfies, langAA, HasWalk, WalkFrom, FactRel]

theorem setOf_factRel (D : Database) :
    {p : ℕ × ℕ | FactRel D p.1 p.2} = ↑(D.image ends) := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, FactRel, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨⟨u', ⟨⟩, v'⟩, h, he⟩
    simp only [ends, Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact h

/-- The concrete semantics is the cut problem on the facts. -/
theorem isYes_iff_cutWithin (I : Instance) :
    IsYes I ↔ CutWithin (FactRel I.facts) I.k := by
  classical
  unfold IsYes ResAtMost
  constructor
  · rintro ⟨D', hsub, hsat, hcard⟩
    refine ⟨↑(D'.image ends), Finset.finite_toSet _, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
      obtain ⟨⟨u, ⟨⟩, v⟩, hf, rfl⟩ := hp
      exact hsub hf
    · intro x y z hxy hyz
      by_contra hc
      simp only [not_or, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists,
        not_and] at hc
      refine hsat ((satisfies_aa_iff _).mpr ⟨x, y, z, ?_, ?_⟩)
      · exact Finset.mem_sdiff.mpr ⟨hxy, fun h => hc.1 _ h rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hyz, fun h => hc.2 _ h rfl⟩
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans hcard
  · rintro ⟨C, hfin, hsub, hcov, hcard⟩
    refine ⟨I.facts.filter (fun f => ends f ∈ C), Finset.filter_subset _ _, ?_, ?_⟩
    · intro h
      obtain ⟨u, v, w, huv, hvw⟩ := (satisfies_aa_iff _).mp h
      have h1 := Finset.mem_sdiff.mp huv
      have h2 := Finset.mem_sdiff.mp hvw
      rcases hcov u v w h1.1 h2.1 with h | h
      · exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, h⟩)
      · exact h2.2 (Finset.mem_filter.mpr ⟨h2.1, h⟩)
    · rw [← Finset.card_image_of_injective _ ends_injective, ← Set.ncard_coe_finset]
      refine le_trans (Set.ncard_le_ncard ?_ hfin) hcard
      intro p hp
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨f, ⟨-, hf⟩, rfl⟩ := hp
      exact hf

/-- There are at most `size I` facts. -/
theorem card_facts_le_size (I : Instance) : I.facts.card ≤ size I := by
  unfold size
  have : I.facts.card ≤ I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun f _ => by omega
  omega

/-- Capping `k` at the size of the instance does not change the answer. -/
theorem isYes_iff_cap (I : Instance) :
    IsYes I ↔ CutWithin (FactRel I.facts) (min I.k (size I)) := by
  rw [isYes_iff_cutWithin, cutWithin_min]
  · rw [setOf_factRel]
    exact Finset.finite_toSet _
  · rw [setOf_factRel, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (card_facts_le_size I)

/-! ### The encoding -/

/-- The active domain: the nodes occurring in some fact. -/
def adom (I : Instance) : Finset ℕ :=
  I.facts.image Prod.fst ∪ I.facts.image fun f => f.2.2

/-- The number of bit positions: the largest binary length of a node. -/
def width (I : Instance) : ℕ := (adom I).sup Nat.size

/-- The bound `k` capped at the size of the instance: the number of tokens. -/
def budget (I : Instance) : ℕ := min I.k (size I)

/-- The universe of the encoding: the nodes of the active domain, then the
bit positions `0, …, width - 1`, then the tokens. -/
abbrev Univ (I : Instance) : Type :=
  {x : ℕ // x ∈ adom I} ⊕ (Fin (width I) ⊕ Fin (budget I))

section Encoder

variable {I : Instance}

/-- Whether an element is a node. -/
def isNodeB : Univ I → Bool
  | .inl _ => true
  | .inr _ => false

/-- Whether an element is a bit position. -/
def isPosB : Univ I → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Whether an element is a token. -/
def isTokB : Univ I → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The `edge` relation: `u -a-> v` is a fact. -/
def edgeB : Univ I → Univ I → Bool
  | .inl u, .inl v => decide ((u.1, Letter.a, v.1) ∈ I.facts)
  | _, _ => false

/-- The `bit` relation: bit number `p` of node `u` is `1`. -/
def bitB : Univ I → Univ I → Bool
  | .inl u, .inr (.inl p) => u.1.testBit p.1
  | _, _ => false

/-- The `lt` relation: the usual order of bit positions. -/
def ltB : Univ I → Univ I → Bool
  | .inr (.inl p), .inr (.inl q) => decide (p < q)
  | _, _ => false

end Encoder

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRel (I : Instance) : ∀ {n}, Spec.L.Relations n → (Fin n → Univ I) → Bool
  | _, .node => fun x => isNodeB (x 0)
  | _, .pos => fun x => isPosB (x 0)
  | _, .tok => fun x => isTokB (x 0)
  | _, .edge => fun x => edgeB (x 0) (x 1)
  | _, .bit => fun x => bitB (x 0) (x 1)
  | _, .lt => fun x => ltB (x 0) (x 1)

theorem card_univ (I : Instance) :
    Nat.card (Univ I) = (adom I).card + (width I + budget I) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]

theorem mem_adom {I : Instance} {x : ℕ} :
    x ∈ adom I ↔ ∃ f ∈ I.facts, f.1 = x ∨ f.2.2 = x := by
  simp only [adom, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨f, hf, h⟩ | ⟨f, hf, h⟩)
    · exact ⟨f, hf, Or.inl h⟩
    · exact ⟨f, hf, Or.inr h⟩
  · rintro ⟨f, hf, h | h⟩
    · exact Or.inl ⟨f, hf, h⟩
    · exact Or.inr ⟨f, hf, h⟩

theorem fact_term_le_size (I : Instance) {f : Fact} (hf : f ∈ I.facts) :
    1 + Nat.size f.1 + Nat.size f.2.2 ≤ size I := by
  unfold size
  have := Finset.single_le_sum (f := fun f : Fact => 1 + Nat.size f.1 + Nat.size f.2.2)
    (fun _ _ => Nat.zero_le _) hf
  exact this.trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))

theorem width_le_size (I : Instance) : width I ≤ size I := by
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨f, hf, h | h⟩ := mem_adom.mp hx
  · have := fact_term_le_size I hf
    rw [h] at this
    omega
  · have := fact_term_le_size I hf
    rw [h] at this
    omega

theorem card_adom_le (I : Instance) : (adom I).card ≤ 2 * I.facts.card := by
  unfold adom
  have h1 := Finset.card_union_le (I.facts.image Prod.fst) (I.facts.image fun f => f.2.2)
  have h2 := Finset.card_image_le (s := I.facts) (f := Prod.fst)
  have h3 : (I.facts.image fun f => f.2.2).card ≤ I.facts.card := Finset.card_image_le
  omega

theorem card_facts_le_sq (I : Instance) : I.facts.card ≤ (adom I).card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn ends (fun f hf => ?_) ends_injective.injOn
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, ends]
  exact ⟨mem_adom.mpr ⟨f, hf, Or.inl rfl⟩, mem_adom.mpr ⟨f, hf, Or.inr rfl⟩⟩

theorem size_le_card (I : Instance) :
    size I ≤ 4 * (Nat.card (Univ I) + 1) ^ 3 := by
  rw [card_univ]
  set n := (adom I).card
  set w := width I
  set t := budget I
  have hsum : (I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2) ≤
      I.facts.card * (1 + 2 * w) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have h1 : Nat.size f.1 ≤ w := Finset.le_sup (f := Nat.size) (mem_adom.mpr ⟨f, hf, Or.inl rfl⟩)
    have h2 : Nat.size f.2.2 ≤ w :=
      Finset.le_sup (f := Nat.size) (mem_adom.mpr ⟨f, hf, Or.inr rfl⟩)
    omega
  have hfacts : I.facts.card * (1 + 2 * w) ≤ n ^ 2 * (1 + 2 * w) :=
    Nat.mul_le_mul_right _ (card_facts_le_sq I)
  have hN : n ^ 2 * (1 + 2 * w) ≤ 2 * (n + (w + t) + 1) ^ 3 := by
    have ha : n ^ 2 ≤ (n + (w + t) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hb : 1 + 2 * w ≤ 2 * (n + (w + t) + 1) := by omega
    calc n ^ 2 * (1 + 2 * w) ≤ (n + (w + t) + 1) ^ 2 * (2 * (n + (w + t) + 1)) :=
          Nat.mul_le_mul ha hb
      _ = 2 * (n + (w + t) + 1) ^ 3 := by ring
  have hone : n + (w + t) + 1 ≤ (n + (w + t) + 1) ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  rcases le_total I.k (size I) with hk | hk
  · have ht : t = I.k := min_eq_left hk
    have hsk : Nat.size I.k ≤ I.k := Nat.size_le.mpr Nat.lt_two_pow_self
    have : size I ≤ (I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2) + t + 1 := by
      unfold size
      omega
    omega
  · have ht : t = size I := min_eq_right hk
    omega

/-- The encoding of `RES_set(aa)` instances; see the module docstring. -/
def encoding : Encoding Spec.L Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [card_univ]
    have h1 := card_adom_le I
    have h2 := card_facts_le_size I
    have h3 := width_le_size I
    have h4 : budget I ≤ size I := min_le_right _ _
    omega
  le_card := ⟨4, 3, size_le_card⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Faithfulness -/

/-- The encoded structure, on `Univ I`. -/
abbrev univStr (I : Instance) : Spec.L.Structure (Univ I) := encoding.str I

attribute [local instance] univStr

section Faithful

variable {I : Instance}

theorem enc_node (x : Univ I) : RSNode x ↔ isNodeB x = true := Iff.rfl
theorem enc_pos (x : Univ I) : RSPos x ↔ isPosB x = true := Iff.rfl
theorem enc_tok (x : Univ I) : RSTok x ↔ isTokB x = true := Iff.rfl
theorem enc_edge (x y : Univ I) : RSEdge x y ↔ edgeB x y = true := Iff.rfl
theorem enc_bit (x y : Univ I) : RSBit x y ↔ bitB x y = true := Iff.rfl
theorem enc_lt (x y : Univ I) : RSLt x y ↔ ltB x y = true := Iff.rfl

theorem tok_ncard (I : Instance) : {x : Univ I | RSTok x}.ncard = budget I := by
  have : {x : Univ I | RSTok x} =
      Set.range (fun i : Fin (budget I) => (Sum.inr (Sum.inr i) : Univ I)) := by
    ext x
    rcases x with a | p | t <;> simp [enc_tok, isTokB]
  rw [this, Set.ncard_range_of_injective (f := fun i : Fin (budget I) => (Sum.inr (Sum.inr i) : Univ I))
    (fun _ _ h => by simpa using h)]
  simp

theorem cut_enc (I : Instance) (n : ℕ) :
    CutWithin (RSEdge (A := Univ I)) n ↔ CutWithin (FactRel I.facts) n := by
  rw [← cutWithin_map (Sum.inl : {x : ℕ // x ∈ adom I} → Univ I) Sum.inl_injective
    (E := fun a b => FactRel I.facts a.1 b.1)]
  · rw [cutWithin_map Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)]
    intro u v h
    exact ⟨⟨⟨u, mem_adom.mpr ⟨_, h, Or.inl rfl⟩⟩, rfl⟩,
      ⟨⟨v, mem_adom.mpr ⟨_, h, Or.inr rfl⟩⟩, rfl⟩⟩
  · intro a b
    simp [enc_edge, edgeB, FactRel]
  · intro u v h
    rw [enc_edge] at h
    rcases u with a | p <;> rcases v with b | q <;> simp_all [edgeB]

theorem hasSmallCut_enc (I : Instance) : HasSmallCut (Univ I) ↔ IsYes I := by
  unfold HasSmallCut
  rw [tok_ncard, cut_enc, budget, ← isYes_iff_cap]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

theorem lt_two_pow_width {x : ℕ} (hx : x ∈ adom I) : x < 2 ^ width I :=
  Nat.size_le.mp (Finset.le_sup (f := Nat.size) hx)

theorem testBit_size_sub_one {x : ℕ} (hx : 0 < x) : x.testBit (x.size - 1) = true := by
  by_contra h
  have hs : 0 < x.size := Nat.size_pos.mpr hx
  have hlt : x < 2 ^ (x.size - 1) := Nat.lt_pow_two_of_testBit x fun i hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · simpa using h
    · exact Nat.testBit_eq_false_of_lt
        ((Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have := Nat.lt_size.mp (show x.size - 1 < x.size by omega)
  omega

theorem wf_enc (I : Instance) : WF (Univ I) where
  sorts := by
    rintro (a | p | t) <;> simp [enc_node, enc_pos, enc_tok, isNodeB, isPosB, isTokB]
  edge_sort := by
    rintro (a | p | t) (b | q | u) h <;> simp_all [enc_node, enc_edge, isNodeB, edgeB]
  bit_sort := by
    rintro (a | p | t) (b | q | u) h <;> simp_all [enc_node, enc_pos, enc_bit, isNodeB, isPosB, bitB]
  lt_sort := by
    rintro (a | p | t) (b | q | u) h <;> simp_all [enc_pos, enc_lt, isPosB, ltB]
  lt_irrefl := by
    rintro (a | p | t) <;> simp [enc_lt, ltB]
  lt_trans := by
    rintro (a | p | t) (b | q | u) (c | r | v) h1 h2 <;> simp_all [enc_lt, ltB]
    exact h1.trans h2
  lt_total := by
    rintro (a | p | t) (b | q | u) h1 h2 <;> simp_all [enc_pos, enc_lt, isPosB, ltB]
    exact lt_trichotomy p q
  bits_inj := by
    rintro (a | p | t) (b | q | u) h1 h2 hne <;>
      simp only [enc_node, isNodeB, Bool.false_eq_true] at h1 h2
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    by_contra hc
    push Not at hc
    refine hab (Subtype.ext (Nat.eq_of_testBit_eq fun i => ?_))
    rcases lt_or_ge i (width I) with hi | hi
    · have := hc (Sum.inr (Sum.inl ⟨i, hi⟩)) (by simp [enc_pos, isPosB])
      rw [enc_bit, enc_bit] at this
      exact Bool.eq_iff_iff.mpr this
    · rw [Nat.testBit_eq_false_of_lt ((lt_two_pow_width a.2).trans_le
          (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_eq_false_of_lt ((lt_two_pow_width b.2).trans_le
          (Nat.pow_le_pow_right (by norm_num) hi))]
  top_used := by
    rintro (a | p | t) h <;> simp [enc_pos, isPosB] at h
    have hw : 0 < width I := p.pos
    have hne : (adom I).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      simp [width, he] at hw
    obtain ⟨x, hx, hxw⟩ := Finset.exists_mem_eq_sup _ hne Nat.size
    have hx0 : 0 < x := Nat.size_pos.mp (hxw ▸ hw)
    refine ⟨Sum.inl ⟨x, hx⟩, Sum.inr (Sum.inl ⟨width I - 1, by omega⟩), ?_, ?_⟩
    · rw [enc_bit]
      simp only [bitB]
      rw [show width I = x.size from hxw]
      exact testBit_size_sub_one hx0
    · simp only [enc_lt, ltB, decide_eq_true_eq, Fin.lt_def, not_lt]
      omega
  node_active := by
    rintro (a | p | t) h <;> simp [enc_node, isNodeB] at h
    obtain ⟨⟨u, ⟨⟩, v⟩, hf, h | h⟩ := mem_adom.mp a.2
    · refine ⟨Sum.inl ⟨v, mem_adom.mpr ⟨_, hf, Or.inr rfl⟩⟩, Or.inl ?_⟩
      simp only [enc_edge, edgeB, decide_eq_true_eq]
      simpa [← h] using hf
    · refine ⟨Sum.inl ⟨u, mem_adom.mpr ⟨_, hf, Or.inl rfl⟩⟩, Or.inr ?_⟩
      simp only [enc_edge, edgeB, decide_eq_true_eq]
      simpa [← h] using hf

end Faithful

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is a well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun I =>
  ⟨fun h => ⟨realize_wfSentence.mpr (wf_enc I), (hasSmallCut_enc I).mpr h⟩,
    fun h => (hasSmallCut_enc I).mp h.2⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The facts of a presented structure: a fact `i -a-> j` for every `edge`
pair `(i, j)`, each element being named by its index. -/
def decFacts : Database :=
  ((Finset.univ : Finset (Fin S.card × Fin S.card)).filter
    fun p => S.relBool rsEdge ![p.1, p.2]).image fun p => (p.1.val, Letter.a, p.2.val)

/-- The bound of a presented structure: its number of tokens. -/
def decK : ℕ :=
  ((Finset.univ : Finset (Fin S.card)).filter fun x => S.relBool rsTok ![x]).card

/-- The decoder: the database of `edge` pairs, and the number of tokens. -/
def decode : Option Instance :=
  some ⟨decFacts S, decK S⟩

theorem factRel_decFacts (x y : Fin S.card) :
    FactRel (decFacts S) x.val y.val ↔ RSEdge x y := by
  simp only [FactRel, decFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    rw [← Fin.ext ha, ← Fin.ext hb]
    exact h
  · intro h
    exact ⟨x, y, h, rfl, rfl⟩

theorem decode_sound (i : Instance) (hi : i ∈ decode S) :
    IsYes i ↔ problem (Fin S.card) := by
  rw [Option.mem_def, decode, Option.some.injEq] at hi
  subst hi
  change _ ↔ HasSmallCut (Fin S.card)
  unfold HasSmallCut
  rw [isYes_iff_cutWithin]
  have htok : {x : Fin S.card | RSTok x}.ncard = decK S := by
    rw [decK, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [RSTok]
  rw [htok, ← cutWithin_map Fin.val Fin.val_injective (fun x y => (factRel_decFacts S x y).symm)]
  · exact ⟨fun h => ⟨inferInstance, h⟩, fun h => h.2⟩
  · intro u v h
    simp only [FactRel, decFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a, b, -, rfl, rfl⟩ := h
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

end Decoder

/-- The decoding of structures into concrete instances: the nodes are the
indices of the elements, the facts the `edge` pairs, and `k` the number of
tokens. -/
def decoding : Decoding Spec.L wellFormed IsYes problem where
  dec := decode
  sound := decode_sound
  total := fun _ _ _ => rfl

end Spec

/-- Proposition 4.1 of the paper: `RES_set(aa)` is NP-hard, on the
well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

namespace Spec

/-! ### Running the encoder and the decoder -/

/-- A small instance: the path `0 -a-> 5 -a-> 2` with `k = 1`. -/
def exampleInstance : Problem.Instance := ⟨{(0, .a, 5), (5, .a, 2)}, 1⟩

/-- The node `5` of `exampleInstance`, as an element of its encoding. -/
def exampleNode5 : encoding.Univ exampleInstance :=
  .inl ⟨5, by simp [adom, exampleInstance]⟩

/-- The node `2` of `exampleInstance`, as an element of its encoding. -/
def exampleNode2 : encoding.Univ exampleInstance :=
  .inl ⟨2, by simp [adom, exampleInstance]⟩

/-- A bit position of the encoding of `exampleInstance`. -/
def examplePos (p : ℕ) (hp : p < 3 := by omega) : encoding.Univ exampleInstance :=
  .inr (.inl ⟨p, by
    have h5 : Nat.size 5 = 3 := by decide
    simp [width, adom, exampleInstance, h5, hp]⟩)

/-- A presented structure: the path `0 → 2 → 1` and one token. -/
def examplePres : FinPresentation Spec.L where
  card := 4
  relBool := fun {n} R =>
    match n, R with
    | _, .edge => fun x => x 0 == 0 && x 1 == 2 || x 0 == 2 && x 1 == 1
    | _, .tok => fun x => x 0 == 3
    | _, .node => fun x => x 0 != 3
    | _, _ => fun _ => false

section
set_option linter.hashCommand false

#guard width exampleInstance = 3
#guard budget exampleInstance = 1
#guard encoding.relBool exampleInstance rsEdge ![exampleNode5, exampleNode2]
#guard !encoding.relBool exampleInstance rsEdge ![exampleNode2, exampleNode5]
#guard encoding.relBool exampleInstance rsBit ![exampleNode5, examplePos 0]
#guard !encoding.relBool exampleInstance rsBit ![exampleNode5, examplePos 1]
#guard encoding.relBool exampleInstance rsBit ![exampleNode5, examplePos 2]
#guard encoding.relBool exampleInstance rsLt ![examplePos 0, examplePos 2]
#guard (decode examplePres).map (fun i => (i.facts, i.k)) =
  some ({(0, .a, 2), (2, .a, 1)}, 1)

end

end Spec
