import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# `RES_set(abcd|bef)` as a decision problem on finite structures

Proposition 7.8 (second language) of Amarilli, Gatterbauer, Makhija, Monet,
Muñoz, "Resilience for Regular Path Queries: Towards a Complexity
Classification" (PODS 2025): `RES_set(abcd|bef)` is NP-hard.

This file states it with the `DescriptiveComplexity` library:

* `Spec.L`: the vocabulary of graph databases over `Σ = {a, …, f}` with a
  budget, one binary relation per letter and one unary relation `marked`;
* `Spec.problem`: on a finite structure, the facts are the related pairs of
  each letter, and the question is whether at most as many facts as there are
  marked elements can be removed so that no `abcd`- or `bef`-walk remains;
* `Spec.wfSentence`, `Spec.wellFormed`: every structure represents an
  instance, so the well-formedness sentence is `⊤`;
* `Spec.encoding`: concrete instances as structures, the threshold capped at
  the number of facts and written in unary as a marked set;
* `Spec.faithful`, `Spec.decoding`: the two directions between concrete
  instances and structures;
* `MainStatement`: the claim of the paper, NP-hardness of the problem on
  well-formed structures.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem (Letter)

/-- The alphabet is finite, with a computable enumeration of its six letters. -/
instance : Fintype Letter where
  elems := {.a, .b, .c, .d, .e, .f}
  complete x := by cases x <;> decide

/-! ### The vocabulary -/

/-- The relation symbols: one binary symbol per letter, and a unary symbol for
the marked set carrying the threshold. -/
inductive Rel : ℕ → Type
  /-- `edge x u v`: the fact `u -x-> v` of the database. -/
  | edge : Letter → Rel 2
  /-- `marked a`: the element `a` belongs to the marked set, whose cardinality
  is the threshold `k`. -/
  | marked : Rel 1

/-- The relational vocabulary of graph databases over `Σ = {a, b, c, d, e, f}`
with a threshold: a binary relation per letter, and a unary relation `marked`. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The binary relation symbol of a letter. -/
abbrev edge (x : Letter) : L.Relations 2 := Rel.edge x

/-- The unary relation symbol of the marked set. -/
abbrev marked : L.Relations 1 := Rel.marked

/-! ### Walks, `L`-walks and contingency sets over an arbitrary type of nodes -/

section Semantics

variable {A : Type}

/-- `WalkFrom F v w`: the set of facts `F` contains a walk starting at `v`
labeled by the word `w` (the same definition as `Problem.WalkFrom`, for facts
over an arbitrary node type). -/
def WalkFrom (F : Set (A × Letter × A)) : A → List Letter → Prop
  | _, [] => True
  | v, x :: w => ∃ v', (v, x, v') ∈ F ∧ WalkFrom F v' w

/-- `F` contains an `L`-walk, for the language `L = abcd | bef` of
`Problem.L`: the Boolean RPQ `Q_L` holds on `F`. -/
def HasLWalk (F : Set (A × Letter × A)) : Prop :=
  ∃ α ∈ Problem.L, ∃ v, WalkFrom F v α

/-- The resilience of `Q_L` on the set of facts `F` is at most `k`: some set
`C ⊆ F` of at most `k` facts leaves no `L`-walk in `F \ C`. -/
def ResAtMost (F : Set (A × Letter × A)) (k : ℕ) : Prop :=
  ∃ C ⊆ F, C.ncard ≤ k ∧ ¬ HasLWalk (F \ C)

variable (A) [L.Structure A]

/-- The facts of a structure: the triples `(u, x, v)` with `edge x u v`. -/
def facts : Set (A × Letter × A) :=
  {t | RelMap (edge t.2.1) ![t.1, t.2.2]}

/-- The marked set of a structure; its cardinality is the threshold. -/
def budget : Set A :=
  {a | RelMap marked ![a]}

/-- A structure is a yes-instance: it is finite, and the resilience of `Q_L`
on its facts is at most the number of marked elements. -/
def Holds : Prop :=
  Finite A ∧ ResAtMost (facts A) (budget A).ncard

end Semantics

/-! ### Transport of the semantics along injections of nodes -/

section Transfer

variable {A B : Type} (φ : B → A)

/-- A fact over `B`, its two nodes mapped by `φ`. -/
def liftFact (t : B × Letter × B) : A × Letter × A :=
  (φ t.1, t.2.1, φ t.2.2)

theorem liftFact_injective (hφ : Function.Injective φ) :
    Function.Injective (liftFact φ) := by
  rintro ⟨a, x, b⟩ ⟨a', x', b'⟩ h
  simp only [liftFact, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [hφ h1, h2, hφ h3]

theorem walkFrom_lift {FA : Set (A × Letter × A)} {FB : Set (B × Letter × B)}
    (hF : ∀ t, t ∈ FB → liftFact φ t ∈ FA) (w : List Letter) :
    ∀ b : B, WalkFrom FB b w → WalkFrom FA (φ b) w := by
  induction w with
  | nil => intro _ _; trivial
  | cons x w ih =>
    rintro b ⟨b', hb, hw⟩
    exact ⟨φ b', hF _ hb, ih b' hw⟩

theorem walkFrom_unlift (hφ : Function.Injective φ) {FA : Set (A × Letter × A)}
    {FB : Set (B × Letter × B)} (hF : ∀ t, liftFact φ t ∈ FA → t ∈ FB)
    (hR : FA ⊆ Set.range (liftFact φ)) (w : List Letter) :
    ∀ b : B, WalkFrom FA (φ b) w → WalkFrom FB b w := by
  induction w with
  | nil => intro _ _; trivial
  | cons x w ih =>
    rintro b ⟨v', hv, hw⟩
    obtain ⟨⟨b1, x1, b2⟩, h⟩ := hR hv
    simp only [liftFact, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    obtain rfl := hφ h1
    exact ⟨b2, hF _ hv, ih b2 hw⟩

theorem walkFrom_cons_fst {F : Set (A × Letter × A)} {v : A} {x : Letter}
    {w : List Letter} (h : WalkFrom F v (x :: w)) : ∃ v', (v, x, v') ∈ F := by
  obtain ⟨v', hv, -⟩ := h
  exact ⟨v', hv⟩

theorem exists_cons_of_mem_L {α : List Letter} (hα : α ∈ Problem.L) :
    ∃ x w, α = x :: w := by
  rcases hα with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- The resilience bound transfers along an injection of nodes that carries the
facts of `B` exactly onto the facts of `A`. -/
theorem resAtMost_transfer (hφ : Function.Injective φ) {FA : Set (A × Letter × A)}
    {FB : Set (B × Letter × B)} (hF : ∀ t, t ∈ FB ↔ liftFact φ t ∈ FA)
    (hR : FA ⊆ Set.range (liftFact φ)) (k : ℕ) :
    ResAtMost FB k ↔ ResAtMost FA k := by
  constructor
  · rintro ⟨C, hC, hk, hw⟩
    refine ⟨liftFact φ '' C, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hF t).mp (hC ht)
    · rwa [Set.ncard_image_of_injective _ (liftFact_injective φ hφ)]
    · rintro ⟨α, hα, v, hv⟩
      obtain ⟨x, w, rfl⟩ := exists_cons_of_mem_L hα
      obtain ⟨v', hv'⟩ := walkFrom_cons_fst hv
      obtain ⟨⟨b, x1, b'⟩, h⟩ := hR hv'.1
      simp only [liftFact, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      refine hw ⟨_, hα, b, walkFrom_unlift φ hφ ?_ ?_ _ b hv⟩
      · intro t ht
        exact ⟨(hF t).mpr ht.1, fun htC => ht.2 ⟨t, htC, rfl⟩⟩
      · intro t ht
        exact hR ht.1
  · rintro ⟨C, hC, hk, hw⟩
    refine ⟨liftFact φ ⁻¹' C, fun t ht => (hF t).mpr (hC ht), ?_, ?_⟩
    · rwa [Set.ncard_preimage_of_injective_subset_range (liftFact_injective φ hφ)
        (hC.trans hR)]
    · rintro ⟨α, hα, b, hb⟩
      exact hw ⟨α, hα, φ b, walkFrom_lift φ (FA := FA \ C) (FB := FB \ liftFact φ ⁻¹' C)
        (fun t ht => Set.mem_sdiff_of_mem ((hF t).mp ht.1) ht.2) α b hb⟩

end Transfer

/-! ### The decision problem -/

/-- The semantics is isomorphism-invariant. -/
theorem holds_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Holds A ↔ Holds B := by
  have hK : (budget A).ncard = (budget B).ncard :=
    ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₁ e marked a
  unfold Holds
  rw [hK]
  refine and_congr e.toEquiv.finite_iff (resAtMost_transfer (e : A → B) e.injective ?_ ?_ _)
  · rintro ⟨u, x, v⟩
    exact relMap_equiv₂ e (edge x) u v
  · rintro ⟨u, x, v⟩ -
    exact ⟨(e.symm u, x, e.symm v), by simp [liftFact]⟩

/-- `RES_set(abcd|bef)` on finite structures: the resilience of `Q_L`, for
`L = abcd | bef`, on the facts of the structure is at most the number of
marked elements. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => holds_iso e

/-- Well-formedness: every structure of the vocabulary represents an instance
(its elements are the nodes, its relations the facts, its marked set the
threshold), so the condition is the true sentence. -/
def wfSentence : L.Sentence := ⊤

/-- The well-formed structures: all of them. -/
def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem wellFormed_holds (A : Type) [L.Structure A] : wellFormed A := by
  simp [wellFormed, wfSentence]

/-! ### The concrete problem, restated -/

theorem walkFrom_coe (D : Problem.Database) (w : List Letter) :
    ∀ v, Problem.WalkFrom D v w ↔ WalkFrom (↑D : Set Problem.Fact) v w := by
  induction w with
  | nil => intro _; exact Iff.rfl
  | cons x w ih =>
    intro v
    simp only [Problem.WalkFrom, WalkFrom, Finset.mem_coe, ih]

theorem satisfies_iff (D : Problem.Database) :
    Problem.Satisfies D ↔ HasLWalk (↑D : Set Problem.Fact) := by
  simp only [Problem.Satisfies, Problem.HasWalk, HasLWalk, walkFrom_coe]

theorem isYes_iff (I : Problem.Instance) :
    Problem.IsYes I ↔ ResAtMost (↑I.db : Set Problem.Fact) I.k := by
  constructor
  · rintro ⟨D', hsub, hk, hs⟩
    refine ⟨↑D', Finset.coe_subset.mpr hsub, by rwa [Set.ncard_coe_finset], ?_⟩
    rwa [← Finset.coe_sdiff, ← satisfies_iff]
  · rintro ⟨C, hC, hk, hs⟩
    have hfin : C.Finite := I.db.finite_toSet.subset hC
    refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
    · intro t ht
      exact Finset.mem_coe.mp (hC (hfin.mem_toFinset.mp ht))
    · rwa [← Set.ncard_eq_toFinset_card C hfin]
    · rw [satisfies_iff, Finset.coe_sdiff, Set.Finite.coe_toFinset]
      exact hs

theorem resAtMost_min {A : Type} {F : Set (A × Letter × A)} (hF : F.Finite) (k : ℕ) :
    ResAtMost F k ↔ ResAtMost F (min k F.ncard) := by
  constructor
  · rintro ⟨C, hC, hk, hw⟩
    exact ⟨C, hC, le_min hk (Set.ncard_le_ncard hC hF), hw⟩
  · rintro ⟨C, hC, hk, hw⟩
    exact ⟨C, hC, hk.trans (min_le_left _ _), hw⟩

/-! ### The encoding -/

/-- The active domain of an instance: the nodes occurring in its facts. -/
def adom (I : Problem.Instance) : Finset ℕ :=
  I.db.image Prod.fst ∪ I.db.image fun t => t.2.2

/-- The capped threshold: `min k |D|`. -/
def cap (I : Problem.Instance) : ℕ :=
  min I.k I.db.card

/-- The universe of an encoded instance: the nodes of the active domain, and
`Problem.size I` filler elements (isolated nodes), the first `cap I` of which
are marked. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {v : ℕ // v ∈ adom I} ⊕ Fin (Problem.size I)

/-- The encoder: `edge x` holds of two active-domain nodes `u, v` iff
`(u, x, v) ∈ D`, and never involves a filler; `marked` holds of the filler
elements of index below `min k |D|`. -/
def relBool (I : Problem.Instance) : ∀ {n}, L.Relations n → (Fin n → Univ I) → Bool
  | _, .edge x, p =>
    match p 0, p 1 with
    | .inl u, .inl v => decide ((u.1, x, v.1) ∈ I.db)
    | _, _ => false
  | _, .marked, p =>
    match p 0 with
    | .inl _ => false
    | .inr j => decide (j.1 < cap I)

theorem card_db_le (I : Problem.Instance) : I.db.card ≤ Problem.size I := by
  unfold Problem.size
  calc I.db.card = ∑ _t ∈ I.db, 1 := by simp
    _ ≤ ∑ t ∈ I.db, (Problem.factSize t + 1) :=
        Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
    _ ≤ _ := Nat.le_add_right _ _

theorem card_adom_le (I : Problem.Instance) : (adom I).card ≤ 2 * I.db.card := by
  unfold adom
  have h1 := Finset.card_image_le (s := I.db) (f := Prod.fst)
  have h2 := Finset.card_image_le (s := I.db) (f := fun t : Problem.Fact => t.2.2)
  have h3 := Finset.card_union_le (I.db.image Prod.fst) (I.db.image fun t => t.2.2)
  omega

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (adom I).card + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum]

/-- The encoding of instances of `RES_set(abcd|bef)`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have := card_adom_le I
    have := card_db_le I
    rw [card_univ]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

@[simp]
theorem encoding_relBool (I : Problem.Instance) {n : ℕ} (R : L.Relations n)
    (p : Fin n → encoding.Univ I) : encoding.relBool I R p = relBool I R p :=
  rfl

theorem relMap_edge (I : Problem.Instance) (x : Letter) (p q : encoding.Univ I) :
    RelMap (edge x) ![p, q] ↔ relBool I (edge x) ![p, q] = true :=
  Iff.rfl

theorem relMap_marked (I : Problem.Instance) (p : encoding.Univ I) :
    RelMap marked ![p] ↔ relBool I marked ![p] = true :=
  Iff.rfl

theorem budget_encoding (I : Problem.Instance) :
    (budget (encoding.Univ I)).ncard = cap I := by
  have hset : budget (encoding.Univ I) =
      (Sum.inr : Fin (Problem.size I) → encoding.Univ I) ''
        initSeg (Problem.size I) (cap I) := by
    ext p
    rcases p with u | j
    · change relBool I marked ![Sum.inl u] = true ↔ _
      simp only [relBool, Matrix.cons_val_zero, Bool.false_eq_true, false_iff]
      rintro ⟨j, -, hj⟩
      exact Sum.inr_ne_inl hj
    · change relBool I marked ![Sum.inr j] = true ↔ _
      simp only [relBool, Matrix.cons_val_zero, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨j, h, rfl⟩
      · rintro ⟨j', hj', hEq⟩
        obtain rfl := Sum.inr_injective hEq
        exact hj'
  rw [hset]
  exact (Set.ncard_image_of_injective _ Sum.inr_injective).trans
    (ncard_initSeg _ _ ((min_le_right _ _).trans (card_db_le I)))

theorem mem_adom_left (I : Problem.Instance) {u v : ℕ} {x : Letter}
    (h : (u, x, v) ∈ I.db) : u ∈ adom I :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)

theorem mem_adom_right (I : Problem.Instance) {u v : ℕ} {x : Letter}
    (h : (u, x, v) ∈ I.db) : v ∈ adom I :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)

/-- The facts of the database restricted to its active domain. -/
def adomFacts (I : Problem.Instance) : Set ({v : ℕ // v ∈ adom I} × Letter × {v : ℕ // v ∈ adom I}) :=
  liftFact Subtype.val ⁻¹' (↑I.db : Set Problem.Fact)

theorem holds_encoding_iff (I : Problem.Instance) :
    problem (encoding.Univ I) ↔ ResAtMost (adomFacts I) (cap I) := by
  change Holds (encoding.Univ I) ↔ _
  unfold Holds
  rw [budget_encoding]
  refine (and_iff_right (Finite.of_fintype _)).trans ?_
  refine (resAtMost_transfer
    (Sum.inl : {v : ℕ // v ∈ adom I} → encoding.Univ I) Sum.inl_injective ?_ ?_ _).symm
  · rintro ⟨u, x, v⟩
    change _ ↔ relBool I (edge x) ![Sum.inl u, Sum.inl v] = true
    simp [adomFacts, liftFact, relBool]
  · rintro ⟨p, x, q⟩ h
    change relBool I (edge x) ![p, q] = true at h
    rcases p with u | j <;> rcases q with v | j'
    · exact ⟨(u, x, v), rfl⟩
    all_goals simp [relBool] at h

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is a well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  refine Encoding.Faithful.inf ?_ wellFormed fun I => wellFormed_holds _
  intro I
  rw [holds_encoding_iff, isYes_iff,
    resAtMost_min (Finset.finite_toSet I.db), Set.ncard_coe_finset]
  refine (resAtMost_transfer (Subtype.val : {v : ℕ // v ∈ adom I} → ℕ)
    Subtype.val_injective (fun _ => Iff.rfl) ?_ _).symm
  rintro ⟨u, x, v⟩ h
  exact ⟨(⟨u, mem_adom_left I h⟩, x, ⟨v, mem_adom_right I h⟩), rfl⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The decoded database: the facts `(i, x, j)` of the presented structure,
its elements `i : Fin S.card` read as the node identifiers `i.val`. -/
def decodeDb : Problem.Database :=
  (Finset.univ.filter fun t : Fin S.card × Letter × Fin S.card =>
      S.relBool (edge t.2.1) ![t.1, t.2.2] = true).map
    ⟨liftFact Fin.val, liftFact_injective _ Fin.val_injective⟩

/-- The decoded threshold: the number of marked elements. -/
def decodeK : ℕ :=
  (Finset.univ.filter fun i : Fin S.card => S.relBool marked ![i] = true).card

/-- The decoded instance. -/
def decode : Problem.Instance :=
  ⟨decodeDb S, decodeK S⟩

theorem decode_sound : Problem.IsYes (decode S) ↔ problem (Fin S.card) := by
  change _ ↔ Holds (Fin S.card)
  have hK : (budget (Fin S.card)).ncard = decodeK S := by
    rw [decodeK, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [budget]
  unfold Holds
  rw [hK, isYes_iff, and_iff_right (Finite.of_fintype _)]
  refine (resAtMost_transfer (Fin.val : Fin S.card → ℕ) Fin.val_injective ?_ ?_ _).symm
  · rintro ⟨u, x, v⟩
    change _ ↔ liftFact Fin.val (u, x, v) ∈ decodeDb S
    constructor
    · intro h
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro h
      obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp h
      obtain rfl := liftFact_injective _ Fin.val_injective hEq
      exact (Finset.mem_filter.mp ha).2
  · intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨a, rfl⟩

end Decoder

/-- The decoding: every presented structure decodes, its elements as nodes,
its relations as facts, and its number of marked elements as the threshold. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec S := some (decode S)
  sound S i hi := by
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact decode_sound S
  total _ _ _ := rfl

end Spec

/-- Proposition 7.8 (second language) of the paper: `RES_set(abcd|bef)` is
NP-hard, on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
