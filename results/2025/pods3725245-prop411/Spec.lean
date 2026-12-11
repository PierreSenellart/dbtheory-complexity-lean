import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# `RES_set(L)` on finite structures (Proposition 4.11)

The problem `RES_set(L)` of `Problem.lean`, for a fixed reduced language `L` over
`Σ = Fin n` admitting a gadget, stated on finite structures of a relational vocabulary
`Spec.L q`, together with a size-honest computable encoding of concrete instances, a
faithfulness proof, and a computable decoding of structures back to concrete instances.

* A fact `v -a-> v'` with `a ∈ Σ` is a tuple `(v, v')` of the binary relation `edge a`.
* A fact whose label is a number `≥ n` (outside `Σ`) is a tuple `(v, v')` of the binary
  relation `foreign`.
* The bound `k` is the cardinality of the unary relation `marked`; the encoder first caps
  `k` at the number of facts.
* The encoded universe is the active domain of the database, plus `size I` padding
  elements that carry the marked set and account for the binary size of the instance.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- Relation symbols of the vocabulary of graph databases over `Σ = Fin n`. -/
inductive Rel (n : ℕ) : ℕ → Type
  /-- `edge a x y`: the fact `x -a-> y`, for a letter `a ∈ Σ`. -/
  | edge (a : Fin n) : Rel n 2
  /-- `foreign x y`: some fact from `x` to `y` carries a label outside `Σ`. -/
  | foreign : Rel n 2
  /-- `marked x`: `x` belongs to the marked set whose cardinality is the bound `k`. -/
  | marked : Rel n 1

/-- The relational vocabulary of graph databases over the alphabet `Fin q.n` of the
fixed part, with a marked set for the bound `k`. -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := Rel q.n

instance (q : Problem.Param) : (L q).IsRelational :=
  fun _ => (inferInstance : IsEmpty Empty)

/-! ## Reading a structure -/

section Read

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- The fact `x -a-> y` in a structure. -/
def Edge (a : Fin q.n) (x y : A) : Prop :=
  RelMap (L := L q) (Rel.edge a : (L q).Relations 2) ![x, y]

/-- A fact from `x` to `y` with a label outside `Σ`. -/
def Foreign (x y : A) : Prop :=
  RelMap (L := L q) (Rel.foreign : (L q).Relations 2) ![x, y]

/-- Membership in the marked set. -/
def Marked (x : A) : Prop :=
  RelMap (L := L q) (Rel.marked : (L q).Relations 1) ![x]

variable (A) in
/-- The database (over the letters `Σ`) represented by a structure: its facts
`(x, a, y)` with `edge a x y`. -/
def factsOf : Set (A × Fin q.n × A) :=
  {f | Edge q f.2.1 f.1 f.2.2}

end Read

/-- `RES_set(Q_Lang, D) ≤ k`: some finite set `C ⊆ D` of at most `k` facts is a
contingency set, i.e. `D \ C` has no `Lang`-walk. -/
def ResLe {β γ : Type} (Lang : Set (List γ)) (D : Set (β × γ × β)) (k : ℕ) : Prop :=
  ∃ C ⊆ D, C.Finite ∧ C.ncard ≤ k ∧ ¬ Problem.Satisfies Lang (D \ C)

/-- The structure-level semantics: the structure is finite, no fact has a label outside
`Σ`, and the database `factsOf A` has a contingency set of size at most the number of
marked elements. -/
def Holds (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop :=
  Finite A ∧ (∀ x y : A, ¬ Foreign q x y) ∧
    ResLe q.L (factsOf q A) {x : A | Marked q x}.ncard

/-! ## Transport of walks and contingency sets along injective maps -/

/-- Apply a map to the endpoints and another one to the label of a fact. -/
def tmap {β β' γ γ' : Type} (f : β → β') (g : γ → γ') (e : β × γ × β) : β' × γ' × β' :=
  (f e.1, g e.2.1, f e.2.2)

section Transport

variable {β β' γ γ' : Type} {f : β → β'} {g : γ → γ'}

theorem tmap_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (tmap f g) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [tmap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [hf h1, hg h2, hf h3]

theorem lift_list {α α' : Type} (F : α → α') (D : Set α) :
    ∀ w' : List α', (∀ e ∈ w', e ∈ F '' D) → ∃ w : List α, (∀ e ∈ w, e ∈ D) ∧ w.map F = w'
  | [], _ => ⟨[], by simp, rfl⟩
  | e' :: w', h => by
    obtain ⟨e, he, rfl⟩ := h e' List.mem_cons_self
    obtain ⟨w, hw, hw'⟩ := lift_list F D w' (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨e :: w, ?_, by simp [hw']⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact hw x hx

theorem walkLabel_map (w : List (β × γ × β)) :
    Problem.walkLabel (w.map (tmap f g)) = (Problem.walkLabel w).map g := by
  simp [Problem.walkLabel, tmap, Function.comp_def]

theorem satisfies_tmap (hf : Function.Injective f) (hg : Function.Injective g)
    (Lang : Set (List γ)) (D : Set (β × γ × β)) :
    Problem.Satisfies (List.map g '' Lang) (tmap f g '' D) ↔ Problem.Satisfies Lang D := by
  constructor
  · rintro ⟨w', ⟨hmem, hcons⟩, hlab⟩
    obtain ⟨w, hw, rfl⟩ := lift_list (tmap f g) D w' hmem
    refine ⟨w, ⟨hw, fun i h => ?_⟩, ?_⟩
    · have := hcons i (by simpa using h)
      simp only [List.getElem_map, tmap] at this
      exact hf this
    · obtain ⟨l, hl, hle⟩ := hlab
      rw [walkLabel_map] at hle
      rwa [← (List.map_injective_iff.mpr hg) hle]
  · rintro ⟨w, ⟨hmem, hcons⟩, hlab⟩
    refine ⟨w.map (tmap f g), ⟨?_, fun i h => ?_⟩, ?_⟩
    · intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact ⟨e0, hmem e0 he0, rfl⟩
    · simp only [List.getElem_map, tmap]
      rw [hcons i (by simpa using h)]
    · exact ⟨Problem.walkLabel w, hlab, (walkLabel_map w).symm⟩

theorem resLe_tmap (hf : Function.Injective f) (hg : Function.Injective g)
    (Lang : Set (List γ)) (D : Set (β × γ × β)) (k : ℕ) :
    ResLe (List.map g '' Lang) (tmap f g '' D) k ↔ ResLe Lang D k := by
  have hF := tmap_injective hf hg
  constructor
  · rintro ⟨C', hC'D, hfin, hcard, hsat⟩
    have himg : tmap f g '' (D ∩ tmap f g ⁻¹' C') = C' := by
      rw [Set.image_inter_preimage]
      exact Set.inter_eq_right.mpr hC'D
    refine ⟨D ∩ tmap f g ⁻¹' C', Set.inter_subset_left, ?_, ?_, ?_⟩
    · exact Set.Finite.of_finite_image (by rw [himg]; exact hfin) hF.injOn
    · rwa [← Set.ncard_image_of_injective _ hF, himg]
    · rw [← satisfies_tmap hf hg, Set.image_sdiff hF, himg]
      exact hsat
  · rintro ⟨C, hCD, hfin, hcard, hsat⟩
    refine ⟨tmap f g '' C, Set.image_mono hCD, hfin.image _, ?_, ?_⟩
    · rwa [Set.ncard_image_of_injective _ hF]
    · rw [← Set.image_sdiff hF, satisfies_tmap hf hg]
      exact hsat

theorem resLe_tmap_id (hf : Function.Injective f) (Lang : Set (List γ))
    (D : Set (β × γ × β)) (k : ℕ) :
    ResLe Lang (tmap f id '' D) k ↔ ResLe Lang D k := by
  have h := resLe_tmap hf Function.injective_id Lang D k
  simpa using h

end Transport

theorem resLe_min {β γ : Type} (Lang : Set (List γ)) (D : Set (β × γ × β)) (hD : D.Finite)
    (k : ℕ) : ResLe Lang D k ↔ ResLe Lang D (min k D.ncard) := by
  constructor
  · rintro ⟨C, hCD, hfin, hcard, hsat⟩
    exact ⟨C, hCD, hfin, le_min hcard (Set.ncard_le_ncard hCD hD), hsat⟩
  · rintro ⟨C, hCD, hfin, hcard, hsat⟩
    exact ⟨C, hCD, hfin, hcard.trans (min_le_left _ _), hsat⟩

theorem resLe_finset {τ γ : Type} [DecidableEq (τ × γ × τ)] (Lang : Set (List γ))
    (D : Finset (τ × γ × τ)) (k : ℕ) :
    (∃ C ⊆ D, C.card ≤ k ∧ ¬ Problem.Satisfies Lang (↑(D \ C) : Set (τ × γ × τ))) ↔
      ResLe Lang (↑D : Set (τ × γ × τ)) k := by
  constructor
  · rintro ⟨C, hCD, hcard, hsat⟩
    refine ⟨↑C, Finset.coe_subset.mpr hCD, C.finite_toSet, ?_, ?_⟩
    · rwa [Set.ncard_coe_finset]
    · rwa [← Finset.coe_sdiff]
  · rintro ⟨C, hCD, hfin, hcard, hsat⟩
    obtain ⟨C, rfl⟩ := hfin.exists_finset_coe
    refine ⟨C, Finset.coe_subset.mp hCD, ?_, ?_⟩
    · rwa [Set.ncard_coe_finset] at hcard
    · rwa [Finset.coe_sdiff]

/-! ## The decision problem -/

theorem edge_iso (q : Problem.Param) {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) (a : Fin q.n) (x y : A) : Edge q a x y ↔ Edge q a (e x) (e y) :=
  relMap_equiv₂ e _ x y

theorem foreign_iso (q : Problem.Param) {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) (x y : A) : Foreign q x y ↔ Foreign q (e x) (e y) :=
  relMap_equiv₂ e _ x y

theorem marked_iso (q : Problem.Param) {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) (x : A) : Marked q x ↔ Marked q (e x) :=
  relMap_equiv₁ e _ x

theorem holds_iso (q : Problem.Param) {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) : Holds q A ↔ Holds q B := by
  have hfacts : factsOf q B = tmap e id '' factsOf q A := by
    ext ⟨x', a, y'⟩
    constructor
    · intro h
      refine ⟨(e.symm x', a, e.symm y'), ?_, ?_⟩
      · change Edge q a (e.symm x') (e.symm y')
        rw [edge_iso q e, e.apply_symm_apply, e.apply_symm_apply]
        exact h
      · simp [tmap]
    · rintro ⟨⟨x, a', y⟩, h, he⟩
      simp only [tmap, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (edge_iso q e a' x y).mp h
  have hmarked : {y : B | Marked q y}.ncard = {x : A | Marked q x}.ncard := by
    refine ncard_setOf_equiv e.toEquiv.symm (fun b => ?_)
    show Marked q b ↔ Marked q (e.symm b)
    rw [marked_iso q e (e.symm b), e.apply_symm_apply]
  have hforeign : (∀ x y : A, ¬ Foreign q x y) ↔ (∀ x y : B, ¬ Foreign q x y) := by
    constructor
    · intro h x y hxy
      apply h (e.symm x) (e.symm y)
      rw [foreign_iso q e, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    · intro h x y hxy
      exact h (e x) (e y) ((foreign_iso q e x y).mp hxy)
  unfold Holds
  rw [hfacts, resLe_tmap_id e.injective, hmarked, hforeign, e.toEquiv.finite_iff]

/-- `RES_set(L)` on finite structures of `L q`: is there a set of at most `|marked|`
facts whose removal leaves no `L`-walk (all labels being letters of `Σ`)? -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => holds_iso q e

/-! ## Well-formedness -/

/-- The well-formedness sentence: every finite structure of `L q` represents an
instance (see `decoding`), so the condition is the true sentence. -/
def wfSentence (q : Problem.Param) : (L q).Sentence := ⊤

/-- The well-formed structures: all of them. -/
def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ## The encoding -/

/-- The active domain of a database: the tails and heads of its facts. -/
def adom (I : Problem.Instance) : Finset ℕ :=
  I.facts.image (fun f => f.1) ∪ I.facts.image (fun f => f.2.2)

/-- The encoded universe: the active domain, plus `size I` padding elements. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {x // x ∈ adom I} ⊕ Fin (Problem.size I)

/-- The capped bound: `min k |D|`. -/
def cappedK (I : Problem.Instance) : ℕ := min I.k I.facts.card

/-- The encoded `edge a`: `(inl v, inl v')` with `(v, a, v') ∈ D`. -/
def edgeB (I : Problem.Instance) {n : ℕ} (a : Fin n) : Univ I → Univ I → Bool
  | Sum.inl u, Sum.inl v => decide ((u.1, a.1, v.1) ∈ I.facts)
  | _, _ => false

/-- The encoded `foreign`: `(inl v, inl v')` such that some fact of `D` from `v` to `v'`
has a label `≥ n`. -/
def foreignB (I : Problem.Instance) (n : ℕ) : Univ I → Univ I → Bool
  | Sum.inl u, Sum.inl v => decide (∃ f ∈ I.facts, f.1 = u.1 ∧ f.2.2 = v.1 ∧ n ≤ f.2.1)
  | _, _ => false

/-- The encoded `marked`: the padding elements `inr j` with `j < min k |D|`. -/
def markedB (I : Problem.Instance) : Univ I → Bool
  | Sum.inl _ => false
  | Sum.inr j => decide (j.1 < cappedK I)

/-- The encoder: the relations of the structure encoding `I`. -/
def relBool (q : Problem.Param) (I : Problem.Instance) :
    ∀ {m : ℕ}, (L q).Relations m → (Fin m → Univ I) → Bool
  | _, Rel.edge a, x => edgeB I a (x 0) (x 1)
  | _, Rel.foreign, x => foreignB I q.n (x 0) (x 1)
  | _, Rel.marked, x => markedB I (x 0)

theorem card_facts_le_size (I : Problem.Instance) : I.facts.card ≤ Problem.size I := by
  unfold Problem.size
  have h : I.facts.card ≤ ∑ f ∈ I.facts,
      (Problem.bitLength f.1 + Problem.bitLength f.2.1 + Problem.bitLength f.2.2) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun f _ => ?_
    have : 1 ≤ Problem.bitLength f.1 := le_max_right _ _
    omega
  omega

theorem card_adom_le (I : Problem.Instance) : (adom I).card ≤ 2 * I.facts.card := by
  unfold adom
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := I.facts) (f := fun f => f.1)
  have h2 := Finset.card_image_le (s := I.facts) (f := fun f => f.2.2)
  omega

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (adom I).card + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]

/-- The encoding of instances `(D, k)` by structures of `L q`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => relBool q I R x
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have := card_adom_le I
    have := card_facts_le_size I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Faithfulness -/

/-- The structure encoding `I`, on the type `Univ I`. -/
@[instance_reducible]
def encStr (q : Problem.Param) (I : Problem.Instance) : (L q).Structure (Univ I) :=
  (encoding q).str I

section Faithful

attribute [local instance] encStr

variable (q : Problem.Param) (I : Problem.Instance)

theorem enc_edge (a : Fin q.n) (x y : Univ I) : Edge q a x y ↔ edgeB I a x y = true :=
  Iff.rfl

theorem enc_foreign (x y : Univ I) : Foreign q x y ↔ foreignB I q.n x y = true :=
  Iff.rfl

theorem enc_marked (x : Univ I) : Marked q x ↔ markedB I x = true :=
  Iff.rfl

theorem mem_adom_left {I : Problem.Instance} {f : ℕ × ℕ × ℕ} (hf : f ∈ I.facts) :
    f.1 ∈ adom I :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)

theorem mem_adom_right {I : Problem.Instance} {f : ℕ × ℕ × ℕ} (hf : f ∈ I.facts) :
    f.2.2 ∈ adom I :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)

theorem faithful_aux : Problem.IsYes q I ↔ Holds q (Univ I) := by
  classical
  -- the database over the active domain and the letters of `Σ`
  let D₀ : Set ({x // x ∈ adom I} × Fin q.n × {x // x ∈ adom I}) :=
    {e | (e.1.1, e.2.1.1, e.2.2.1) ∈ I.facts}
  have hval : Function.Injective (fun x : {x // x ∈ adom I} => x.1) := Subtype.val_injective
  have hfacts : factsOf q (Univ I) = tmap Sum.inl id '' D₀ := by
    ext ⟨x, a, y⟩
    change Edge q a x y ↔ _
    rw [enc_edge]
    rcases x with u | u <;> rcases y with v | v
    · simp only [edgeB, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨(u, a, v), h, rfl⟩
      · rintro ⟨⟨u', a', v'⟩, h, he⟩
        simp only [tmap, id, Prod.mk.injEq, Sum.inl.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact h
    all_goals
      simp only [edgeB, Bool.false_eq_true, false_iff]
      rintro ⟨⟨u', a', v'⟩, -, he⟩
      simp [tmap] at he
  have hmarked : {x : Univ I | Marked q x}.ncard = cappedK I := by
    have hsub : {x : Univ I | Marked q x} =
        Sum.inr '' initSeg (Problem.size I) (cappedK I) := by
      ext x
      simp only [Set.mem_ofPred_eq, enc_marked]
      rcases x with x | x
      · simp [markedB]
      · simp [markedB, initSeg]
    rw [hsub, Set.ncard_image_of_injective _ Sum.inr_injective, ncard_initSeg]
    exact (min_le_right _ _).trans (card_facts_le_size I)
  have hforeign : (∀ x y : Univ I, ¬ Foreign q x y) ↔ ∀ f ∈ I.facts, f.2.1 < q.n := by
    constructor
    · intro h f hf
      by_contra hlt
      apply h (Sum.inl ⟨f.1, mem_adom_left hf⟩) (Sum.inl ⟨f.2.2, mem_adom_right hf⟩)
      rw [enc_foreign]
      simp only [foreignB, decide_eq_true_eq]
      exact ⟨f, hf, rfl, rfl, Nat.le_of_not_lt hlt⟩
    · intro h x y hxy
      rw [enc_foreign] at hxy
      rcases x with x | x <;> rcases y with y | y <;> simp only [foreignB] at hxy
      · obtain ⟨f, hf, -, -, hle⟩ := of_decide_eq_true hxy
        exact absurd (h f hf) (Nat.not_lt.mpr hle)
      all_goals exact Bool.false_ne_true hxy
  have hD : (∀ f ∈ I.facts, f.2.1 < q.n) →
      (↑I.facts : Set (ℕ × ℕ × ℕ)) = tmap (fun x : {x // x ∈ adom I} => x.1) Fin.val '' D₀ := by
    intro hlab
    ext ⟨x, a, y⟩
    constructor
    · intro hf
      exact ⟨(⟨x, mem_adom_left hf⟩, ⟨a, hlab _ hf⟩, ⟨y, mem_adom_right hf⟩), hf, rfl⟩
    · rintro ⟨⟨x', a', y'⟩, hf, he⟩
      rw [← he]
      exact hf
  unfold Problem.IsYes Holds
  rw [hfacts, resLe_tmap_id Sum.inl_injective, hmarked, hforeign, resLe_finset,
    resLe_min _ _ (Finset.finite_toSet _), Set.ncard_coe_finset]
  constructor
  · rintro ⟨hlab, hres⟩
    refine ⟨Finite.of_fintype _, hlab, ?_⟩
    rw [hD hlab, resLe_tmap hval Fin.val_injective] at hres
    exact hres
  · rintro ⟨-, hlab, hres⟩
    refine ⟨hlab, ?_⟩
    rw [hD hlab, resLe_tmap hval Fin.val_injective]
    exact hres

end Faithful

theorem faithful_problem (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (problem q) :=
  fun I => faithful_aux q I

theorem wellFormed_iff (q : Problem.Param) (A : Type) [(L q).Structure A] :
    wellFormed q A ↔ True := by
  simp [wellFormed, wfSentence, Sentence.Realize, Formula.Realize]

/-- The encoding is faithful for the well-formed instances of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) :=
  Encoding.Faithful.inf (faithful_problem q) (wellFormed q)
    (fun _ => (wellFormed_iff q _).mpr trivial)

/-! ## The decoding -/

section Decode

variable (q : Problem.Param) (S : FinPresentation (L q))

/-- The facts with a letter of `Σ`, read off the `edge` relations. -/
def decEdges : Finset (Fin S.card × Fin q.n × Fin S.card) :=
  Finset.univ.filter fun e => S.relBool (Rel.edge e.2.1 : (L q).Relations 2) ![e.1, e.2.2]

/-- The pairs related by `foreign`. -/
def decForeign : Finset (Fin S.card × Fin S.card) :=
  Finset.univ.filter fun p => S.relBool (Rel.foreign : (L q).Relations 2) ![p.1, p.2]

/-- The decoded database: the facts `(x, a, y)` read off `edge a`, and a fact `(x, n, y)`
with the label `n` (outside `Σ`) for each pair related by `foreign`. Elements are
numbered by their index in `Fin S.card`. -/
def decFacts : Finset (ℕ × ℕ × ℕ) :=
  (decEdges q S).image (tmap Fin.val Fin.val) ∪
    (decForeign q S).image fun p => (p.1.1, q.n, p.2.1)

/-- The decoded bound: the number of marked elements. -/
def decK : ℕ :=
  (Finset.univ.filter fun x : Fin S.card =>
    S.relBool (Rel.marked : (L q).Relations 1) ![x]).card

/-- The decoder: every presented structure decodes to `(decFacts, decK)`. -/
def decode : Option Problem.Instance :=
  some ⟨decFacts q S, decK q S⟩

theorem pres_edge (a : Fin q.n) (x y : Fin S.card) :
    Edge q a x y ↔ S.relBool (Rel.edge a : (L q).Relations 2) ![x, y] = true :=
  Iff.rfl

theorem pres_foreign (x y : Fin S.card) :
    Foreign q x y ↔ S.relBool (Rel.foreign : (L q).Relations 2) ![x, y] = true :=
  Iff.rfl

theorem pres_marked (x : Fin S.card) :
    Marked q x ↔ S.relBool (Rel.marked : (L q).Relations 1) ![x] = true :=
  Iff.rfl

theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode q S) :
    Problem.IsYes q I ↔ problem q (Fin S.card) := by
  classical
  rw [decode, Option.mem_def, Option.some.injEq] at hI
  subst hI
  have hforeign : (∀ f ∈ decFacts q S, f.2.1 < q.n) ↔ ∀ x y : Fin S.card, ¬ Foreign q x y := by
    constructor
    · intro h x y hxy
      have hm : (x.1, q.n, y.1) ∈ decFacts q S :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pres_foreign q S x y).mp hxy⟩,
            rfl⟩)
      exact lt_irrefl _ (h _ hm)
    · intro h f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
        exact e.2.1.2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
        exact absurd ((pres_foreign q S p.1 p.2).mpr (Finset.mem_filter.mp hp).2) (h p.1 p.2)
  have hmarked : {x : Fin S.card | Marked q x}.ncard = decK q S := by
    rw [decK, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [pres_marked]
  have hD : (∀ x y : Fin S.card, ¬ Foreign q x y) →
      (↑(decFacts q S) : Set (ℕ × ℕ × ℕ)) = tmap Fin.val Fin.val '' factsOf q (Fin S.card) := by
    intro hlab
    have hF : decForeign q S = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ hp => hlab p.1 p.2 ((pres_foreign q S _ _).mpr hp)
    have hE : (↑(decEdges q S) : Set (Fin S.card × Fin q.n × Fin S.card)) =
        factsOf q (Fin S.card) := by
      ext e
      simp [decEdges, factsOf, pres_edge]
    rw [decFacts, hF, Finset.image_empty, Finset.union_empty, Finset.coe_image, hE]
  change Problem.IsYes q _ ↔ Holds q (Fin S.card)
  unfold Problem.IsYes Holds
  rw [hmarked, hforeign, resLe_finset]
  constructor
  · rintro ⟨hlab, hres⟩
    refine ⟨Finite.of_fintype _, hlab, ?_⟩
    rw [hD hlab, resLe_tmap Fin.val_injective Fin.val_injective] at hres
    exact hres
  · rintro ⟨-, hlab, hres⟩
    refine ⟨hlab, ?_⟩
    rw [hD hlab, resLe_tmap Fin.val_injective Fin.val_injective]
    exact hres

end Decode

/-- The computable decoding of structures of `L q` into instances `(D, k)`. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := fun _ _ _ => rfl

end Spec

/-- Proposition 4.11: for every reduced language `L` with a gadget, `RES_set(L)` is
NP-hard (on well-formed structures). -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
