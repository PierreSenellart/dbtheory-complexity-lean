import Spec
import Proof.Basic
import DescriptiveComplexity.Hierarchy

/-!
# Reversal (Proposition 6.3)

`RES_set(L^R)` reduces to `RES_set(L)` by reversing every fact.
-/

namespace Res

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

/-! ### Reversed words and languages -/

theorem isStrictInfix_reverse {β α : List ℕ} (h : IsStrictInfix β α) :
    IsStrictInfix β.reverse α.reverse := by
  obtain ⟨δ, γ, rfl, hne⟩ := h
  refine ⟨γ.reverse, δ.reverse, by simp, ?_⟩
  intro h
  apply hne
  rw [List.append_eq_nil_iff] at h ⊢
  simpa using h.symm

/-- The reversed parameter. -/
def _root_.Problem.Param.rev (q : Param) : Param where
  alphabet := q.alphabet
  lang := q.lang.image List.reverse
  lang_sub := by
    intro α hα a ha
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    exact q.lang_sub β hβ a (List.mem_reverse.mp ha)
  reduced := by
    intro α hα β hβ hst
    obtain ⟨α', hα', rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp hβ
    have := isStrictInfix_reverse hst
    simp only [List.reverse_reverse] at this
    exact q.reduced _ hα' _ hβ' this
  repeated := by
    obtain ⟨α, hα, a, β, γ, δ, rfl⟩ := q.repeated
    refine ⟨(β ++ a :: γ ++ a :: δ).reverse, Finset.mem_image_of_mem _ hα, a, δ.reverse,
      γ.reverse, β.reverse, by simp⟩

theorem _root_.Problem.Param.rev_rev (q : Param) : q.rev.rev = q := by
  cases q
  simp only [Param.rev, Param.mk.injEq, true_and]
  ext w
  simp [Finset.mem_image]

/-! ### Walks with endpoints in sets of facts -/

/-- A walk from `x` to `y` along facts of `F`. -/
def SW {A : Type} (F : Set (ℕ × A × A)) : A → List ℕ → A → Prop
  | x, [], y => x = y
  | x, a :: w, y => ∃ z, (a, x, z) ∈ F ∧ SW F z w y

theorem swalkFrom_iff_SW {A : Type} {F : Set (ℕ × A × A)} :
    ∀ {x : A} {w : List ℕ}, SWalkFrom F x w ↔ ∃ y, SW F x w y
  | x, [] => by simp [SWalkFrom, SW]
  | x, a :: w => by
    simp only [SWalkFrom, SW]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨y, hy⟩ := (swalkFrom_iff_SW (x := z)).mp h
      exact ⟨y, z, hz, hy⟩
    · rintro ⟨y, z, hz, hy⟩
      exact ⟨z, hz, (swalkFrom_iff_SW (x := z)).mpr ⟨y, hy⟩⟩

theorem SW_append {A : Type} {F : Set (ℕ × A × A)} :
    ∀ {x z : A} {w₁ w₂ : List ℕ}, SW F x (w₁ ++ w₂) z ↔ ∃ y, SW F x w₁ y ∧ SW F y w₂ z
  | x, z, [], w₂ => by simp [SW]
  | x, z, a :: w₁, w₂ => by
    simp only [List.cons_append, SW]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨y, h1, h2⟩ := (SW_append (x := u)).mp h
      exact ⟨y, ⟨u, hu, h1⟩, h2⟩
    · rintro ⟨y, ⟨u, hu, h1⟩, h2⟩
      exact ⟨u, hu, (SW_append (x := u)).mpr ⟨y, h1, h2⟩⟩

/-- Reversing the facts reverses the walks. -/
theorem SW_rev {A B : Type} (e : B ≃ A) (S : Set (ℕ × A × A)) :
    ∀ (w : List ℕ) (b b' : B),
      SW ((fun p : ℕ × B × B => (p.1, e p.2.2, e p.2.1)) ⁻¹' S) b w b' ↔
        SW S (e b') w.reverse (e b)
  | [], b, b' => by
    simp only [SW, List.reverse_nil]
    exact ⟨fun h => by rw [h], fun h => e.injective h.symm⟩
  | a :: w, b, b' => by
    simp only [SW, List.reverse_cons]
    rw [SW_append]
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨e z, (SW_rev e S w z b').mp h, e b, hz, rfl⟩
    · rintro ⟨y, h1, z, hz, rfl⟩
      refine ⟨e.symm y, by simpa using hz, (SW_rev e S w _ b').mpr (by simpa using h1)⟩

theorem ssat_rev {A B : Type} (e : B ≃ A) (S : Set (ℕ × A × A)) (Lg : Finset (List ℕ)) :
    SSatisfies ((fun p : ℕ × B × B => (p.1, e p.2.2, e p.2.1)) ⁻¹' S) Lg ↔
      SSatisfies S (Lg.image List.reverse) := by
  constructor
  · rintro ⟨w, hw, b, hb⟩
    obtain ⟨b', hb'⟩ := swalkFrom_iff_SW.mp hb
    exact ⟨w.reverse, Finset.mem_image_of_mem _ hw, e b',
      swalkFrom_iff_SW.mpr ⟨e b, (SW_rev e S w b b').mp hb'⟩⟩
  · rintro ⟨w, hw, x, hx⟩
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y, hy⟩ := swalkFrom_iff_SW.mp hx
    refine ⟨w', hw', e.symm y, swalkFrom_iff_SW.mpr ⟨e.symm x, ?_⟩⟩
    rw [SW_rev e S w' _ _]
    simpa using hy

/-! ### The reversal interpretation -/

variable (q : Param)

/-- Defining formulas of the reversal: each fact is read backwards. -/
def revRelF : ∀ {n : ℕ}, Spec.Rel q n → (Fin n → Unit) → (Spec.L q.rev).Formula (Fin n × Fin 1)
  | _, .edge a => fun _ => Relations.formula₂ (edgeRel (q := q.rev) ⟨a.1, a.2⟩)
      (Term.var (1, 0)) (Term.var (0, 0))
  | _, .other => fun _ => Relations.formula₂ (otherRel (q := q.rev))
      (Term.var (1, 0)) (Term.var (0, 0))
  | _, .budget => fun _ => Relations.formula₁ (budgetRel (q := q.rev)) (Term.var (0, 0))

/-- The reversal interpretation. -/
def revInterp : FOInterpretation (Spec.L q.rev) (Spec.L q) Unit 1 where
  relFormula {_} R := revRelF q R

variable {q} {A : Type} [(Spec.L q.rev).Structure A]

/-- The identification of the interpreted universe with the original one. -/
def revE : (revInterp q).Map A ≃ A := (revInterp q).mapEquivSelf A

theorem rev_sfacts : SFacts q ((revInterp q).Map A) =
    (fun p : ℕ × (revInterp q).Map A × (revInterp q).Map A =>
      (p.1, revE p.2.2, revE p.2.1)) ⁻¹' SFacts q.rev A := by
  ext ⟨ℓ, b, b'⟩
  change (∃ h : ℓ ∈ q.alphabet, RelMap (edgeRel (q := q) ⟨ℓ, h⟩) ![b, b']) ↔
    (∃ h : ℓ ∈ q.rev.alphabet, RelMap (edgeRel (q := q.rev) ⟨ℓ, h⟩) ![revE b', revE b])
  refine exists_congr fun h => ?_
  rw [FOInterpretation.relMap_map]
  simp only [revInterp, revRelF, Formula.realize_rel₂]
  rfl

theorem rev_budget : Budget q ((revInterp q).Map A) = revE ⁻¹' Budget q.rev A := by
  ext b
  change RelMap (budgetRel (q := q)) ![b] ↔ RelMap (budgetRel (q := q.rev)) ![revE b]
  rw [FOInterpretation.relMap_map]
  simp only [revInterp, revRelF, Formula.realize_rel₁]
  rfl

theorem rev_other (b b' : (revInterp q).Map A) :
    RelMap (otherRel (q := q)) ![b, b'] ↔ RelMap (otherRel (q := q.rev)) ![revE b', revE b] := by
  rw [FOInterpretation.relMap_map]
  simp only [revInterp, revRelF, Formula.realize_rel₂]
  rfl

theorem rev_hasOther : HasOther q ((revInterp q).Map A) ↔ HasOther q.rev A := by
  constructor
  · rintro ⟨b, b', h⟩
    exact ⟨revE b', revE b, (rev_other b b').mp h⟩
  · rintro ⟨x, y, h⟩
    refine ⟨(revE (q := q) (A := A)).symm y, (revE (q := q) (A := A)).symm x, ?_⟩
    rw [rev_other]
    simpa using h

theorem rev_resHolds : ResHolds q ((revInterp q).Map A) ↔ ResHolds q.rev A := by
  set φ : ℕ × (revInterp q).Map A × (revInterp q).Map A → ℕ × A × A :=
    fun p => (p.1, revE p.2.2, revE p.2.1) with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [hφ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, x, y⟩
    exact ⟨(a, revE.symm y, revE.symm x), by simp [hφ]⟩
  have hbud : (Budget q ((revInterp q).Map A)).ncard = (Budget q.rev A).ncard := by
    rw [rev_budget]
    exact Set.ncard_preimage_of_injective_subset_range revE.injective
      (by rw [revE.surjective.range_eq]; exact Set.subset_univ _)
  unfold ResHolds
  rw [rev_sfacts, rev_hasOther]
  refine and_congr (revE.finite_iff) (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨R, hR, hsafe, hcard⟩
    refine ⟨φ '' R, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hR hp
    · intro hs
      apply hsafe
      have : φ ⁻¹' SFacts q.rev A \ R = φ ⁻¹' (SFacts q.rev A \ φ '' R) := by
        rw [Set.preimage_sdiff, Set.preimage_image_eq _ hinj]
      rw [this]
      exact (ssat_rev revE _ q.lang).mpr hs
    · rw [Set.ncard_image_of_injective _ hinj, ← hbud]
      exact hcard
  · rintro ⟨R, hR, hsafe, hcard⟩
    refine ⟨φ ⁻¹' R, Set.preimage_mono hR, ?_, ?_⟩
    · intro hs
      apply hsafe
      rw [← Set.preimage_sdiff] at hs
      exact (ssat_rev revE _ q.lang).mp hs
    · rw [Set.ncard_preimage_of_injective_subset_range hinj
        (by rw [hsurj.range_eq]; exact Set.subset_univ _), hbud]
      exact hcard

/-- **Reversal reduction**: `RES_set(L^R)` reduces to `RES_set(L)`. -/
def rev_reduction (q : Param) :
    (Spec.wellFormed q.rev ⊓ Spec.problem q.rev) ≤ᶠᵒ Spec.problem q where
  Tag := Unit
  dim := 1
  toInterpretation := revInterp q
  correct A _ _ _ := by
    change (Sentence.Realize _ (⊤ : (Spec.L q.rev).Sentence)) ∧ ResHolds q.rev A ↔
      ResHolds q ((revInterp q).Map A)
    rw [rev_resHolds]
    exact ⟨And.right, fun h => ⟨Sentence.realize_top _, h⟩⟩

theorem np_hard_of_rev (q : Param) (h : NP.Hard (Spec.wellFormed q.rev ⊓ Spec.problem q.rev)) :
    NP.Hard (Spec.wellFormed q ⊓ Spec.problem q) :=
  NP.hard_of_foReduction
    (FOReduction.withInvariant (rev_reduction q) (Spec.wellFormed q) fun _ _ _ => by
      change Sentence.Realize _ (⊤ : (Spec.L q).Sentence)
      exact Sentence.realize_top _)
    h

end Res
