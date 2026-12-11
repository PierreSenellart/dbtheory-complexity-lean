import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Class

/-!
# `SVC^pdr_{q_{R¬ST}}` as a counting problem on finite structures

Bienvenu, Figueira, Lafourcade, *Responsibility Measures for Conjunctive Queries
with Negation* (ICDT 2026), Proposition 4.15.

An instance `(D, α)` of `Problem` is a database over `{R, S, T}` and a fact. It is
encoded as a structure over the vocabulary `Spec.L`:

* the universe is `Fin (Problem.size I)`; its first `k` elements stand for the `k`
  constants of `D` and `α`, in increasing order, and the remaining elements are
  padding, in no relation;
* `r`, `s`, `t` hold of the tuples standing for the constants of the facts `R(·)`,
  `S(·, ·)`, `T(·)` of `D`;
* `markR`, `markS`, `markT` hold of the tuple standing for the constants of `α`: the
  one of the three named after the relation of `α`, at exactly one tuple.

The counting problem `Spec.problem` reads a database and a fact off a finite structure,
naming its elements by natural numbers through an injection, and returns
`Problem.count` of that instance when exactly one fact is marked, `0` otherwise. The
well-formedness sentence `Spec.wfSentence` says that exactly one fact is marked.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of encoded instances: the database relations `R`, `T` (unary) and
`S` (binary), and three marking relations of the same arities that together carry the
distinguished fact `α`. -/
fo_language L with sv where
  /-- `r(a)`: the fact `R(a)` is in the database. -/
  r : 1
  /-- `s(a, b)`: the fact `S(a, b)` is in the database. -/
  s : 2
  /-- `t(a)`: the fact `T(a)` is in the database. -/
  t : 1
  /-- `markR(a)`: the distinguished fact is `R(a)`. -/
  markR : 1
  /-- `markS(a, b)`: the distinguished fact is `S(a, b)`. -/
  markS : 2
  /-- `markT(a)`: the distinguished fact is `T(a)`. -/
  markT : 1

/-! ### Facts read off Boolean tables -/

section Tables

variable {A : Type} [Fintype A]

/-- The facts over `{R, S, T}` given by three Boolean tables on a finite type `A`
(`r` for `R`, `s` for `S`, `t` for `T`), the element `a` being named by the constant
`ι a`. -/
def factsOf (r : A → Bool) (s : A → A → Bool) (t : A → Bool) (ι : A → ℕ) :
    Finset Problem.Fact :=
  (Finset.univ.filter (fun a => r a = true)).image (fun a => Problem.Fact.R (ι a)) ∪
    (Finset.univ.filter (fun p : A × A => s p.1 p.2 = true)).image
      (fun p => Problem.Fact.S (ι p.1) (ι p.2)) ∪
    (Finset.univ.filter (fun a => t a = true)).image (fun a => Problem.Fact.T (ι a))

variable {r : A → Bool} {s : A → A → Bool} {t : A → Bool} {ι : A → ℕ}

@[simp]
theorem mem_factsOf_R {c : ℕ} :
    Problem.Fact.R c ∈ factsOf r s t ι ↔ ∃ a, r a = true ∧ ι a = c := by
  simp [factsOf]

@[simp]
theorem mem_factsOf_S {c d : ℕ} :
    Problem.Fact.S c d ∈ factsOf r s t ι ↔ ∃ a b, s a b = true ∧ ι a = c ∧ ι b = d := by
  simp [factsOf]

@[simp]
theorem mem_factsOf_T {c : ℕ} :
    Problem.Fact.T c ∈ factsOf r s t ι ↔ ∃ a, t a = true ∧ ι a = c := by
  simp [factsOf]

end Tables

/-! ### Renaming constants -/

section Renaming

open Problem

/-- Rename the constants of a fact by `f`. -/
def mapFact (f : ℕ → ℕ) : Fact → Fact
  | .R a => .R (f a)
  | .S a b => .S (f a) (f b)
  | .T a => .T (f a)

theorem consts_mapFact (f : ℕ → ℕ) (φ : Fact) : (mapFact f φ).consts = φ.consts.image f := by
  cases φ <;> simp [mapFact, Fact.consts, Finset.image_insert]

theorem mapFact_injOn {f : ℕ → ℕ} {C : Finset ℕ} (hf : Set.InjOn f ↑C) {φ ψ : Fact}
    (hφ : φ.consts ⊆ C) (hψ : ψ.consts ⊆ C) (h : mapFact f φ = mapFact f ψ) : φ = ψ := by
  cases φ <;> cases ψ <;> simp_all [mapFact, Fact.consts, Finset.insert_subset_iff] <;>
    first
    | exact hf hφ hψ h
    | exact ⟨hf hφ.1 hψ.1 h.1, hf hφ.2 hψ.2 h.2⟩

theorem consts_subset_adom {D : Finset Fact} {φ : Fact} (h : φ ∈ D) : φ.consts ⊆ adom D :=
  Finset.subset_biUnion_of_mem _ h

theorem mem_adom_of_R {D : Finset Fact} {x : ℕ} (h : Fact.R x ∈ D) : x ∈ adom D :=
  consts_subset_adom h (by simp [Fact.consts])

theorem mem_adom_of_T {D : Finset Fact} {x : ℕ} (h : Fact.T x ∈ D) : x ∈ adom D :=
  consts_subset_adom h (by simp [Fact.consts])

/-- A subset `B` of `D` contains a positive support of `q_{R¬ST}` exactly when it has
facts `R(x)` and `T(y)` with `S(x, y) ∉ D`. -/
theorem hasSupport_iff {D B : Finset Fact} (hB : B ⊆ D) :
    (∃ B' ∈ B.powerset, IsPositiveSupport D B') ↔
      ∃ x y, Fact.R x ∈ B ∧ Fact.T y ∈ B ∧ Fact.S x y ∉ D := by
  constructor
  · rintro ⟨B', hB', -, x, -, y, -, hR, hS, hT⟩
    rw [Finset.mem_powerset] at hB'
    simp only [posWithContext, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false, SignedFact.pos.injEq, exists_eq_right, false_or,
      SignedFact.neg.injEq] at hR hS hT
    refine ⟨x, y, hB' hR, hB' hT, ?_⟩
    simp only [Problem.negPart, Finset.mem_sdiff] at hS
    exact hS.2
  · rintro ⟨x, y, hR, hT, hS⟩
    refine ⟨B, Finset.mem_powerset.mpr le_rfl, hB, x, ?_, y, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨.pos (.R x),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hR), by
          simp [SignedFact.consts, Fact.consts]⟩
    · exact Finset.mem_biUnion.mpr ⟨.pos (.T y),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT), by
          simp [SignedFact.consts, Fact.consts]⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hR)
    · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
      simp only [Problem.negPart, Finset.mem_sdiff, allFacts, Finset.mem_union, Finset.mem_image,
        Finset.mem_product]
      refine ⟨Or.inl (Or.inr ⟨(x, y), ⟨mem_adom_of_R (hB hR), mem_adom_of_T (hB hT)⟩, rfl⟩), hS⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)

theorem mapFact_eq_R {f : ℕ → ℕ} {φ : Fact} {x' : ℕ} :
    mapFact f φ = .R x' ↔ ∃ x, φ = .R x ∧ f x = x' := by
  cases φ <;> simp [mapFact]

theorem mapFact_eq_T {f : ℕ → ℕ} {φ : Fact} {y' : ℕ} :
    mapFact f φ = .T y' ↔ ∃ y, φ = .T y ∧ f y = y' := by
  cases φ <;> simp [mapFact]

theorem hasSupport_iff_image {f : ℕ → ℕ} {D B : Finset Fact} (hf : Set.InjOn f ↑(adom D))
    (hB : B ⊆ D) : (∃ x y, Fact.R x ∈ B.image (mapFact f) ∧ Fact.T y ∈ B.image (mapFact f) ∧
      Fact.S x y ∉ D.image (mapFact f)) ↔ ∃ x y, Fact.R x ∈ B ∧ Fact.T y ∈ B ∧ Fact.S x y ∉ D := by
  constructor
  · rintro ⟨x', y', hR, hT, hS⟩
    obtain ⟨φ, hφ, hφR⟩ := Finset.mem_image.mp hR
    obtain ⟨x, rfl, rfl⟩ := mapFact_eq_R.mp hφR
    obtain ⟨ψ, hψ, hψT⟩ := Finset.mem_image.mp hT
    obtain ⟨y, rfl, rfl⟩ := mapFact_eq_T.mp hψT
    exact ⟨x, y, hφ, hψ, fun h => hS (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
  · rintro ⟨x, y, hR, hT, hS⟩
    refine ⟨f x, f y, Finset.mem_image.mpr ⟨_, hR, rfl⟩, Finset.mem_image.mpr ⟨_, hT, rfl⟩, ?_⟩
    rintro h
    obtain ⟨ψ, hψ, hψS⟩ := Finset.mem_image.mp h
    have hxy : (Fact.S x y).consts ⊆ adom D := by
      simp [Fact.consts, Finset.insert_subset_iff, mem_adom_of_R (hB hR), mem_adom_of_T (hB hT)]
    have := mapFact_injOn hf (consts_subset_adom hψ) hxy hψS
    exact hS (this ▸ hψ)

/-- `ξ^pdr` is invariant under a renaming of the constants that is injective on the
active domain. -/
theorem xiPdr_image {f : ℕ → ℕ} {D B : Finset Fact} (hf : Set.InjOn f ↑(adom D))
    (hB : B ⊆ D) : xiPdr (D.image (mapFact f)) (B.image (mapFact f)) = xiPdr D B := by
  have key : (∃ x y, Fact.R x ∈ B.image (mapFact f) ∧ Fact.T y ∈ B.image (mapFact f) ∧
      Fact.S x y ∉ D.image (mapFact f)) ↔ ∃ x y, Fact.R x ∈ B ∧ Fact.T y ∈ B ∧ Fact.S x y ∉ D :=
    hasSupport_iff_image hf hB
  unfold xiPdr
  by_cases hc : ∃ x y, Fact.R x ∈ B ∧ Fact.T y ∈ B ∧ Fact.S x y ∉ D
  · rw [ite_eq_left_of_eq_true _ _
        (eq_true ((hasSupport_iff (Finset.image_subset_image hB)).mpr (key.mpr hc))),
      ite_eq_left_of_eq_true _ _ (eq_true ((hasSupport_iff hB).mpr hc))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false
        (fun h => hc (key.mp ((hasSupport_iff (Finset.image_subset_image hB)).mp h)))),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc ((hasSupport_iff hB).mp h)))]

/-- The facts of `D`, renamed by a map injective on their constants. -/
noncomputable def renameEquiv {f : ℕ → ℕ} {D : Finset Fact} (hf : Set.InjOn f ↑(adom D)) :
    D ≃ D.image (mapFact f) :=
  Equiv.ofBijective (fun x => ⟨mapFact f x.1, Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun x y h => Subtype.ext (mapFact_injOn hf (consts_subset_adom x.2)
        (consts_subset_adom y.2) (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem renameEquiv_val {f : ℕ → ℕ} {D : Finset Fact} (hf : Set.InjOn f ↑(adom D)) (x : D) :
    (renameEquiv hf x).1 = mapFact f x.1 :=
  rfl

theorem renameEquiv_symm_val {f : ℕ → ℕ} {D : Finset Fact} (hf : Set.InjOn f ↑(adom D))
    (y : D.image (mapFact f)) : mapFact f ((renameEquiv hf).symm y).1 = y.1 := by
  rw [← renameEquiv_val hf, Equiv.apply_symm_apply]

/-- **`count` is invariant under a renaming of the constants** that is injective on the
constants of the instance. -/
theorem count_map (f : ℕ → ℕ) (D : Finset Fact) (α : Fact)
    (hf : Set.InjOn f ↑(adom D ∪ α.consts)) :
    count ⟨D.image (mapFact f), mapFact f α⟩ = count ⟨D, α⟩ := by
  have hfD : Set.InjOn f ↑(adom D) := hf.mono (by simp)
  unfold count
  congr 1
  simp only [shapleyNumerator]
  by_cases hα : α ∈ D
  swap
  · have hα' : mapFact f α ∉ D.image (mapFact f) := by
      intro h
      obtain ⟨β, hβ, hβα⟩ := Finset.mem_image.mp h
      exact hα (mapFact_injOn hf ((consts_subset_adom hβ).trans Finset.subset_union_left)
        Finset.subset_union_right hβα ▸ hβ)
    rw [dite_eq_right hα, dite_eq_right hα']
  have hα' : mapFact f α ∈ D.image (mapFact f) := Finset.mem_image_of_mem _ hα
  rw [dite_eq_left hα, dite_eq_left hα']
  set σ := renameEquiv hfD
  have hc : (D.image (mapFact f)).card = D.card := Finset.card_image_of_injOn
    fun x hx y hy h => mapFact_injOn hfD (consts_subset_adom hx) (consts_subset_adom hy) h
  have hσα : σ.symm ⟨mapFact f α, hα'⟩ = ⟨α, hα⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  symm
  refine Fintype.sum_equiv (σ.equivCongr (finCongr hc.symm)) _ _ fun e => ?_
  simp only [Equiv.equivCongr_apply_apply, hσα]
  have hpred : ((D.image (mapFact f)).attach.filter (fun β =>
        (finCongr hc.symm) (e (σ.symm β)) < (finCongr hc.symm) (e ⟨α, hα⟩))).map
        (Function.Embedding.subtype _) =
      ((D.attach.filter (fun β => e β < e ⟨α, hα⟩)).map
        (Function.Embedding.subtype _)).image (mapFact f) := by
    ext ψ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Finset.mem_image, finCongr_apply, Fin.lt_def,
      Fin.val_cast]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨_, ⟨σ.symm β, hβ, rfl⟩, renameEquiv_symm_val hfD β⟩
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      refine ⟨σ β, ?_, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hβ
  rw [hpred, ← Finset.image_insert]
  have hsub : (D.attach.filter (fun β => e β < e ⟨α, hα⟩)).map
      (Function.Embedding.subtype _) ⊆ D := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Finset.mem_map.mp hx
    exact β.2
  rw [xiPdr_image hfD (Finset.insert_subset hα hsub), xiPdr_image hfD hsub]

/-- The count read off a database `D` and a set `M` of marked facts: the count of
`(D, α)` when `M = {α}`, and `0` when `M` is not a singleton. -/
def valueOf (D M : Finset Fact) : ℕ :=
  if M.card = 1 then ∑ φ ∈ M, count ⟨D, φ⟩ else 0

theorem valueOf_singleton (D : Finset Fact) (α : Fact) : valueOf D {α} = count ⟨D, α⟩ := by
  simp [valueOf]

theorem valueOf_map (f : ℕ → ℕ) (D M : Finset Fact) (hf : Set.InjOn f ↑(adom D ∪ adom M)) :
    valueOf (D.image (mapFact f)) (M.image (mapFact f)) = valueOf D M := by
  have hM : Set.InjOn (mapFact f) ↑M := fun x hx y hy h =>
    mapFact_injOn hf ((consts_subset_adom hx).trans Finset.subset_union_right)
      ((consts_subset_adom hy).trans Finset.subset_union_right) h
  unfold valueOf
  rw [Finset.card_image_of_injOn hM, Finset.sum_image hM]
  congr 1
  refine Finset.sum_congr rfl fun φ hφ => count_map f D φ (hf.mono ?_)
  exact Finset.coe_subset.mpr (Finset.union_subset_union le_rfl (consts_subset_adom hφ))

end Renaming

/-! ### Facts read off tables, renamed -/

/-- Exactly one fact is given by the tables: one element in `r` and none in `s` or
`t`, or one pair in `s` and nothing in `r` or `t`, or one element in `t` and nothing
in `r` or `s`. -/
def ExactlyOne {A : Type} (r : A → Bool) (s : A → A → Bool) (t : A → Bool) : Prop :=
  ((∃ x, r x = true ∧ ∀ y, r y = true → y = x) ∧ (¬∃ x y, s x y = true) ∧
      ¬∃ x, t x = true) ∨
    ((¬∃ x, r x = true) ∧ (∃ x y, s x y = true ∧ ∀ u v, s u v = true → u = x ∧ v = y) ∧
      ¬∃ x, t x = true) ∨
    ((¬∃ x, r x = true) ∧ (¬∃ x y, s x y = true) ∧
      ∃ x, t x = true ∧ ∀ y, t y = true → y = x)

section TablesRenaming

variable {A : Type} [Fintype A] {r : A → Bool} {s : A → A → Bool} {t : A → Bool}

theorem factsOf_comp (h : ℕ → ℕ) (ι : A → ℕ) :
    factsOf r s t (h ∘ ι) = (factsOf r s t ι).image (mapFact h) := by
  simp [factsOf, Finset.image_union, Finset.image_image, Function.comp_def, mapFact]

theorem mem_adom_factsOf (P : A → Prop) (hr : ∀ a, r a = true → P a)
    (hs : ∀ a b, s a b = true → P a ∧ P b) (ht : ∀ a, t a = true → P a) {ι : A → ℕ} {c : ℕ}
    (hc : c ∈ Problem.adom (factsOf r s t ι)) : ∃ a, P a ∧ ι a = c := by
  obtain ⟨φ, hφ, hcφ⟩ := Finset.mem_biUnion.mp hc
  cases φ with
  | R x =>
    obtain ⟨a, ha, rfl⟩ := mem_factsOf_R.mp hφ
    simp only [Problem.Fact.consts, Finset.mem_singleton] at hcφ
    exact ⟨a, hr a ha, hcφ.symm⟩
  | S x y =>
    obtain ⟨a, b, hab, rfl, rfl⟩ := mem_factsOf_S.mp hφ
    simp only [Problem.Fact.consts, Finset.mem_insert, Finset.mem_singleton] at hcφ
    rcases hcφ with rfl | rfl
    exacts [⟨a, (hs a b hab).1, rfl⟩, ⟨b, (hs a b hab).2, rfl⟩]
  | T x =>
    obtain ⟨a, ha, rfl⟩ := mem_factsOf_T.mp hφ
    simp only [Problem.Fact.consts, Finset.mem_singleton] at hcφ
    exact ⟨a, ht a ha, hcφ.symm⟩

theorem factsOf_eq_singleton_iff {ι : A → ℕ} (hι : Function.Injective ι) :
    (∃ φ, factsOf r s t ι = {φ}) ↔ ExactlyOne r s t := by
  constructor
  · rintro ⟨φ, hφ⟩
    have mem : ∀ ψ, ψ ∈ factsOf r s t ι ↔ ψ = φ := fun ψ => by rw [hφ, Finset.mem_singleton]
    have hR : ∀ a, r a = true → Problem.Fact.R (ι a) = φ := fun a ha =>
      (mem _).mp (mem_factsOf_R.mpr ⟨a, ha, rfl⟩)
    have hS : ∀ a b, s a b = true → Problem.Fact.S (ι a) (ι b) = φ := fun a b hab =>
      (mem _).mp (mem_factsOf_S.mpr ⟨a, b, hab, rfl, rfl⟩)
    have hT : ∀ a, t a = true → Problem.Fact.T (ι a) = φ := fun a ha =>
      (mem _).mp (mem_factsOf_T.mpr ⟨a, ha, rfl⟩)
    have hφ' := (mem φ).mpr rfl
    cases φ with
    | R c =>
      obtain ⟨a, ha, rfl⟩ := mem_factsOf_R.mp hφ'
      refine Or.inl ⟨⟨a, ha, fun y hy => hι (by simpa using hR y hy)⟩,
        fun ⟨x, y, h⟩ => ?_, fun ⟨x, h⟩ => ?_⟩
      · exact absurd (hS x y h) (by simp)
      · exact absurd (hT x h) (by simp)
    | S c d =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := mem_factsOf_S.mp hφ'
      refine Or.inr (Or.inl ⟨fun ⟨x, h⟩ => ?_, ⟨a, b, hab, fun u v huv => ?_⟩, fun ⟨x, h⟩ => ?_⟩)
      · exact absurd (hR x h) (by simp)
      · have := hS u v huv
        simp only [Problem.Fact.S.injEq] at this
        exact ⟨hι this.1, hι this.2⟩
      · exact absurd (hT x h) (by simp)
    | T c =>
      obtain ⟨a, ha, rfl⟩ := mem_factsOf_T.mp hφ'
      refine Or.inr (Or.inr ⟨fun ⟨x, h⟩ => ?_, fun ⟨x, y, h⟩ => ?_,
        ⟨a, ha, fun y hy => hι (by simpa using hT y hy)⟩⟩)
      · exact absurd (hR x h) (by simp)
      · exact absurd (hS x y h) (by simp)
  · rintro (⟨⟨x, hx, hu⟩, hns, hnt⟩ | ⟨hnr, ⟨x, y, hxy, hu⟩, hnt⟩ | ⟨hnr, hns, ⟨x, hx, hu⟩⟩)
    · refine ⟨.R (ι x), Finset.ext fun ψ => ?_⟩
      cases ψ with
      | R c => simp only [mem_factsOf_R, Finset.mem_singleton, Problem.Fact.R.injEq]
               exact ⟨fun ⟨a, ha, hac⟩ => hac ▸ hu a ha ▸ rfl, fun h => ⟨x, hx, h.symm⟩⟩
      | S c d => simp only [mem_factsOf_S, Finset.mem_singleton, reduceCtorEq, iff_false]
                 exact fun ⟨a, b, h, _⟩ => hns ⟨a, b, h⟩
      | T c => simp only [mem_factsOf_T, Finset.mem_singleton, reduceCtorEq, iff_false]
               exact fun ⟨a, h, _⟩ => hnt ⟨a, h⟩
    · refine ⟨.S (ι x) (ι y), Finset.ext fun ψ => ?_⟩
      cases ψ with
      | R c => simp only [mem_factsOf_R, Finset.mem_singleton, reduceCtorEq, iff_false]
               exact fun ⟨a, h, _⟩ => hnr ⟨a, h⟩
      | S c d =>
        simp only [mem_factsOf_S, Finset.mem_singleton, Problem.Fact.S.injEq]
        refine ⟨fun ⟨a, b, hab, hac, hbd⟩ => ?_, fun ⟨h1, h2⟩ => ⟨x, y, hxy, h1.symm, h2.symm⟩⟩
        obtain ⟨rfl, rfl⟩ := hu a b hab
        exact ⟨hac.symm, hbd.symm⟩
      | T c => simp only [mem_factsOf_T, Finset.mem_singleton, reduceCtorEq, iff_false]
               exact fun ⟨a, h, _⟩ => hnt ⟨a, h⟩
    · refine ⟨.T (ι x), Finset.ext fun ψ => ?_⟩
      cases ψ with
      | R c => simp only [mem_factsOf_R, Finset.mem_singleton, reduceCtorEq, iff_false]
               exact fun ⟨a, h, _⟩ => hnr ⟨a, h⟩
      | S c d => simp only [mem_factsOf_S, Finset.mem_singleton, reduceCtorEq, iff_false]
                 exact fun ⟨a, b, h, _⟩ => hns ⟨a, b, h⟩
      | T c => simp only [mem_factsOf_T, Finset.mem_singleton, Problem.Fact.T.injEq]
               exact ⟨fun ⟨a, ha, hac⟩ => hac ▸ hu a ha ▸ rfl, fun h => ⟨x, hx, h.symm⟩⟩

end TablesRenaming

section TablesEquiv

variable {A B : Type} [Fintype A] [Fintype B]

theorem factsOf_equiv (e : A ≃ B) (r : B → Bool) (s : B → B → Bool) (t : B → Bool)
    (ι : B → ℕ) :
    factsOf (r ∘ e) (fun a b => s (e a) (e b)) (t ∘ e) (ι ∘ e) = factsOf r s t ι := by
  ext φ
  cases φ <;> simp only [mem_factsOf_R, mem_factsOf_S, mem_factsOf_T]
  · exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨b, h⟩ => ⟨e.symm b, by simpa using h⟩⟩
  · exact ⟨fun ⟨a, b, h⟩ => ⟨e a, e b, h⟩,
      fun ⟨a, b, h⟩ => ⟨e.symm a, e.symm b, by simpa using h⟩⟩
  · exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨b, h⟩ => ⟨e.symm b, by simpa using h⟩⟩

end TablesEquiv

/-! ### The counting problem on structures -/

section Structures

variable {A : Type} [Spec.L.Structure A]

open Classical in
/-- The truth table of a unary symbol in a structure. -/
noncomputable def table₁ (R : Spec.L.Relations 1) : A → Bool :=
  fun a => decide (RelMap R ![a])

open Classical in
/-- The truth table of a binary symbol in a structure. -/
noncomputable def table₂ (R : Spec.L.Relations 2) : A → A → Bool :=
  fun a b => decide (RelMap R ![a, b])

theorem table₁_eq_true (R : Spec.L.Relations 1) (a : A) : table₁ R a = true ↔ RelMap R ![a] := by
  simp [table₁]

theorem table₂_eq_true (R : Spec.L.Relations 2) (a b : A) :
    table₂ R a b = true ↔ RelMap R ![a, b] := by
  simp [table₂]

/-- The database of a finite structure, its elements being named by `ι`: the facts
`R(ι a)`, `S(ι a, ι b)`, `T(ι a)` for the tuples in the relations `r`, `s`, `t`. -/
noncomputable def dbOf [Fintype A] (ι : A → ℕ) : Finset Problem.Fact :=
  factsOf (table₁ svR) (table₂ svS) (table₁ svT) ι

/-- The marked facts of a finite structure, its elements being named by `ι`: the facts
`R(ι a)`, `S(ι a, ι b)`, `T(ι a)` for the tuples in the relations `markR`, `markS`,
`markT`. -/
noncomputable def markedOf [Fintype A] (ι : A → ℕ) : Finset Problem.Fact :=
  factsOf (table₁ svMarkR) (table₂ svMarkS) (table₁ svMarkT) ι

variable (A) in
open Classical in
/-- The count of a structure: on a finite structure whose elements are numbered
`0, …, n - 1` (by an arbitrary bijection with `Fin n`), `Problem.count` of the read
database and of its marked fact if exactly one fact is marked, and `0` if not; `0` on
an infinite structure. -/
noncomputable def countOf : ℕ :=
  if _ : Finite A then
    letI := Fintype.ofFinite A
    valueOf (dbOf fun a => (Fintype.equivFin A a : ℕ))
      (markedOf fun a => (Fintype.equivFin A a : ℕ))
  else 0

theorem valueOf_indep (i₁ i₂ : Fintype A) (ι₁ ι₂ : A → ℕ) (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) :
    valueOf (@dbOf A _ i₁ ι₁) (@markedOf A _ i₁ ι₁) =
      valueOf (@dbOf A _ i₂ ι₂) (@markedOf A _ i₂ ι₂) := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  set h := Function.extend ι₁ ι₂ id
  have hh : ι₂ = h ∘ ι₁ := funext fun a => (h₁.extend_apply ι₂ id a).symm
  have hD : dbOf ι₂ = (dbOf ι₁).image (mapFact h) := by
    rw [dbOf, dbOf, ← factsOf_comp, ← hh]
  have hM : markedOf ι₂ = (markedOf ι₁).image (mapFact h) := by
    rw [markedOf, markedOf, ← factsOf_comp, ← hh]
  rw [hD, hM, valueOf_map]
  have hrange : ∀ c ∈ Problem.adom (dbOf ι₁) ∪ Problem.adom (markedOf ι₁), ∃ a, ι₁ a = c := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨a, -, ha⟩ := mem_adom_factsOf (fun _ => True) (fun _ _ => trivial)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) hc
      exact ⟨a, ha⟩
    · obtain ⟨a, -, ha⟩ := mem_adom_factsOf (fun _ => True) (fun _ _ => trivial)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) hc
      exact ⟨a, ha⟩
  intro c hc d hd hcd
  obtain ⟨a, rfl⟩ := hrange c hc
  obtain ⟨b, rfl⟩ := hrange d hd
  rw [← Function.comp_apply (f := h), ← Function.comp_apply (f := h) (x := b), ← hh] at hcd
  rw [h₂ hcd]

/-- The count of a finite structure, read through any injective naming of its
elements. -/
theorem countOf_eq [Fintype A] (ι : A → ℕ) (hι : Function.Injective ι) :
    countOf A = valueOf (dbOf ι) (markedOf ι) := by
  rw [countOf, dite_eq_left (Finite.of_fintype A)]
  exact valueOf_indep _ _ _ _
    (Fin.val_injective.comp (@Fintype.equivFin A (Fintype.ofFinite A)).injective) hι

theorem table₁_equiv {B : Type} [Spec.L.Structure B] (e : A ≃[Spec.L] B)
    (R : Spec.L.Relations 1) : table₁ (A := B) R ∘ e = table₁ (A := A) R := by
  funext a
  refine Bool.eq_iff_iff.mpr ?_
  rw [Function.comp_apply, table₁_eq_true, table₁_eq_true]
  have : (e : A → B) ∘ ![a] = ![e a] := by
    ext i
    fin_cases i
    rfl
  rw [← this, e.map_rel]

theorem table₂_equiv {B : Type} [Spec.L.Structure B] (e : A ≃[Spec.L] B)
    (R : Spec.L.Relations 2) (a b : A) : table₂ (A := B) R (e a) (e b) = table₂ (A := A) R a b := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [table₂_eq_true, table₂_eq_true]
  have : (e : A → B) ∘ ![a, b] = ![e a, e b] := by
    ext i
    fin_cases i <;> rfl
  rw [← this, e.map_rel]

theorem countOf_iso {B : Type} [Spec.L.Structure B] (e : A ≃[Spec.L] B) :
    countOf A = countOf B := by
  by_cases hA : Finite A
  · have hB : Finite B := Finite.of_equiv A e.toEquiv
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    let ι : B → ℕ := fun b => (Fintype.equivFin B b : ℕ)
    have hι : Function.Injective ι := Fin.val_injective.comp (Fintype.equivFin B).injective
    rw [countOf_eq (ι ∘ e) (hι.comp e.injective), countOf_eq ι hι]
    have hD : dbOf (A := A) (ι ∘ e) = dbOf (A := B) ι := by
      rw [dbOf, dbOf, ← factsOf_equiv e.toEquiv]
      congr 1
      · exact (table₁_equiv e svR).symm
      · funext a b
        exact (table₂_equiv e svS a b).symm
      · exact (table₁_equiv e svT).symm
    have hM : markedOf (A := A) (ι ∘ e) = markedOf (A := B) ι := by
      rw [markedOf, markedOf, ← factsOf_equiv e.toEquiv]
      congr 1
      · exact (table₁_equiv e svMarkR).symm
      · funext a b
        exact (table₂_equiv e svMarkS a b).symm
      · exact (table₁_equiv e svMarkT).symm
    rw [hD, hM]
  · have hB : ¬Finite B := fun h => hA (Finite.of_equiv B e.toEquiv.symm)
    rw [countOf, countOf, dite_eq_right hA, dite_eq_right hB]

end Structures

/-- **The counting problem** on finite `Spec.L`-structures: the numerator
`|D|! · Sh(D, ξ^pdr_{q_{R¬ST}}, α)` of the instance read off the structure (`Spec.countOf`). -/
noncomputable def problem : CountingProblem Spec.L where
  Count A _ := countOf A
  iso_invariant e := countOf_iso e

/-- **Well-formedness**: exactly one fact is marked, i.e. exactly one tuple lies in
`markR`, `markS` and `markT` together. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% ((∃ x, svMarkR(x) ∧ ∀ y, svMarkR(y) → y ≐ x) ∧ (¬ (∃ x y, svMarkS(x, y))) ∧
        ¬ (∃ x, svMarkT(x))) ∨
      ((¬ (∃ x, svMarkR(x))) ∧ (∃ x y, svMarkS(x, y) ∧ ∀ u v, svMarkS(u, v) → u ≐ x ∧ v ≐ y) ∧
        ¬ (∃ x, svMarkT(x))) ∨
      ((¬ (∃ x, svMarkR(x))) ∧ (¬ (∃ x y, svMarkS(x, y))) ∧
        ∃ x, svMarkT(x) ∧ ∀ y, svMarkT(y) → y ≐ x)

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem Spec.L :=
  DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [Spec.L.Structure A] :
    A ⊨ wfSentence ↔ ExactlyOne (table₁ (A := A) svMarkR) (table₂ svMarkS) (table₁ svMarkT) := by
  simp only [wfSentence, ExactlyOne, table₁_eq_true, table₂_eq_true]
  simp [Sentence.Realize, Fin.exists_fin_succ_pi, Fin.forall_fin_succ_pi]

end Spec

namespace Spec

/-! ### The encoding -/

section Encoding

/-- The constants of an instance: those of the facts of `D` and of `α`. -/
def instConsts (I : Problem.Instance) : Finset ℕ :=
  Problem.adom I.db ∪ I.fact.consts

/-- The constants of an instance, in increasing order. -/
def constList (I : Problem.Instance) : List ℕ :=
  (instConsts I).sort

/-- The constant that the element `j` of the universe stands for, when
`j < (constList I).length`. -/
def constAt (I : Problem.Instance) (j : ℕ) : ℕ :=
  (constList I).getD j 0

/-- **The encoding** of an instance `(D, α)`. The universe is `Fin (Problem.size I)`.
The element `j` stands for the `j`-th constant of the instance in increasing order
(`constAt I j`) when `j < (constList I).length`; the other elements are in no
relation. `r`, `s`, `t` hold of the tuples standing for the constants of the facts of
`D`, and `markR`, `markS`, `markT` of the tuple standing for the constants of `α`, in
the relation of `α`'s symbol. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ I := Fin (Problem.size I)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {n} R :=
    match n, R with
    | _, .r => fun x => decide ((x 0).val < (constList I).length ∧
        Problem.Fact.R (constAt I (x 0)) ∈ I.db)
    | _, .s => fun x => decide ((x 0).val < (constList I).length ∧
        (x 1).val < (constList I).length ∧
        Problem.Fact.S (constAt I (x 0)) (constAt I (x 1)) ∈ I.db)
    | _, .t => fun x => decide ((x 0).val < (constList I).length ∧
        Problem.Fact.T (constAt I (x 0)) ∈ I.db)
    | _, .markR => fun x => decide ((x 0).val < (constList I).length ∧
        Problem.Fact.R (constAt I (x 0)) = I.fact)
    | _, .markS => fun x => decide ((x 0).val < (constList I).length ∧
        (x 1).val < (constList I).length ∧
        Problem.Fact.S (constAt I (x 0)) (constAt I (x 1)) = I.fact)
    | _, .markT => fun x => decide ((x 0).val < (constList I).length ∧
        Problem.Fact.T (constAt I (x 0)) = I.fact)
  card_le := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size :=
  rfl

theorem card_consts_le_size (φ : Problem.Fact) : φ.consts.card ≤ φ.size := by
  have h1 : ∀ a, 1 ≤ Problem.bitLength a := fun a => le_max_left _ _
  cases φ with
  | R a => simp [Problem.Fact.consts, Problem.Fact.size]
  | S a b =>
    simp only [Problem.Fact.consts, Problem.Fact.size]
    have := Finset.card_le_two (a := a) (b := b)
    have := h1 a
    have := h1 b
    omega
  | T a => simp [Problem.Fact.consts, Problem.Fact.size]

theorem length_constList_le (I : Problem.Instance) :
    (constList I).length ≤ Problem.size I := by
  rw [constList, Finset.length_sort]
  unfold instConsts Problem.size
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_consts_le_size _))
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun φ _ => card_consts_le_size φ)

theorem exists_index {I : Problem.Instance} {c : ℕ} (hc : c ∈ instConsts I) :
    ∃ j : encoding.Univ I, j.val < (constList I).length ∧ constAt I j.val = c := by
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort _).mpr hc :
    c ∈ constList I)
  refine ⟨⟨k, lt_of_lt_of_le hk (length_constList_le I)⟩, hk, ?_⟩
  simp only [constAt, constList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkc]

theorem constAt_injOn (I : Problem.Instance) :
    Set.InjOn (constAt I) {k | k < (constList I).length} := by
  intro a ha b hb h
  simp only [constAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.getD_some] at h
  exact (Finset.sort_nodup _ _).getElem_inj_iff.mp h

section Tables

variable (I : Problem.Instance) (j k : encoding.Univ I)

theorem enc_r : table₁ svR j = true ↔
    j.val < (constList I).length ∧ Problem.Fact.R (constAt I j.val) ∈ I.db := by
  rw [table₁_eq_true]
  exact decide_eq_true_iff

theorem enc_s : table₂ svS j k = true ↔ j.val < (constList I).length ∧
    k.val < (constList I).length ∧ Problem.Fact.S (constAt I j.val) (constAt I k.val) ∈ I.db := by
  rw [table₂_eq_true]
  exact decide_eq_true_iff

theorem enc_t : table₁ svT j = true ↔
    j.val < (constList I).length ∧ Problem.Fact.T (constAt I j.val) ∈ I.db := by
  rw [table₁_eq_true]
  exact decide_eq_true_iff

theorem enc_markR : table₁ svMarkR j = true ↔
    j.val < (constList I).length ∧ Problem.Fact.R (constAt I j.val) = I.fact := by
  rw [table₁_eq_true]
  exact decide_eq_true_iff

theorem enc_markS : table₂ svMarkS j k = true ↔ j.val < (constList I).length ∧
    k.val < (constList I).length ∧ Problem.Fact.S (constAt I j.val) (constAt I k.val) = I.fact := by
  rw [table₂_eq_true]
  exact decide_eq_true_iff

theorem enc_markT : table₁ svMarkT j = true ↔
    j.val < (constList I).length ∧ Problem.Fact.T (constAt I j.val) = I.fact := by
  rw [table₁_eq_true]
  exact decide_eq_true_iff

end Tables

theorem enc_dbOf (I : Problem.Instance) :
    dbOf (A := encoding.Univ I) (constAt I ∘ Fin.val) = I.db := by
  have hD : ∀ {φ}, φ ∈ I.db → φ.consts ⊆ instConsts I := fun h =>
    (consts_subset_adom h).trans Finset.subset_union_left
  ext φ
  cases φ with
  | R c =>
    simp only [dbOf, mem_factsOf_R, enc_r]
    constructor
    · rintro ⟨j, ⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hD h (by simp [Problem.Fact.consts]))
      exact ⟨j, ⟨hj, h⟩, rfl⟩
  | S c d =>
    simp only [dbOf, mem_factsOf_S, enc_s]
    constructor
    · rintro ⟨j, k, ⟨-, -, h⟩, rfl, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hD h (by simp [Problem.Fact.consts]))
      obtain ⟨k, hk, rfl⟩ := exists_index (c := d) (hD h (by simp [Problem.Fact.consts]))
      exact ⟨j, k, ⟨hj, hk, h⟩, rfl, rfl⟩
  | T c =>
    simp only [dbOf, mem_factsOf_T, enc_t]
    constructor
    · rintro ⟨j, ⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hD h (by simp [Problem.Fact.consts]))
      exact ⟨j, ⟨hj, h⟩, rfl⟩

theorem enc_markedOf (I : Problem.Instance) :
    markedOf (A := encoding.Univ I) (constAt I ∘ Fin.val) = {I.fact} := by
  have hα : I.fact.consts ⊆ instConsts I := Finset.subset_union_right
  ext φ
  rw [Finset.mem_singleton]
  cases φ with
  | R c =>
    simp only [markedOf, mem_factsOf_R, enc_markR]
    constructor
    · rintro ⟨j, ⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hα (by simp [← h, Problem.Fact.consts]))
      exact ⟨j, ⟨hj, h⟩, rfl⟩
  | S c d =>
    simp only [markedOf, mem_factsOf_S, enc_markS]
    constructor
    · rintro ⟨j, k, ⟨-, -, h⟩, rfl, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hα (by simp [← h, Problem.Fact.consts]))
      obtain ⟨k, hk, rfl⟩ := exists_index (c := d) (hα (by simp [← h, Problem.Fact.consts]))
      exact ⟨j, k, ⟨hj, hk, h⟩, rfl, rfl⟩
  | T c =>
    simp only [markedOf, mem_factsOf_T, enc_markT]
    constructor
    · rintro ⟨j, ⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨j, hj, rfl⟩ := exists_index (c := c) (hα (by simp [← h, Problem.Fact.consts]))
      exact ⟨j, ⟨hj, h⟩, rfl⟩

theorem enc_injOn (I : Problem.Instance) :
    Set.InjOn (constAt I) ↑(Problem.adom (dbOf (A := encoding.Univ I) Fin.val) ∪
      Problem.adom (markedOf (A := encoding.Univ I) Fin.val)) := by
  refine (constAt_injOn I).mono fun c hc => ?_
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨j, hj, rfl⟩ := mem_adom_factsOf (fun j : encoding.Univ I => j.val < (constList I).length)
      (fun j h => ((enc_r I j).mp h).1) (fun j k h => ⟨((enc_s I j k).mp h).1,
        ((enc_s I j k).mp h).2.1⟩) (fun j h => ((enc_t I j).mp h).1) hc
    exact hj
  · obtain ⟨j, hj, rfl⟩ := mem_adom_factsOf (fun j : encoding.Univ I => j.val < (constList I).length)
      (fun j h => ((enc_markR I j).mp h).1) (fun j k h => ⟨((enc_markS I j k).mp h).1,
        ((enc_markS I j k).mp h).2.1⟩) (fun j h => ((enc_markT I j).mp h).1) hc
    exact hj

/-- **Faithfulness**: on the encoding of every instance, the restricted problem returns
`Problem.count` of the instance. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := by
  intro I
  have hD : dbOf (A := encoding.Univ I) (constAt I ∘ Fin.val) =
      (dbOf (A := encoding.Univ I) Fin.val).image (mapFact (constAt I)) :=
    factsOf_comp _ _
  have hM : markedOf (A := encoding.Univ I) (constAt I ∘ Fin.val) =
      (markedOf (A := encoding.Univ I) Fin.val).image (mapFact (constAt I)) :=
    factsOf_comp _ _
  rw [enc_dbOf] at hD
  rw [enc_markedOf] at hM
  have hval : valueOf (dbOf (A := encoding.Univ I) Fin.val)
      (markedOf (A := encoding.Univ I) Fin.val) = Problem.count I := by
    rw [← valueOf_map _ _ _ (enc_injOn I), ← hD, ← hM, valueOf_singleton]
  have hcard : (markedOf (A := encoding.Univ I) Fin.val).card = 1 := by
    have hinj : Set.InjOn (mapFact (constAt I)) ↑(markedOf (A := encoding.Univ I) Fin.val) :=
      fun x hx y hy h => mapFact_injOn (enc_injOn I)
        ((consts_subset_adom hx).trans Finset.subset_union_right)
        ((consts_subset_adom hy).trans Finset.subset_union_right) h
    rw [← Finset.card_image_of_injOn hinj, ← hM, Finset.card_singleton]
  have hwf : encoding.Univ I ⊨ wfSentence := by
    rw [realize_wfSentence, ← factsOf_eq_singleton_iff (A := encoding.Univ I) (ι := Fin.val)
      Fin.val_injective]
    exact Finset.card_eq_one.mp hcard
  rw [CountingProblem.restrict_of_realize _ _ _ hwf]
  exact (hval.symm.trans (countOf_eq (A := encoding.Univ I) Fin.val Fin.val_injective).symm)

end Encoding

end Spec

namespace Spec

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The database of a presented structure, its element `j` being named by the
constant `j`. -/
def decDb : Finset Problem.Fact :=
  factsOf (fun a => S.relBool svR ![a]) (fun a b => S.relBool svS ![a, b])
    (fun a => S.relBool svT ![a]) Fin.val

/-- The marked facts of a presented structure, its element `j` being named by the
constant `j`. -/
def decMarked : Finset Problem.Fact :=
  factsOf (fun a => S.relBool svMarkR ![a]) (fun a b => S.relBool svMarkS ![a, b])
    (fun a => S.relBool svMarkT ![a]) Fin.val

/-- The marked fact of a presented structure in which exactly one fact is marked. -/
def pickMarked (h : (decMarked S).card = 1) : Problem.Fact :=
  (decMarked S).choose (fun _ => True) (by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    exact ⟨a, by simp [ha], fun y hy => by simpa [ha] using hy.1⟩)

theorem pickMarked_mem (h : (decMarked S).card = 1) : pickMarked S h ∈ decMarked S :=
  Finset.choose_mem _ _ _

/-- **The decoder**: when exactly one fact is marked, the instance made of the
database of the presented structure and of its marked fact; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if h : (decMarked S).card = 1 then some ⟨decDb S, pickMarked S h⟩ else none

theorem dec_table₁ (R : Spec.L.Relations 1) :
    table₁ (A := Fin S.card) R = fun a => S.relBool R ![a] := by
  funext a
  exact Bool.eq_iff_iff.mpr (table₁_eq_true R a)

theorem dec_table₂ (R : Spec.L.Relations 2) :
    table₂ (A := Fin S.card) R = fun a b => S.relBool R ![a, b] := by
  funext a b
  exact Bool.eq_iff_iff.mpr (table₂_eq_true R a b)

theorem dbOf_dec : dbOf (A := Fin S.card) Fin.val = decDb S := by
  rw [dbOf, decDb, dec_table₁, dec_table₂, dec_table₁]

theorem markedOf_dec : markedOf (A := Fin S.card) Fin.val = decMarked S := by
  rw [markedOf, decMarked, dec_table₁, dec_table₂, dec_table₁]

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.count i = problem (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with h
  swap
  · exact absurd hi (by simp)
  obtain rfl := Option.some.inj hi
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hmem := pickMarked_mem S h
  generalize pickMarked S h = p at hmem ⊢
  rw [ha, Finset.mem_singleton] at hmem
  change _ = countOf (Fin S.card)
  rw [countOf_eq Fin.val Fin.val_injective, dbOf_dec, markedOf_dec, ha, valueOf_singleton, hmem]

theorem decode_total (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hW' : Fin S.card ⊨ wfSentence := hW
  rw [realize_wfSentence, ← factsOf_eq_singleton_iff (ι := Fin.val) Fin.val_injective] at hW'
  obtain ⟨φ, hφ⟩ := hW'
  have hcard : (decMarked S).card = 1 := by
    rw [← markedOf_dec, markedOf, hφ, Finset.card_singleton]
  simp [decode, hcard]

/-- **The decoding** of well-formed structures into instances: every well-formed
presented structure decodes, and a decoded instance has the count of the structure it
comes from. -/
def decoding : CountDecoding Spec.L wellFormed Problem.count problem where
  dec := decode
  sound := decode_sound
  total := fun S _ hW => decode_total S hW

end Decoder

end Spec

/-- **Proposition 4.15**: `SVC^pdr_{q_{R¬ST}}` is `#P`-hard, under one-call
reductions, on the well-formed structures. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
