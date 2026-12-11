import Proof.Reduction

/-!
# The reduction from SAT, and Theorem 6.3

`sat_ordered_fo_reduction_diversity : SAT ≤ᶠᵒ[≤] Spec.wellFormed theParam ⊓ Spec.problem theParam`,
whence the NP-hardness of `DiversityImplicit[δ_sum-min]` for the fixed part `theParam`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity SatOcc

/-- A yes-instance asks for `2 ^ N + 1` elements of `⟦φ⟧`, which exist iff `φ` has a model. -/
theorem isYes_iff {N : ℕ} {cls : List Clause} (hv : Valid N cls) :
    Problem.IsYes theParam ⟨encode N cls, 2 ^ N + 1, 0, 1⟩ ↔
      ∃ α, α.length = N ∧ modelB cls α = true := by
  rw [← card_semOf_gt_iff]
  unfold Problem.IsYes
  simp only
  have hsem : theParam.sem (encode N cls) = semOf N cls := sem_encode hv
  rw [hsem]
  constructor
  · rintro ⟨_, _, _, S', hS', hcard, _⟩
    rw [← hcard]
    exact Finset.card_le_card hS'
  · intro h
    obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq h
    refine ⟨⟨N, cls, hv, rfl⟩, by have := Nat.one_le_two_pow (n := N); omega, one_ne_zero,
      S', hS', hcard, ?_⟩
    simp

section Sat

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem clauseSat_map (f g ν : A → Bool) :
    clauseSat ((es A).map f, (es A).map g) ((es A).map ν) =
      ((es A).any (fun x => f x && ν x) || (es A).any (fun x => g x && !ν x)) := by
  simp only [clauseSat, List.zipWith_map, List.zipWith_self, List.any_map]
  rfl

theorem eq_map_of_length {α : List Bool} (h : α.length = (es A).length) :
    α = (es A).map (fun x => α.getD ((es A).idxOf x) false) := by
  have hnd : (es A).Nodup := (es_sorted (A := A)).imp ne_of_lt
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp only [List.getElem_map]
  rw [List.Nodup.idxOf_getElem hnd i (by simpa using h2), List.getD_eq_getElem _ _ h1]

open Classical in
theorem sat_iff : Satisfiable A ↔
    ∃ α, α.length = Fintype.card A ∧ modelB (clsOf A) α = true := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨(es A).map (fun x => decide (ν x)), by simp [es_length], ?_⟩
    simp only [modelB, clsOf, List.all_map, List.all_eq_true, Function.comp]
    intro c _
    rw [clauseSat_map]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hc : IsCl c
    · obtain ⟨x, hx⟩ := hν c hc
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · exact Or.inl ⟨x, mem_es x, Or.inl hp, hx⟩
      · exact Or.inr ⟨x, mem_es x, Or.inl hn, hx⟩
    · by_cases hm : ν (m0 A)
      · exact Or.inl ⟨m0 A, mem_es _, Or.inr hc, hm⟩
      · exact Or.inr ⟨m0 A, mem_es _, Or.inr hc, hm⟩
  · rintro ⟨α, hα, hm⟩
    set ν : A → Bool := fun x => α.getD ((es A).idxOf x) false
    have hαe : α = (es A).map ν := eq_map_of_length (by rw [hα, es_length])
    refine ⟨fun x => ν x = true, fun c hc => ?_⟩
    rw [hαe] at hm
    simp only [modelB, clsOf, List.all_map, List.all_eq_true, Function.comp] at hm
    have h := hm c (mem_es c)
    rw [clauseSat_map, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
    have hc' : IsCl c := hc
    rcases h with ⟨x, _, hx⟩ | ⟨x, _, hx⟩
    · simp only [hc', not_true_eq_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨x, Or.inl ⟨hx.1, hx.2⟩⟩
    · simp only [hc', not_true_eq_false, or_false, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hx
      exact ⟨x, Or.inr ⟨hx.1, by simp [hx.2]⟩⟩

end Sat

/-- **SAT reduces to `DiversityImplicit[δ_sum-min]`** for the fixed part `theParam`, by an
ordered first-order reduction. -/
noncomputable def sat_ordered_fo_reduction_diversity :
    SAT ≤ᶠᵒ[≤] (Spec.wellFormed theParam ⊓ Spec.problem theParam) where
  Tag := RT
  dim := 2
  toInterpretation := redInterp
  correct A _ _ _ _ := by
    haveI := Fintype.ofFinite A
    rw [DecisionProblem.min_holds]
    change Satisfiable A ↔ (redInterp.Map A ⊨ Spec.wfSentence theParam) ∧
      (IsLinOrd (Spec.Le (A := redInterp.Map A)) ∧
        Problem.IsYes theParam (Spec.inst (redInterp.Map A)))
    rw [Spec.realize_wfSentence, inst_eq, isYes_iff clsOf_valid, sat_iff]
    have := isLinOrd_map (A := A)
    exact ⟨fun h => ⟨this, this, h⟩, fun h => h.2.2⟩

end Proof
