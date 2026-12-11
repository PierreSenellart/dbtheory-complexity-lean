import Proof.Reduction

/-! # Basic facts about the reduced instance -/

open Cslib.Complexity

namespace Proof.Red

theorem triple_iff (S : List ℕ) : triple S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [triple, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

variable (C : List (List ℕ))

/-- The element at an occurrence position. -/
def el (t : ℕ) : ℕ := C.flatten.getD t 0

theorem main_numPoints : (main C).numPoints = C.flatten.length + C.length := rfl

theorem δ_main {x y : ℕ} (hx : x < C.flatten.length + C.length)
    (hy : y < C.flatten.length + C.length) : Problem.δ (main C) x y = distQ C x y := by
  simp only [Problem.δ, main]
  generalize C.flatten.length + C.length = n at hx hy ⊢
  simp [List.getD_eq_getElem?_getD, hx, hy]

theorem distQ_self (x : ℕ) : distQ C x x = 0 := by simp [distQ]

theorem distQ_symm (x y : ℕ) : distQ C x y = distQ C y x := by
  unfold distQ
  by_cases h : x = y
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Bool.or_comm]

theorem distQ_of_ne {x y : ℕ} (h : x ≠ y) : distQ C x y = 1 ∨ distQ C x y = 2 := by
  unfold distQ; rw [ite_eq_right h]; split <;> simp

theorem isMetric_main : Problem.IsMetric (main C) := by
  intro x hx y hy
  simp only [main_numPoints] at hx hy
  rw [δ_main C hx hy, δ_main C hy hx]
  refine ⟨?_, ?_, distQ_symm C x y, fun z hz => ?_⟩
  · by_cases h : x = y
    · subst h; simp [distQ_self]
    · rcases distQ_of_ne C h with h' | h' <;> rw [h'] <;> norm_num
  · constructor
    · intro h0
      by_contra h
      rcases distQ_of_ne C h with h' | h' <;> rw [h'] at h0 <;> norm_num at h0
    · rintro rfl; exact distQ_self C x
  · simp only [main_numPoints] at hz
    rw [δ_main C hx hz, δ_main C hy hz]
    by_cases hxz : x = z
    · subst hxz
      rw [distQ_self]
      by_cases hxy : x = y
      · subst hxy; simp [distQ_self]
      · rw [distQ_symm C y x]
        rcases distQ_of_ne C hxy with h' | h' <;> rw [h'] <;> norm_num
    · have hxz' := distQ_of_ne C hxz
      by_cases hxy : x = y
      · subst hxy; rw [distQ_self]; simp
      · by_cases hyz : y = z
        · subst hyz; rw [distQ_self]; simp
        · rcases hxz' with h1 | h1 <;> rcases distQ_of_ne C hxy with h2 | h2 <;>
            rcases distQ_of_ne C hyz with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num

theorem mem_firsts {t : ℕ} :
    t ∈ firsts C ↔ t < C.flatten.length ∧ el C t ∉ C.flatten.take t := by
  simp [firsts, el]

theorem nodup_firsts : (firsts C).Nodup := List.nodup_range.filter _

theorem el_inj {t₁ t₂ : ℕ} (h₁ : t₁ ∈ firsts C) (h₂ : t₂ ∈ firsts C) (h : el C t₁ = el C t₂) :
    t₁ = t₂ := by
  rw [mem_firsts] at h₁ h₂
  unfold el at *
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply h₂.2
    rw [← h, List.getD_eq_getElem _ _ h₁.1]
    exact List.mem_iff_getElem.mpr ⟨t₁, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
  · apply h₁.2
    rw [h, List.getD_eq_getElem _ _ h₂.1]
    exact List.mem_iff_getElem.mpr ⟨t₂, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩

theorem exists_firsts {u : ℕ} (hu : u ∈ C.flatten) : ∃ t ∈ firsts C, el C t = u := by
  refine ⟨C.flatten.idxOf u, (mem_firsts C).mpr ⟨List.idxOf_lt_length_of_mem hu, ?_⟩, ?_⟩
  · unfold el
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hu), List.getElem_idxOf]
    rw [List.mem_take_iff_idxOf_lt hu]; omega
  · unfold el
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hu), List.getElem_idxOf]

theorem el_mem {t : ℕ} (ht : t < C.flatten.length) : el C t ∈ C.flatten := by
  unfold el; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht

theorem cells_main : (main C).cells = (firsts C).map fun t => (0, t) := by
  simp [main]

theorem wellFormed_main : Problem.WellFormed (main C) := by
  refine ⟨by simp [main], ?_, by simp [main], ?_, ?_⟩
  · intro row hrow
    simp only [main, List.mem_map] at hrow
    obtain ⟨x, -, rfl⟩ := hrow
    simp [main]
  · intro Γv hΓv p hp
    simp only [main, List.mem_replicate] at hΓv
    rw [hΓv.2] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro c hc
    rw [cells_main, List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    have := ((mem_firsts C).mp ht).1
    simp only [main]
    omega

theorem satisfies_main_iff (D : Problem.Database) :
    Problem.Satisfies (main C) D ↔
      ∀ v < C.flatten.length + C.length, D.count (0, v) = 0 ∨ D.count (0, v) = 3 := by
  simp only [Problem.Satisfies, main_numPoints]
  refine forall₂_congr fun v hv => ?_
  have hΓ : Problem.Γ (main C) v = [[0], [3]] := by
    simp only [Problem.Γ, main]
    rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp
  rw [hΓ]
  simp [Problem.profile, main]

theorem count_map_firsts (φ : ℕ → ℕ) (v : ℕ) :
    ((firsts C).map fun t => ((0 : ℕ), φ t)).count (0, v) =
      (firsts C).countP fun t => decide (φ t = v) := by
  rw [List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun t _ => ?_
  simp

theorem countP_firsts_el (P : ℕ → Prop) [DecidablePred P] :
    (firsts C).countP (fun t => decide (P (el C t))) = (C.flatten.toFinset.filter P).card := by
  classical
  have hM : ((firsts C).map (el C)).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => el_inj C ha hb h) (nodup_firsts C)
  have hMs : ((firsts C).map (el C)).toFinset = C.flatten.toFinset := by
    ext u
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact el_mem C ((mem_firsts C).mp ht).1
    · intro hu; exact exists_firsts C hu
  have h1 : (firsts C).countP (fun t => decide (P (el C t))) =
      (((firsts C).map (el C)).filter fun u => decide (P u)).length := by
    rw [← List.countP_eq_length_filter, List.countP_map]; rfl
  rw [h1, ← List.toFinset_card_of_nodup (hM.filter _), List.toFinset_filter, hMs]
  simp

end Proof.Red
