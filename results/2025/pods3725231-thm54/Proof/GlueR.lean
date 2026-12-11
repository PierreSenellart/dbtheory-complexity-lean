import Proof.GlueP

/-!
# From the walk to the timed CEA: regions
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

section Region

variable (ρ : wB.Assignment A)

/-- The largest clock constant, in units of `1 / Q`. -/
noncomputable def cMG : ℕ := (Finset.univ.filter fun a : A => Kd .cAtom a).sup (cC ρ)

/-- The cap, in units of `1 / D = G / Q`. -/
noncomputable def cM : ℕ := cMG ρ / 2 ^ nA A

/-- The scale. -/
noncomputable def cD : ℚ := (cQ ρ : ℚ) / 2 ^ nA A

include h in
theorem cMG_dvd (hc : ConstOK h ρ) : cMG ρ % 2 ^ nA A = 0 := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun a : A => Kd .cAtom a) with he | hne
  · simp [cMG, he]
  · obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup _ hne (cC ρ)
    rw [cMG, e]
    exact hc.mod a (Finset.mem_filter.mp ha).2

include h in
theorem cM_mul (hc : ConstOK h ρ) : cM ρ * 2 ^ nA A = cMG ρ := by
  have := cMG_dvd h ρ hc
  simp only [cM]
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero this)

include h in
theorem big_iff (hc : ConstOK h ρ) (X : (Fin 3 → A) → Prop) :
    Big ρ X ↔ (cM ρ : ℚ) < (num3 X : ℚ) / ((2 ^ nA A : ℕ) : ℚ) := by
  have hG : (0 : ℚ) < ((2 ^ nA A : ℕ) : ℚ) := by positivity
  rw [lt_div_iff₀ hG]
  have e : (cM ρ : ℚ) * ((2 ^ nA A : ℕ) : ℚ) = cMG ρ := by exact_mod_cast cM_mul h ρ hc
  rw [e, Nat.cast_lt]
  simp only [Big, nlt_iff h]
  constructor
  · rintro ⟨⟨p, hp⟩, hall⟩
    have hpos : 0 < num3 X := by
      rcases Nat.eq_zero_or_pos (num3 X) with h0 | h0
      · exact absurd hp (by have := (nz_iff h X).mpr h0; exact this p)
      · exact h0
    exact (Finset.sup_lt_iff hpos).mpr fun a ha => hall a (Finset.mem_filter.mp ha).2
  · intro hlt
    have hpos : 0 < num3 X := lt_of_le_of_lt (Nat.zero_le _) hlt
    refine ⟨?_, fun a ha => ?_⟩
    · by_contra hn
      push_neg at hn
      have := (nz_iff h X).mp hn
      omega
    · exact (Finset.sup_lt_iff hpos).mp hlt a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

theorem floor_nat_div (n G : ℕ) : ⌊(n : ℚ) / G⌋ = ((n / G : ℕ) : ℤ) := by
  rw [Rat.floor_natCast_div_natCast]; push_cast; rfl

include h in
theorem mem_resets (t : A) (w : A) : (pos h w).val ∈ (trE h t).resets ↔ R2 sReset t w := by
  simp only [trE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [pos_injective h (Fin.ext e)] at hy
  · intro hw; exact ⟨w, hw, rfl⟩

include h in
theorem resets_lt (t : A) {z : ℕ} (hz : z ∈ (trE h t).resets) : z < nA A := by
  simp only [trE, Finset.mem_image] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact pos_lt h y

variable (σ : wB.Assignment A)

include h in
theorem num3_RV (t w : A) (hsum : V1 ρ .DF w → num3 (N1 σ .SM w) =
      num3 (N1 ρ .VL w) + num3 (N0 σ .DL)) :
    (R2 sReset t w → num3 (RV σ t w) = 0) ∧
    (¬ R2 sReset t w → num3 (RV σ t w) = num3 (N1 σ .SM w)) := by
  constructor
  · intro hr
    rw [← nz_iff h]
    intro p hp; exact hp.1 hr
  · intro hr
    rw [← neq_iff h]
    intro p; simp only [RV, hr, not_false_eq_true, true_and]

include h in
theorem mu1_pos (t : A) (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) =
      num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (hdf : ∀ z, V1 σ .DF z ↔ V1 ρ .DF z ∨ R2 sReset t z) (w : A) :
    Valuation.reset (trE h t).resets (delV ρ σ) (pos h w).val =
      if V1 σ .DF w then some ((num3 (RV σ t w) : ℚ) / cQ ρ) else none := by
  simp only [Valuation.reset, mem_resets h]
  by_cases hr : R2 sReset t w
  · simp only [hr, if_true, (hdf w).mpr (Or.inr hr), (num3_RV h ρ σ t w (hsum w)).1 hr]
    simp
  · simp only [hr, if_false, delV_pos h, (num3_RV h ρ σ t w (hsum w)).2 hr]
    by_cases hd : V1 ρ .DF w
    · rw [if_pos hd, if_pos ((hdf w).mpr (Or.inl hd)), hsum w hd]; push_cast; rfl
    · rw [if_neg hd, if_neg (fun hh => ((hdf w).mp hh).elim hd hr)]

theorem cD_mul (x : ℕ) (hQ : 0 < cQ ρ) :
    cD ρ * ((x : ℚ) / cQ ρ) = (x : ℚ) / ((2 ^ nA A : ℕ) : ℚ) := by
  simp only [cD]
  have : (cQ ρ : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  push_cast
  field_simp

include h in
theorem region_sound (hc : ConstOK h ρ) (t : A)
    (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (hdf : ∀ z, V1 σ .DF z ↔ V1 ρ .DF z ∨ R2 sReset t z) (hR : RegionSem ρ σ t) :
    RegEq (cD ρ) (cM ρ) (Valuation.reset (trE h t).resets (delV ρ σ)) (encV σ (cQ ρ)) := by
  have hQ := hc.Qpos
  have hG : (0 : ℚ) < ((2 ^ nA A : ℕ) : ℚ) := by positivity
  -- values at a position
  have v1 : ∀ w, Valuation.reset (trE h t).resets (delV ρ σ) (pos h w).val =
      if V1 σ .DF w then some ((num3 (RV σ t w) : ℚ) / cQ ρ) else none := mu1_pos h ρ σ t hsum hdf
  have v2 : ∀ w, encV σ (cQ ρ) (pos h w).val =
      if V1 σ .DF w then some ((num3 (N1 σ .VL w) : ℚ) / cQ ρ) else none := encV_pos h σ _
  have ge1 : ∀ z, ¬ z < nA A → Valuation.reset (trE h t).resets (delV ρ σ) z = none := by
    intro z hz
    simp only [Valuation.reset, delV, Valuation.add, encV_ge ρ _ hz]
    rw [if_neg (fun hh => hz (resets_lt h t hh))]; rfl
  have ge2 : ∀ z, ¬ z < nA A → encV σ (cQ ρ) z = none := fun z hz => encV_ge σ _ hz
  -- every position is a position of an element
  have hpos : ∀ z, z < nA A → ∃ w, (pos h w).val = z := fun z hz => ⟨elN z hz, pos_elN h hz⟩
  refine ⟨fun z => ?_, fun z x y hx hy => ?_, fun z z' x x' y y' hx hx' hy hy' hs hs' => ?_⟩
  · by_cases hz : z < nA A
    · obtain ⟨w, rfl⟩ := hpos z hz
      rw [v1, v2]; split_ifs <;> rfl
    · rw [ge1 z hz, ge2 z hz]
  · by_cases hz : z < nA A
    · obtain ⟨w, rfl⟩ := hpos z hz
      rw [v1] at hx; rw [v2] at hy
      split_ifs at hx hy with hd
      · cases hx; cases hy
        rw [cD_mul ρ _ hQ, cD_mul ρ _ hQ, ← big_iff h ρ hc, ← big_iff h ρ hc]
        obtain ⟨b1, b2⟩ := hR.1 w hd
        refine ⟨b1.symm, fun hs => ?_⟩
        have hnb : ¬ Big ρ (RV σ t w) := by
          rw [big_iff h ρ hc]; exact not_lt.mpr hs
        obtain ⟨hi, hlo⟩ := b2 hnb
        rw [hi_iff h] at hi
        rw [lozero_iff h, lozero_iff h] at hlo
        refine ⟨by rw [floor_nat_div, floor_nat_div, hi], ?_⟩
        rw [fract_nat_div, fract_nat_div, div_eq_zero_iff, div_eq_zero_iff]
        simp only [hG.ne', or_false, Nat.cast_eq_zero]
        exact hlo.symm
    · rw [ge1 z hz] at hx; cases hx
  · by_cases hz : z < nA A
    · by_cases hz' : z' < nA A
      · obtain ⟨w, rfl⟩ := hpos z hz
        obtain ⟨w', rfl⟩ := hpos z' hz'
        rw [v1] at hx; rw [v2] at hy; rw [v1] at hx'; rw [v2] at hy'
        split_ifs at hx hy hx' hy' with hd hd'
        cases hx; cases hy; cases hx'; cases hy'
        rw [cD_mul ρ _ hQ, cD_mul ρ _ hQ, cD_mul ρ _ hQ, cD_mul ρ _ hQ] at *
        have hnb : ¬ Big ρ (RV σ t w) := by rw [big_iff h ρ hc]; exact not_lt.mpr hs
        have hnb' : ¬ Big ρ (RV σ t w') := by rw [big_iff h ρ hc]; exact not_lt.mpr hs'
        have key := hR.2 w w' hd hd' hnb hnb'
        rw [nlt_iff h, neq_iff h, nlt_iff h, neq_iff h, num3_lo h, num3_lo h, num3_lo h,
          num3_lo h, ← le_iff_lt_or_eq, ← le_iff_lt_or_eq] at key
        rw [fract_nat_div, fract_nat_div, fract_nat_div, fract_nat_div,
          div_le_div_iff_of_pos_right hG, div_le_div_iff_of_pos_right hG,
          Nat.cast_le, Nat.cast_le]
        exact key
      · rw [ge1 z' hz'] at hx'; cases hx'
    · rw [ge1 z hz] at hx; cases hx

include h in
theorem region_complete (hc : ConstOK h ρ) (t : A)
    (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (hdf : ∀ z, V1 σ .DF z ↔ V1 ρ .DF z ∨ R2 sReset t z)
    (hreg : RegEq (cD ρ) (cM ρ) (Valuation.reset (trE h t).resets (delV ρ σ)) (encV σ (cQ ρ))) :
    RegionSem ρ σ t := by
  have hQ := hc.Qpos
  have hG : (0 : ℚ) < ((2 ^ nA A : ℕ) : ℚ) := by positivity
  have v1 := mu1_pos h ρ σ t hsum hdf
  have v2 : ∀ w, encV σ (cQ ρ) (pos h w).val =
      if V1 σ .DF w then some ((num3 (N1 σ .VL w) : ℚ) / cQ ρ) else none := encV_pos h σ _
  obtain ⟨-, r2, r3⟩ := hreg
  refine ⟨fun w hd => ?_, fun w w' hd hd' hnb hnb' => ?_⟩
  · have := r2 (pos h w).val _ _ (by rw [v1, if_pos hd]) (by rw [v2, if_pos hd])
    rw [cD_mul ρ _ hQ, cD_mul ρ _ hQ, ← big_iff h ρ hc, ← big_iff h ρ hc] at this
    obtain ⟨b1, b2⟩ := this
    refine ⟨b1.symm, fun hnb => ?_⟩
    have hs : (cD ρ) * ((num3 (RV σ t w) : ℚ) / cQ ρ) ≤ cM ρ := by
      rw [cD_mul ρ _ hQ]; rw [big_iff h ρ hc] at hnb; exact not_lt.mp hnb
    rw [cD_mul ρ _ hQ] at hs
    obtain ⟨hfl, hz⟩ := b2 hs
    rw [floor_nat_div, floor_nat_div] at hfl
    have hdiv : num3 (RV σ t w) / 2 ^ nA A = num3 (N1 σ .VL w) / 2 ^ nA A := by exact_mod_cast hfl
    rw [fract_nat_div, fract_nat_div, div_eq_zero_iff, div_eq_zero_iff] at hz
    simp only [hG.ne', or_false, Nat.cast_eq_zero] at hz
    refine ⟨(hi_iff h _ _).mpr hdiv.symm, ?_⟩
    rw [lozero_iff h, lozero_iff h]
    exact hz.symm
  · have hs : (cD ρ) * ((num3 (RV σ t w) : ℚ) / cQ ρ) ≤ cM ρ := by
      rw [cD_mul ρ _ hQ]; rw [big_iff h ρ hc] at hnb; exact not_lt.mp hnb
    have hs' : (cD ρ) * ((num3 (RV σ t w') : ℚ) / cQ ρ) ≤ cM ρ := by
      rw [cD_mul ρ _ hQ]; rw [big_iff h ρ hc] at hnb'; exact not_lt.mp hnb'
    have key := r3 (pos h w).val (pos h w').val _ _ _ _ (by rw [v1, if_pos hd])
      (by rw [v1, if_pos hd']) (by rw [v2, if_pos hd]) (by rw [v2, if_pos hd']) hs hs'
    rw [cD_mul ρ _ hQ, cD_mul ρ _ hQ, cD_mul ρ _ hQ, cD_mul ρ _ hQ, fract_nat_div, fract_nat_div,
      fract_nat_div, fract_nat_div, div_le_div_iff_of_pos_right hG,
      div_le_div_iff_of_pos_right hG, Nat.cast_le, Nat.cast_le] at key
    rw [nlt_iff h, neq_iff h, nlt_iff h, neq_iff h, num3_lo h, num3_lo h, num3_lo h, num3_lo h,
      ← le_iff_lt_or_eq, ← le_iff_lt_or_eq]
    exact key

end Region

end Proof
