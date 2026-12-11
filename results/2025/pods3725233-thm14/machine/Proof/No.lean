import Proof.Yes

namespace NormalBoundHardness

open Problem Cslib.Logic.PL

section no

open Classical

variable (φ : CNF ℕ)

/-- The capacity constraint of a single position is a singleton constraint. -/
theorem setOf_unitVec_eq (i : Fin (slots φ + slots φ)) :
    setOf (slots φ + slots φ) (unitVec (slots φ) (i.val / 2) (decide (i.val % 2 = 0))) = {i} := by
  ext k
  rw [mem_setOf_unitVec, Finset.mem_singleton, Fin.ext_iff]
  simp only [decide_eq_true_eq]
  omega

/-- Reading an assignment off a support set `W` whose complement is a transversal. -/
noncomputable def sigmaOf (W : Finset (Fin (slots φ + slots φ))) (v : ℕ) : Bool :=
  decide (∃ x : Fin (slots φ + slots φ), x ∉ W ∧ x.val = 2 * (vlist φ).idxOf v)

theorem sigmaOf_spec {W : Finset (Fin (slots φ + slots φ))}
    (hinj : ∀ x y : Fin (slots φ + slots φ), x ∉ W → y ∉ W → x.val / 2 = y.val / 2 → x = y)
    {x : Fin (slots φ + slots φ)} (hx : x ∉ W) (hk : x.val / 2 < (vlist φ).length) :
    sigmaOf φ W (vlist φ)[x.val / 2] = decide (x.val % 2 = 0) := by
  have hidx : (vlist φ).idxOf (vlist φ)[x.val / 2] = x.val / 2 :=
    (nodup_vlist φ).idxOf_getElem _ _
  unfold sigmaOf
  rw [hidx]
  by_cases hpar : x.val % 2 = 0
  · simp only [hpar, decide_true, decide_eq_true_eq]
    exact ⟨x, hx, by omega⟩
  · simp only [hpar, decide_false, decide_eq_false_iff_not, not_exists, not_and]
    intro y hy hyv
    have := hinj x y hx hy (by omega)
    subst this
    omega

theorem naeSatisfiable_of_isYes (hY : IsYes (red φ)) : φ.NAESatisfiable := by
  set m := slots φ with hm
  have hm1 : 1 ≤ m := by rw [hm]; unfold slots; omega
  have hle : (2 : EReal) ≤ normalBound (slots φ + slots φ)
      ((rawConstraints φ).map (ofRawDC (slots φ + slots φ))) := by
    have := hY.2.2
    simp only [red] at this
    norm_num at this
    exact this
  -- a feasible function with value above `2m / (m + 1)`
  have hB : (((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : EReal) < normalBound (slots φ + slots φ)
      ((rawConstraints φ).map (ofRawDC (slots φ + slots φ))) := by
    refine lt_of_lt_of_le ?_ hle
    have : (2 * (m : ℝ)) / ((m : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    show _ < ((2 : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr this
  obtain ⟨x, ⟨h, hnorm, hsat, rfl⟩, hx⟩ := lt_sSup_iff.mp hB
  have hx' : (2 * (m : ℝ)) / ((m : ℝ) + 1) < h Finset.univ := EReal.coe_lt_coe_iff.mp hx
  have hx'' : 2 * (m : ℝ) < ((m : ℝ) + 1) * h Finset.univ := by
    rw [div_lt_iff₀ (by positivity)] at hx'; linarith
  obtain ⟨coef, hcoef, hh⟩ := hnorm
  have hDC : ∀ d ∈ (rawConstraints φ).map (ofRawDC (slots φ + slots φ)), SatisfiesDC h d := hsat
  -- capacity constraints: `h {i} ≤ 1`
  have hcap : ∀ i, h {i} ≤ 1 := by
    intro i
    have hd := hDC _ ((mem_red_DC φ).mpr (Or.inl ⟨i.val / 2, by omega, decide (i.val % 2 = 0), rfl⟩))
    simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_false,
      setOf_unitVec_eq, h_empty hcoef hh] at hd
    norm_num at hd
    exact hd
  -- zero constraints
  have hzero : ∀ X : Finset (Fin (slots φ + slots φ)), h Finset.univ - h X ≤ 0 →
      ∀ W ∈ S (slots φ + slots φ), 0 < coef W → ∃ x ∈ X, x ∉ W := by
    intro X hX W hW hpos
    have := not_subset_of_zero hcoef hh hX hW hpos
    rw [Finset.not_subset] at this
    exact this
  have hpair : ∀ j < m, h Finset.univ - h (setOf (slots φ + slots φ) (pairVec m j)) ≤ 0 := by
    intro j hj
    have hd := hDC _ ((mem_red_DC φ).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_true] at hd
    norm_num at hd ⊢
    exact hd
  have hclause : ∀ C ∈ φ, ∀ p : Bool,
      h Finset.univ - h (setOf (slots φ + slots φ) (clauseVec φ C p)) ≤ 0 := by
    intro C hC p
    have hd := hDC _ ((mem_red_DC φ).mpr (Or.inr (Or.inr ⟨C, hC, p, rfl⟩)))
    simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_true] at hd
    norm_num at hd ⊢
    exact hd
  -- some support set has a complement with at most `m` elements
  obtain ⟨W, hW, hpos, hcard⟩ : ∃ W ∈ S (slots φ + slots φ), 0 < coef W ∧ Wᶜ.card ≤ m := by
    by_contra hne
    push Not at hne
    have h1 : ∑ W ∈ S (slots φ + slots φ), coef W * ((m : ℝ) + 1) ≤
        ∑ W ∈ S (slots φ + slots φ), coef W * (Wᶜ.card : ℝ) := by
      apply Finset.sum_le_sum
      intro W hW
      rcases (hcoef W).lt_or_eq with hp | hp
      · have := hne W hW hp
        have : (m : ℝ) + 1 ≤ Wᶜ.card := by exact_mod_cast this
        exact mul_le_mul_of_nonneg_left this (hcoef W)
      · rw [← hp]; simp
    rw [← Finset.sum_mul, ← h_univ hcoef hh, ← sum_h_singleton hcoef hh] at h1
    have h2 : ∑ i, h {i} ≤ ∑ _i : Fin (slots φ + slots φ), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => hcap i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    push_cast at h2
    have hms : (slots φ : ℝ) = m := by rw [hm]
    rw [hms] at h2
    nlinarith [mul_comm (h Finset.univ) ((m : ℝ) + 1)]
  -- the complement of `W` is a transversal of the pairs
  have hhit : ∀ j < m, ∃ x : Fin (slots φ + slots φ), x ∉ W ∧ x.val / 2 = j := by
    intro j hj
    obtain ⟨x, hx, hxW⟩ := hzero _ (hpair j hj) W hW hpos
    rw [mem_setOf_pairVec] at hx
    exact ⟨x, hxW, hx⟩
  have hinj : ∀ x y : Fin (slots φ + slots φ), x ∉ W → y ∉ W → x.val / 2 = y.val / 2 → x = y := by
    have himg : Finset.range m ⊆ Wᶜ.image (fun x : Fin (slots φ + slots φ) => x.val / 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨x, hx, hxj⟩ := hhit j hj
      exact Finset.mem_image.mpr ⟨x, Finset.mem_compl.mpr hx, hxj⟩
    have hc1 := Finset.card_le_card himg
    rw [Finset.card_range] at hc1
    have hc2 := Finset.card_image_le (s := Wᶜ) (f := fun x : Fin (slots φ + slots φ) => x.val / 2)
    have heq : (Wᶜ.image (fun x : Fin (slots φ + slots φ) => x.val / 2)).card = Wᶜ.card := by
      omega
    have := Finset.card_image_iff.mp heq
    intro x y hx hy hxy
    exact this (Finset.mem_coe.mpr (Finset.mem_compl.mpr hx))
      (Finset.mem_coe.mpr (Finset.mem_compl.mpr hy)) hxy
  -- the assignment
  refine ⟨sigmaOf φ W, (nae_iff φ (sigmaOf φ W)).mpr fun C hC => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hxW⟩ := hzero _ (hclause C hC true) W hW hpos
    rw [mem_setOf_clauseVec] at hx
    obtain ⟨hk, hmem⟩ := hx
    refine ⟨_, hmem, ?_⟩
    rw [sigmaOf_spec φ hinj hxW hk]
    by_cases hp : x.val % 2 = 0 <;> simp [hp]
  · obtain ⟨x, hx, hxW⟩ := hzero _ (hclause C hC false) W hW hpos
    rw [mem_setOf_clauseVec] at hx
    obtain ⟨hk, hmem⟩ := hx
    refine ⟨_, hmem, ?_⟩
    rw [sigmaOf_spec φ hinj hxW hk]
    by_cases hp : x.val % 2 = 0 <;> simp [hp]

end no

end NormalBoundHardness
