import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Extreme points of polytopes lie on a grid

A bounded nonempty polytope `{v | ∀ r, β r ≤ ∑ c, α r c * v c}` whose rows are either *unit*
rows (`± e_c`) or one of at most `m` *general* rows with integer entries of absolute value at
most `2`, and whose right-hand sides lie in `(1/Δ) ℤ`, has a maximizer of any linear
objective all of whose coordinates lie in `(1/(Δ · Kc m)) ℤ`, where `Kc m` depends only on
`m` (`grid_extreme`).

The maximizer is an extreme point of the face of maximizers (Krein–Milman); its tight rows
determine it; the unit ones fix some coordinates to values in `(1/Δ) ℤ`, and the general ones
determine the others through the normal equations `MᵀM z = Mᵀ b`, whose matrix is an
invertible integer matrix of size at most `m` with entries at most `4m`.
-/

namespace CF.Grid

open Matrix Finset Filter Topology

/-- The integrality constant. -/
def Kc (m : ℕ) : ℕ := (m.factorial * (4 * m) ^ m).factorial

theorem Kc_pos (m : ℕ) : 0 < Kc m := Nat.factorial_pos _

variable {κ R : Type} [Fintype κ] [Fintype R]

/-- The value of a row at a point. -/
def rowv (α : R → κ → ℤ) (r : R) (v : κ → ℝ) : ℝ := ∑ c, (α r c : ℝ) * v c

/-- The polytope. -/
def Poly (α : R → κ → ℤ) (β : R → ℝ) : Set (κ → ℝ) := {v | ∀ r, β r ≤ rowv α r v}

theorem rowv_add_smul (α : R → κ → ℤ) (r : R) (v u : κ → ℝ) (t : ℝ) :
    rowv α r (v + t • u) = rowv α r v + t * rowv α r u := by
  simp only [rowv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem rowv_sub_smul (α : R → κ → ℤ) (r : R) (v u : κ → ℝ) (t : ℝ) :
    rowv α r (v - t • u) = rowv α r v - t * rowv α r u := by
  have := rowv_add_smul α r v u (-t)
  rw [show v + (-t) • u = v - t • u by rw [neg_smul, ← sub_eq_add_neg]] at this
  rw [this]
  ring

theorem continuous_rowv (α : R → κ → ℤ) (r : R) : Continuous (rowv α r) :=
  continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)

theorem isClosed_poly (α : R → κ → ℤ) (β : R → ℝ) : IsClosed (Poly α β) := by
  have : Poly α β = ⋂ r, {v | β r ≤ rowv α r v} := by
    ext v
    simp [Poly]
  rw [this]
  exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_rowv α r)

theorem dvd_Kc {d : ℤ} (hd : d ≠ 0) {m : ℕ} (hle : d.natAbs ≤ m.factorial * (4 * m) ^ m) :
    (d.natAbs : ℤ) ∣ (Kc m : ℤ) := by
  have := Nat.dvd_factorial (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd)) hle
  exact_mod_cast this

/-- **Extreme points of the polytope lie on the grid.** -/
theorem grid_extreme [DecidableEq κ] (α : R → κ → ℤ) (β : R → ℝ) (Δ : ℕ)
    (hβ : ∀ r, ∃ n : ℤ, β r * Δ = n)
    (unit : R → Prop) [DecidablePred unit]
    (hunit : ∀ r, unit r → ∃ c, (α r c = 1 ∨ α r c = -1) ∧ ∀ c', c' ≠ c → α r c' = 0)
    (hgen : ∀ r, ¬ unit r → ∀ c, |α r c| ≤ 2)
    (m : ℕ) (hm : Fintype.card {r // ¬ unit r} ≤ m)
    (f : κ → ℝ)
    (hne : (Poly α β).Nonempty) (hbdd : Bornology.IsBounded (Poly α β)) :
    ∃ v ∈ Poly α β, (∀ w ∈ Poly α β, ∑ c, f c * w c ≤ ∑ c, f c * v c) ∧
      ∀ c, ∃ n : ℤ, v c * (Δ * Kc m) = n := by
  classical
  set P := Poly α β with hPdef
  have hcpt : IsCompact P := Metric.isCompact_of_isClosed_isBounded (isClosed_poly α β) hbdd
  set F : (κ → ℝ) → ℝ := fun v => ∑ c, f c * v c with hFdef
  have hF : Continuous F := continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  obtain ⟨v0, hv0P, hv0max⟩ := hcpt.exists_isMaxOn hne hF.continuousOn
  set M := P ∩ {v | F v = F v0} with hMdef
  have hMcpt : IsCompact M := hcpt.inter_right (isClosed_eq hF continuous_const)
  have hMne : M.Nonempty := ⟨v0, hv0P, rfl⟩
  obtain ⟨v, hvext⟩ := hMcpt.extremePoints_nonempty hMne
  have hvM : v ∈ M := hvext.1
  have hvP : v ∈ P := hvM.1
  have hvF : F v = F v0 := hvM.2
  have hmax : ∀ w ∈ P, F w ≤ F v := fun w hw => (hv0max hw).trans_eq hvF.symm
  refine ⟨v, hvP, hmax, ?_⟩
  -- the tight rows
  have hFlin : ∀ (u : κ → ℝ) (t : ℝ), F (v + t • u) = F v + t * F u := by
    intro u t
    simp only [hFdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hspan : ∀ u : κ → ℝ, (∀ r, rowv α r v = β r → rowv α r u = 0) → u = 0 := by
    intro u hu
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • u ∈ P ∧ v + (-t) • u ∈ P := by
      have h1 : ∀ r, ∀ᶠ t in 𝓝 (0 : ℝ),
          β r ≤ rowv α r (v + t • u) ∧ β r ≤ rowv α r (v + (-t) • u) := by
        intro r
        by_cases ht : rowv α r v = β r
        · refine Filter.Eventually.of_forall fun t => ?_
          rw [rowv_add_smul, rowv_add_smul, hu r ht, ht]
          simp
        · have hlt : β r < rowv α r v := lt_of_le_of_ne (hvP r) (Ne.symm ht)
          have hc1 : Continuous fun t : ℝ => rowv α r (v + t • u) := by
            simp only [rowv_add_smul]; fun_prop
          have hc2 : Continuous fun t : ℝ => rowv α r (v + (-t) • u) := by
            simp only [rowv_add_smul]; fun_prop
          have e1 := (hc1.continuousAt (x := 0)).eventually (lt_mem_nhds (a := β r) (by simpa using hlt))
          have e2 := (hc2.continuousAt (x := 0)).eventually (lt_mem_nhds (a := β r) (by simpa using hlt))
          filter_upwards [e1, e2] with t h1 h2
          exact ⟨h1.le, h2.le⟩
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r,
          β r ≤ rowv α r (v + t • u) ∧ β r ≤ rowv α r (v + (-t) • u) :=
        Filter.eventually_all.mpr h1
      filter_upwards [nhdsWithin_le_nhds h2] with t ht
      exact ⟨fun r => (ht r).1, fun r => (ht r).2⟩
    obtain ⟨t, ⟨ht1, ht2⟩, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have htpos' : 0 < t := htpos
    have hF1 := hmax _ ht1
    have hF2 := hmax _ ht2
    rw [hFlin] at hF1 hF2
    have hFu : F u = 0 := by nlinarith
    have hM1 : v + t • u ∈ M := ⟨ht1, show F _ = F v0 by rw [hFlin, hFu, mul_zero, add_zero, hvF]⟩
    have hM2 : v + (-t) • u ∈ M :=
      ⟨ht2, show F _ = F v0 by rw [hFlin, hFu, mul_zero, add_zero, hvF]⟩
    have hseg : v ∈ openSegment ℝ (v + t • u) (v + (-t) • u) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have := ((mem_extremePoints.mp hvext).2 _ hM1 _ hM2 hseg).1
    have htu : t • u = 0 := by
      have := congrArg (fun w => w - v) this
      simpa using this
    exact (smul_eq_zero.mp htu).resolve_left htpos'.ne'
  -- the coordinates fixed by tight unit rows
  set Fx : κ → Prop := fun c => ∃ r, unit r ∧ rowv α r v = β r ∧ α r c ≠ 0 with hFxdef
  have hfix : ∀ c, Fx c → ∃ n : ℤ, v c * Δ = n := by
    rintro c ⟨r, hr, ht, hrc⟩
    obtain ⟨c', hc', hz⟩ := hunit r hr
    have hcc : c = c' := by
      by_contra hne
      exact hrc (hz c hne)
    subst hcc
    have hrow : rowv α r v = (α r c : ℝ) * v c := by
      rw [rowv, Finset.sum_eq_single c]
      · intro c'' _ hne
        rw [hz c'' hne]
        simp
      · simp
    obtain ⟨n, hn⟩ := hβ r
    rw [ht] at hrow
    rcases hc' with h1 | h1
    · refine ⟨n, ?_⟩
      rw [h1] at hrow
      simp only [Int.cast_one, one_mul] at hrow
      rw [← hrow, hn]
    · refine ⟨-n, ?_⟩
      rw [h1] at hrow
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hrow
      rw [show v c = -β r by linarith]
      push_cast
      rw [neg_mul, hn]
  -- the free coordinates and the tight general rows
  let FF := {c // ¬ Fx c}
  let G := {r // rowv α r v = β r ∧ ¬ unit r}
  let Mz : Matrix G FF ℤ := fun r c => α r.1 c.1
  let Mr : Matrix G FF ℝ := Mz.map (Int.castRingHom ℝ)
  -- extension by zero
  let ext : (FF → ℝ) → κ → ℝ := fun u c => if h : Fx c then 0 else u ⟨c, h⟩
  have hext_row : ∀ (u : FF → ℝ) (r : R) (ht : rowv α r v = β r),
      rowv α r (ext u) = if h : unit r then 0 else Mr.mulVec u ⟨r, ht, h⟩ := by
    intro u r ht
    by_cases hr : unit r
    · rw [dif_pos hr]
      obtain ⟨c', hc', hz⟩ := hunit r hr
      rw [rowv, Finset.sum_eq_single c']
      · have hfx : Fx c' := ⟨r, hr, ht, by rcases hc' with h | h <;> rw [h] <;> decide⟩
        simp [ext, hfx]
      · intro c'' _ hne
        rw [hz c'' hne]
        simp
      · simp
    · rw [dif_neg hr]
      simp only [rowv, Matrix.mulVec, dotProduct, Mr, Mz, Matrix.map_apply,
        eq_intCast]
      rw [← Fintype.sum_subtype_add_sum_subtype Fx]
      have h0 : ∑ c : {c // Fx c}, (α r c.1 : ℝ) * ext u c.1 = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [ext, c.2]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ext, c.2, dite_false]
      rfl
  have hinj : Function.Injective Mr.mulVec := by
    intro u u' huu
    have hdiff : Mr.mulVec (u - u') = 0 := by rw [Matrix.mulVec_sub, huu, sub_self]
    have hz := hspan (ext (u - u')) fun r ht => by
      rw [hext_row _ r ht]
      split_ifs with hr
      · rfl
      · rw [hdiff]; rfl
    funext c
    have := congrFun hz c.1
    simp only [ext, c.2, dite_false, Pi.sub_apply, Pi.zero_apply] at this
    linarith
  -- the normal matrix
  let Nz : Matrix FF FF ℤ := Mzᵀ * Mz
  let Nr : Matrix FF FF ℝ := Nz.map (Int.castRingHom ℝ)
  have hNr : Nr = Mrᵀ * Mr := by
    simp only [Nr, Nz, Mr, Matrix.map_mul, Matrix.transpose_map]
  have hNinj : Function.Injective Nr.mulVec := by
    intro u u' huu
    have hdiff : Nr.mulVec (u - u') = 0 := by rw [Matrix.mulVec_sub, huu, sub_self]
    have hdot : (Mr.mulVec (u - u')) ⬝ᵥ (Mr.mulVec (u - u')) = 0 := by
      have : (u - u') ⬝ᵥ (Nr.mulVec (u - u')) = (Mr.mulVec (u - u')) ⬝ᵥ (Mr.mulVec (u - u')) := by
        rw [hNr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← this, hdiff, dotProduct_zero]
    have := dotProduct_self_eq_zero.mp hdot
    have h2 : u - u' = 0 := hinj (by rw [this, Matrix.mulVec_zero])
    exact sub_eq_zero.mp h2
  have hNunit : IsUnit Nr := Matrix.mulVec_injective_iff_isUnit.mp hNinj
  have hdetr : Nr.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Nr).mp hNunit).ne_zero
  have hdet_cast : Nr.det = ((Nz.det : ℤ) : ℝ) := by
    rw [show Nr = (Int.castRingHom ℝ).mapMatrix Nz from rfl, ← RingHom.map_det]
    rfl
  have hdetz : Nz.det ≠ 0 := by
    intro h
    apply hdetr
    rw [hdet_cast, h]
    simp
  -- the equations satisfied by the free coordinates
  let vF : FF → ℝ := fun c => v c.1
  let b : G → ℝ := fun r => β r.1 - ∑ c : {c // Fx c}, (α r.1 c.1 : ℝ) * v c.1
  have hMv : Mr.mulVec vF = b := by
    funext r
    have ht := r.2.1
    simp only [rowv] at ht
    rw [← Fintype.sum_subtype_add_sum_subtype Fx] at ht
    show ∑ c : FF, (α r.1 c.1 : ℝ) * v c.1 = β r.1 - ∑ c : {c // Fx c}, (α r.1 c.1 : ℝ) * v c.1
    linarith
  have hb : ∀ r : G, ∃ n : ℤ, b r * Δ = n := by
    intro r
    obtain ⟨n, hn⟩ := hβ r.1
    have : ∀ c : {c // Fx c}, ∃ n : ℤ, (α r.1 c.1 : ℝ) * v c.1 * Δ = n := by
      intro c
      obtain ⟨n', hn'⟩ := hfix c.1 c.2
      exact ⟨α r.1 c.1 * n', by rw [mul_assoc, hn']; push_cast; ring⟩
    choose g hg using this
    refine ⟨n - ∑ c, g c, ?_⟩
    simp only [b, sub_mul, Finset.sum_mul, hn, hg]
    push_cast
    ring
  have hsol : Nr.det • vF = (Nr.adjugate * Mrᵀ).mulVec b := by
    have h1 : Nr.mulVec vF = Mrᵀ.mulVec b := by
      rw [hNr, ← Matrix.mulVec_mulVec, hMv]
    have h2 := congrArg (Nr.adjugate.mulVec) h1
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_mulVec] at h2
    rw [← h2, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadj : Nr.adjugate * Mrᵀ = (Nz.adjugate * Mzᵀ).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul, Matrix.transpose_map]
    congr 1
    exact ((Int.castRingHom ℝ).map_adjugate Nz).symm
  have hfree : ∀ c : FF, ∃ n : ℤ, v c.1 * (Nz.det * Δ) = n := by
    intro c
    have hc := congrFun hsol c
    simp only [Pi.smul_apply, smul_eq_mul, vF] at hc
    rw [hadj] at hc
    choose g hg using hb
    refine ⟨∑ r, (Nz.adjugate * Mzᵀ) c r * g r, ?_⟩
    have : v c.1 * (Nz.det * Δ) = (Nr.det * v c.1) * Δ := by rw [hdet_cast]; ring
    rw [this, hc]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hg r]
    simp only [eq_intCast]
    ring
  -- the bound on the determinant
  have hcardG : Fintype.card G ≤ m := by
    refine le_trans ?_ hm
    exact Fintype.card_le_of_injective (fun r => ⟨r.1, r.2.2⟩) fun r r' h => by
      apply Subtype.ext
      simpa using congrArg Subtype.val h
  have hcardF : Fintype.card FF ≤ Fintype.card G := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Mr.mulVecLin) hinj
    simpa using this
  have hentry : ∀ i j, |Nz i j| ≤ 4 * m := by
    intro i j
    simp only [Nz, Matrix.mul_apply, Matrix.transpose_apply, Mz]
    calc |∑ r : G, α r.1 i.1 * α r.1 j.1| ≤ ∑ r : G, |α r.1 i.1 * α r.1 j.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : G, (4 : ℤ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          have h1 := hgen r.1 r.2.2 i.1
          have h2 := hgen r.1 r.2.2 j.1
          nlinarith [abs_nonneg (α r.1 i.1), abs_nonneg (α r.1 j.1)]
      _ = 4 * Fintype.card G := by simp [mul_comm]
      _ ≤ 4 * m := by exact_mod_cast Nat.mul_le_mul_left 4 hcardG
  have hdetle : |Nz.det| ≤ ((Fintype.card FF).factorial * (4 * m) ^ (Fintype.card FF) : ℕ) := by
    have := Matrix.det_le (A := Nz) (abv := AbsoluteValue.abs) (x := (4 * m : ℤ)) hentry
    simpa using this
  have hdetle' : Nz.det.natAbs ≤ m.factorial * (4 * m) ^ m := by
    have h1 : (Fintype.card FF).factorial * (4 * m) ^ (Fintype.card FF) ≤
        m.factorial * (4 * m) ^ m := by
      have hFm : Fintype.card FF ≤ m := hcardF.trans hcardG
      refine Nat.mul_le_mul (Nat.factorial_le hFm) ?_
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        have : Fintype.card FF = 0 := by omega
        rw [this]
      · exact Nat.pow_le_pow_right (by omega) hFm
    have : (Nz.det.natAbs : ℤ) ≤ ((m.factorial * (4 * m) ^ m : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hdetle.trans (by exact_mod_cast h1)
    exact_mod_cast this
  obtain ⟨q, hq⟩ := dvd_Kc hdetz hdetle'
  generalize hd : Nz.det = d at hfree hq hdetz
  intro c
  by_cases hc : Fx c
  · obtain ⟨n, hn⟩ := hfix c hc
    refine ⟨n * Kc m, ?_⟩
    rw [← mul_assoc, hn]
    push_cast
    ring
  · obtain ⟨n, hn⟩ := hfree ⟨c, hc⟩
    have hK : ((Kc m : ℤ) : ℝ) = ((d.natAbs : ℤ) : ℝ) * (q : ℝ) := by
      rw [hq]; push_cast; ring
    rcases Int.natAbs_eq d with hs | hs
    · refine ⟨n * q, ?_⟩
      have h1 : ((d.natAbs : ℤ) : ℝ) = (d : ℝ) := by rw [← hs]
      have h2 : ((Kc m : ℕ) : ℝ) = ((Kc m : ℤ) : ℝ) := rfl
      rw [h2, hK, h1]
      push_cast
      linear_combination (q : ℝ) * hn
    · refine ⟨-(n * q), ?_⟩
      have h1 : ((d.natAbs : ℤ) : ℝ) = -(d : ℝ) := by
        have : (d.natAbs : ℤ) = -d := by omega
        rw [this]; push_cast; ring
      have h2 : ((Kc m : ℕ) : ℝ) = ((Kc m : ℤ) : ℝ) := rfl
      rw [h2, hK, h1]
      push_cast
      linear_combination (-(q : ℝ)) * hn

end CF.Grid
