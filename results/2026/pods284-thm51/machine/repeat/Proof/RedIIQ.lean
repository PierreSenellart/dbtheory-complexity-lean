import Proof.Bounds

/-!
# The reduction in case II with `Qnt_q`
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

/-- The constant `ρ q / (1 - q)` of the padding. -/
def cQ (q : ℚ) : ℚ := (rhoQ q : ℚ) * (q / (1 - q))

theorem cQ_nonneg {q : ℚ} (hq : 0 < q ∧ q < 1) : 0 ≤ cQ q := by
  unfold cQ
  have : 0 < 1 - q := by linarith
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hq.1.le this.le)

/-- The padding, computed with integer arithmetic. -/
def P0' (q : ℚ) (n : ℕ) : ℕ := (cQ q).num.toNat * (2 * n) / (cQ q).den + 1

theorem floor_mul_nat_toNat (c : ℚ) (hc : 0 ≤ c) (m : ℕ) :
    ⌊c * m⌋.toNat = c.num.toNat * m / c.den := by
  have hnum : 0 ≤ c.num := Rat.num_nonneg.2 hc
  have key : c * m = ((c.num.toNat * m : ℕ) : ℚ) / ((c.den : ℕ) : ℚ) := by
    have h1 : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    push_cast
    rw [h1]
    conv_lhs => rw [← Rat.num_div_den c]
    ring
  rw [key, Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.toNat_natCast]

theorem P0Q_eq {q : ℚ} (hq : 0 < q ∧ q < 1) (n : ℕ) : P0Q q n = P0' q n := by
  unfold P0Q P0'
  rw [show (rhoQ q : ℚ) * (q / (1 - q)) = cQ q from rfl, floor_mul_nat_toNat _ (cQ_nonneg hq)]

/-- The element values of the quantile construction, written for the builder. -/
theorem elQ_eq (ρ w l : ℕ) : elQ ρ w l = -((w * ρ + l + 1 : ℕ) : ℤ) := by
  unfold elQ; push_cast; ring

theorem ev_eq (n : ℕ) (e : ℕ × ℕ) : ev n e = ((e.1 * n + e.2 + 2 : ℕ) : ℤ) := by
  unfold ev; push_cast; ring

theorem bv_eq (t : ℕ) : bv t = -((t + 1 : ℕ) : ℤ) := by unfold bv; push_cast; ring

section
variable (p : Param) (D : IIData p.case.val.1) (q : ℚ)

/-- The membership pairs of the quantile construction, as a list. -/
def membQL (A : List (List Bool)) (d : ℕ) : List (ℤ × ℤ) :=
  membL A.length (edgeList A) (rhoQ q) d (P0' q A.length) (elQ (rhoQ q)) (fun j => (j : ℤ))

theorem membQL_poly : ComputableInPolyTime (fun x : List (List Bool) × ℕ => membQL q x.1 x.2)
    (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by
  unfold membQL membL P0'
  simp only [elQ_eq, ev_eq, bv_eq]
  have := edgeList_poly
  have h1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (edgeList x.1).flatMap (fun e => (List.range (rhoQ q)).map fun l =>
        (-((e.1 * rhoQ q + l + 1 : ℕ) : ℤ), ((e.1 * x.1.length + e.2 + 2 : ℕ) : ℤ))))
      (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by polytime
  have h2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (edgeList x.1).flatMap (fun e => (List.range (rhoQ q)).map fun l =>
        (-(((x.1.length + e.2) * rhoQ q + l + 1 : ℕ) : ℤ), ((e.1 * x.1.length + e.2 + 2 : ℕ) : ℤ))))
      (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by polytime
  have h3 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (List.range (rhoQ q)).map fun l => (-((2 * x.1.length * rhoQ q + l + 1 : ℕ) : ℤ), (1 : ℤ)))
      (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by polytime
  have h4 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (List.range x.2).flatMap (fun t => (List.range (rhoQ q)).map fun l =>
        (-((2 * x.1.length * rhoQ q + l + 1 : ℕ) : ℤ), -((t + 1 : ℕ) : ℤ))))
      (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by polytime
  have h5 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (List.range ((cQ q).num.toNat * (2 * x.1.length) / (cQ q).den + 1)).map
        (fun j : ℕ => ((j : ℤ), (0 : ℤ))))
      (encPair encBoolTable encUnary) (encList (encPair encIntBin encIntBin)) := by polytime
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h1 h2) h3) h4) h5

theorem setsPL_poly : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
    setsPL x.1.length (edgeList x.1) x.2) (encPair encBoolTable encUnary) (encList encIntBin) := by
  unfold setsPL
  rw [show ev = fun n e => ((e.1 * n + e.2 + 2 : ℕ) : ℤ) from funext fun n => funext fun e => ev_eq n e,
    show bv = fun t => -((t + 1 : ℕ) : ℤ) from funext bv_eq]
  have := edgeList_poly
  polytime

theorem instIIQ_eq (hq : 0 < q ∧ q < 1) (A : List (List Bool)) (d : ℕ) :
    instIIQ D q A d = instII D (membQL q A d).toFinset (setsPL A.length (edgeList A) d).toFinset
      ([0] : List ℤ).toFinset 1 := by
  unfold instIIQ membQL
  rw [membL_toFinset, setsPL_toFinset, edgeList_toFinset, P0Q_eq hq]
  rfl

/-- The instances queried in the quantile construction. -/
def instsQ (A : List (List Bool)) : List Instance :=
  (List.range ((edgeList A).length + 1)).map fun d => instIIQ D q A d

theorem instsQ_poly (hq : 0 < q ∧ q < 1) : ComputableInPolyTime (instsQ p D q) encBoolTable
    (encList Spec.enc) := by
  have h1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => instIIQ D q x.1 x.2)
      (encPair encBoolTable encUnary) Spec.enc := by
    have := instII_poly D 1 (membQL_poly q) (setsPL_poly)
      (ComputableInPolyTime.const (([0] : List ℤ)) : ComputableInPolyTime
        (fun _ : List (List Bool) × ℕ => ([0] : List ℤ)) (encPair encBoolTable encUnary) (encList encIntBin))
    convert this using 1
    funext x
    exact instIIQ_eq p D q hq x.1 x.2
  have hr : ComputableInPolyTime (fun A : List (List Bool) => List.range ((edgeList A).length + 1))
      encBoolTable (encList encUnary) := by
    have := edgeList_poly
    polytime
  exact ComputableInPolyTime.mapWithInput hr h1

/-- The number of bits read per value. -/
def WQ (A : List (List Bool)) : ℕ :=
  4 * ((2 * (edgeList A).length + 1) * (2 * (edgeList A).length + 1) + (edgeList A).length) + 4

theorem WQ_poly : ComputableInPolyTime WQ encBoolTable encUnary := by
  unfold WQ
  have := edgeList_poly
  polytime

/-- The scaled values `P(e)`, in integers. -/
def scaledP (s : ℕ) (vals : List ℚ) : List ℤ :=
  (List.range (s + 1)).map fun e =>
    (vals.getD e 0 * (((s + e + 1).factorial / e.factorial : ℕ) : ℚ)).num

/-- The post-processing of the quantile construction. -/
def postQ (x : List (List Bool) × List ℚ) : ℕ :=
  if x.1.length ≤ (edgeList x.1).length then
    (recoverDZ (edgeList x.1).length (scaledP (edgeList x.1).length x.2) x.1.length).natAbs
  else 0

end

theorem scaledP_poly : ComputableInPolyTime (fun x : ℕ × List ℚ => scaledP x.1 x.2)
    (encPair encUnary (encList encRat)) (encList encIntBin) := by
  unfold scaledP
  have hr : ComputableInPolyTime (fun x : ℕ × List ℚ => List.range (x.1 + 1))
      (encPair encUnary (encList encRat)) (encList encUnary) := by polytime
  have hl : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ => q.1.2)
      (encPair (encPair encUnary (encList encRat)) encUnary) (encList encRat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ => q.2)
      (encPair (encPair encUnary (encList encRat)) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hget : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ => q.1.2.getD q.2 0)
      (encPair (encPair encUnary (encList encRat)) encUnary) encRat :=
    ComputableInPolyTime.listGetDWithInput hl hi 0
  have hF : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ =>
      (((q.1.1 + q.2 + 1).factorial / q.2.factorial : ℕ) : ℚ))
      (encPair (encPair encUnary (encList encRat)) encUnary) encRat := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ =>
        ((q.1.1 + q.2 + 1).factorial / q.2.factorial : ℕ))
        (encPair (encPair encUnary (encList encRat)) encUnary) encNat :=
      ComputableInPolyTime.binary_div' (by polytime) (by polytime)
    exact ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.intBin_natCast.comp h1)
  have hbody : ComputableInPolyTime (fun q : (ℕ × List ℚ) × ℕ =>
      (q.1.2.getD q.2 0 * (((q.1.1 + q.2 + 1).factorial / q.2.factorial : ℕ) : ℚ)).num)
      (encPair (encPair encUnary (encList encRat)) encUnary) encIntBin :=
    ComputableInPolyTime.rat_num.comp (g := fun q : (ℕ × List ℚ) × ℕ =>
      q.1.2.getD q.2 0 * (((q.1.1 + q.2 + 1).factorial / q.2.factorial : ℕ) : ℚ))
      (ComputableInPolyTime.rat_mul' hget hF)
  exact ComputableInPolyTime.mapWithInput (f := fun (x : ℕ × List ℚ) (e : ℕ) =>
    (x.2.getD e 0 * (((x.1 + e + 1).factorial / e.factorial : ℕ) : ℚ)).num) hr hbody

theorem postQ_poly : ComputableInPolyTime postQ (encPair encBoolTable (encList encRat)) encNat := by
  unfold postQ
  have hs : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => (edgeList x.1).length)
      (encPair encBoolTable (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list _).comp (edgeList_poly.comp (ComputableInPolyTime.fst _ _))
  have hn : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => x.1.length)
      (encPair encBoolTable (encList encRat)) encUnary := by polytime
  have hP : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      scaledP (edgeList x.1).length x.2) (encPair encBoolTable (encList encRat)) (encList encIntBin) :=
    scaledP_poly.comp (g := fun x : List (List Bool) × List ℚ => ((edgeList x.1).length, x.2))
      (hs.prod (ComputableInPolyTime.snd _ _))
  have hR : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      recoverDZ (edgeList x.1).length (scaledP (edgeList x.1).length x.2) x.1.length)
      (encPair encBoolTable (encList encRat)) encIntBin :=
    recoverDZ_poly.comp (g := fun x : List (List Bool) × List ℚ =>
      (((edgeList x.1).length, scaledP (edgeList x.1).length x.2), x.1.length)) ((hs.prod hP).prod hn)
  have hc : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      decide (x.1.length ≤ (edgeList x.1).length)) (encPair encBoolTable (encList encRat)) encBool := by
    polytime
  have h := ComputableInPolyTime.ite' hc (ComputableInPolyTime.intBin_natAbs.comp hR)
    (ComputableInPolyTime.const 0)
  convert h using 2 with x
  simp only [decide_eq_true_eq, Function.comp]

/-- `Pd` of natural coefficients is a natural number. -/
theorem Pd_nat (K : ℕ) (c : ℕ → ℕ) (e : ℕ) :
    Pd K (fun k => (c k : ℚ)) e =
      ((∑ k ∈ range (K + 1), c k * k.factorial * ((K + e - k).factorial / e.factorial) : ℕ) : ℚ) := by
  unfold Pd
  push_cast
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]

theorem scaledP_getD (K : ℕ) (vals : List ℚ) (c : ℕ → ℕ)
    (hv : ∀ e ≤ K, vals.getD e 0 = ∑ k ∈ range (K + 1), shapCoeff k (K + e + 1) * (c k : ℚ))
    (e : ℕ) (he : e ≤ K) :
    ((scaledP K vals).getD e 0 : ℚ) = Pd K (fun k => (c k : ℚ)) e := by
  unfold scaledP
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  rw [hv e he, Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity),
    ← Pd_eq_shap, Pd_nat, Rat.num_natCast]
  push_cast; rfl

/-- **The reduction for `Qnt_q`.** -/
theorem perm_oracle_IIQ (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D) {q : ℚ}
    (hα : p.case.val.2 = Agg.qnt q) (hq : 0 < q ∧ q < 1) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count p)) ZeroOnePermanent
      encBoolTable encNat := by
  apply reduction p (instsQ p D q) WQ postQ (instsQ_poly p D q hq) WQ_poly postQ_poly
  · intro A I hI
    unfold instsQ at hI
    rw [List.mem_map] at hI
    obtain ⟨d, _, rfl⟩ := hI
    exact valid_instIIQ p D q A d
  · intro A I hI
    unfold instsQ at hI
    rw [List.mem_map] at hI
    obtain ⟨d, hd, rfl⟩ := hI
    rw [List.mem_range, length_edgeList] at hd
    set s := (edges A).card
    have hsh := shapley_instIIQ p D hτ hα hq A d
    obtain ⟨⟨z, hz⟩, h0, hle⟩ := shap_sum_props s (s + d + 1) (by omega) (coverCount A)
    rw [← hsh] at hz h0 hle
    have hL : (s + d + 1).factorial ≤ 2 ^ ((2 * s + 1) * (2 * s + 1) + s) := by
      calc (s + d + 1).factorial ≤ 2 ^ ((s + d + 1) * (s + d + 1)) := factorial_le_two_pow _
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          have : s + d + 1 ≤ 2 * s + 1 := by omega
          nlinarith)
    have hR : |shapley p (instIIQ D q A d)| ≤ 2 ^ ((2 * s + 1) * (2 * s + 1) + s) := by
      rw [abs_of_nonneg h0]
      refine hle.trans ((sum_coverCount_le A).trans ?_)
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    have := ratCode_lt _ ((2 * s + 1) * (2 * s + 1) + s) (s + d + 1).factorial
      (Nat.factorial_pos _) hL ⟨z, by exact_mod_cast hz⟩ hR
    unfold WQ
    rw [length_edgeList]
    exact this
  · intro A
    unfold postQ instsQ
    rw [length_edgeList]
    set s := (edges A).card
    split_ifs with hn
    · have hv : ∀ e ≤ s, ((List.range (s + 1)).map fun d => shapley p (instIIQ D q A d)).getD e 0 =
          ∑ k ∈ range (s + 1), shapCoeff k (s + e + 1) * (coverCount A k : ℚ) := by
        intro e he
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        exact shapley_instIIQ p D hτ hα hq A e
      rw [List.map_map]
      have hz : recoverDZ s (scaledP s ((List.range (s + 1)).map
          fun d => shapley p (instIIQ D q A d))) A.length = (ZeroOnePermanent A : ℤ) := by
        apply recoverDZ_spec
        rw [recoverD_congr s _ (Pd s (fun k => (coverCount A k : ℚ)))
          (fun e he => scaledP_getD s _ (coverCount A) hv e he)]
        rw [recoverD_Pd _ _ hn, coverCount_eq_perm]
        exact (Int.cast_natCast _).symm
      simp only [Function.comp_def]
      rw [hz, Int.natAbs_natCast]
    · simp only at hn
      rw [← coverCount_eq_perm, coverCount_eq_zero (by omega)]

end Problem
