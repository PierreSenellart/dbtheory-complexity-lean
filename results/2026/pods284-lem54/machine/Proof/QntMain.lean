import Proof.Common

/-!
# Hardness for `Qnt_q ∘ τ_{>0} ∘ Q_xyy`

One query: the Shapley value of `S(1)` in `inst (cfgQ q n) A` is `wt m n / 2 · perm A`.
-/

namespace Proof

open Problem Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-- The instance asked about. -/
def IQ (q : ℚ) (A : List (List Bool)) : Instance := inst (cfgQ q A.length) A

/-- The number of bits read. -/
def cntQ (A : List (List Bool)) : ℕ :=
  2 * ((edgesF A).card + A.length * A.length + ((edgesF A).card + 1) * ((edgesF A).card + 1) + 2)
    + 2

/-- `1 / wt m n`. -/
def invW (A : List (List Bool)) : ℚ :=
  (((edgesF A).card + 1).factorial : ℚ) /
    ((A.length.factorial * ((edgesF A).card - A.length).factorial : ℕ) : ℚ)

theorem wt_mul_invW (A : List (List Bool)) : wt (edgesF A).card A.length * invW A = 1 := by
  unfold wt invW
  have h1 : (((edgesF A).card + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((A.length.factorial * ((edgesF A).card - A.length).factorial : ℕ) : ℚ) ≠ 0 := by
    positivity
  field_simp

/-- The post-processing. -/
def postQ (p : List (List Bool) × List Bool) : ℕ :=
  (decodeRat (ofBits p.2) * invW p.1 * 2).num.toNat

theorem shapley_qnt_lt {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (A : List (List Bool)) :
    count (.qnt ⟨q, hq0, hq1⟩) (IQ q A) < 2 ^ cntQ A := by
  unfold IQ
  rw [count_inst, shapley_qnt hq0 hq1]
  set m := (edgesF A).card
  set n := A.length
  set P := ZeroOnePermanent A
  have hv : wt m n / 2 * (P : ℚ) =
      ((P * n.factorial * (m - n).factorial : ℕ) : ℚ) / ((2 * (m + 1).factorial : ℕ) : ℚ) := by
    unfold wt; push_cast; ring
  rw [hv]
  obtain ⟨hN, hD⟩ := num_den_le (P * n.factorial * (m - n).factorial) (2 * (m + 1).factorial)
    (by positivity)
  set k := m + n * n + (m + 1) * (m + 1) + 2
  have hP : P ≤ 2 ^ m := perm_le A
  have hk1 : P * n.factorial * (m - n).factorial < 2 ^ k := by
    have h1 := factorial_le_two_pow n
    have h2 := factorial_le_two_pow (m - n)
    have h3 : (m - n) * (m - n) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc P * n.factorial * (m - n).factorial ≤ 2 ^ m * 2 ^ (n * n) * 2 ^ ((m - n) * (m - n)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hP h1) h2
      _ = 2 ^ (m + n * n + (m - n) * (m - n)) := by rw [← pow_add, ← pow_add]
      _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk2 : 2 * (m + 1).factorial < 2 ^ k := by
    have h1 := factorial_le_two_pow (m + 1)
    calc 2 * (m + 1).factorial ≤ 2 * 2 ^ ((m + 1) * (m + 1)) := by omega
      _ = 2 ^ ((m + 1) * (m + 1) + 1) := by rw [pow_succ]; ring
      _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := encodeRat_lt (((P * n.factorial * (m - n).factorial : ℕ) : ℚ) /
    ((2 * (m + 1).factorial : ℕ) : ℚ)) k (by omega) (by omega)
  unfold cntQ
  exact this

theorem postQ_correct {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (A : List (List Bool)) :
    postQ (A, List.ofFn fun i : Fin (cntQ A) =>
      (count (.qnt ⟨q, hq0, hq1⟩) (IQ q A)).testBit i) = ZeroOnePermanent A := by
  unfold postQ
  simp only
  rw [ofBits_ofFn_testBit _ _ (shapley_qnt_lt hq0 hq1 A), IQ, count_inst, decodeRat_encodeRat,
    shapley_qnt hq0 hq1]
  have : wt (edgesF A).card A.length / 2 * (ZeroOnePermanent A : ℚ) * invW A * 2 =
      (ZeroOnePermanent A : ℚ) := by
    have := wt_mul_invW A
    calc _ = (wt (edgesF A).card A.length * invW A) * (ZeroOnePermanent A : ℚ) := by ring
      _ = _ := by rw [this, one_mul]
  rw [this]
  simp

namespace PT

theorem IQ (q : ℚ) : ComputableInPolyTime (IQ q) encTable Spec.enc := by
  have h := PT.inst true (A := id) (K := fun _ => 2 * (q.den - q.num.toNat))
    (Z := fun _ => 2 * q.num.toNat) (oP := fun _ => q.den - q.num.toNat)
    (oN := fun A : List (List Bool) => 2 * q.num.toNat * A.length + q.num.toNat)
    id' (const _) (const _) (const _)
    (unary_add' (unary_mul' (const _) (lenT id')) (const _))
  exact h

theorem cntQ : ComputableInPolyTime Proof.cntQ encTable encUnary := by
  have hm := numEdges (A := id) id'
  have hn := lenT (A := id) id'
  unfold Proof.cntQ
  exact unary_add' (unary_mul' (const 2) (unary_add' (unary_add' (unary_add' hm
    (unary_mul' hn hn)) (unary_mul' (unary_add' hm (const 1)) (unary_add' hm (const 1))))
    (const 2))) (const 2)

theorem postQ : ComputableInPolyTime Proof.postQ (encPair encTable encBits) encNat := by
  have hA : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1)
      (encPair encTable encBits) encTable := fst _ _
  have hv := Proof.ComputableInPolyTime.decodeRat.comp (bitsToNat.comp (snd encTable encBits))
  have hw := invWt (numEdges hA) (lenT hA)
  have h := intBin_toNat.comp (rat_num.comp (rat_mul' (rat_mul' hv hw) (const (2 : ℚ))))
  exact h

end PT

/-- **Hardness for the quantile query.** -/
theorem qnt_main (q : Set.Ioo (0 : ℚ) 1) :
    HardUnder (fun enc f g => ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f enc encNat)
      @SharpP (count (.qnt q)) := by
  classical
  obtain ⟨q, hq0, hq1⟩ := q
  intro α enc f hf
  obtain ⟨r, post1, hr, hpost1, hfr⟩ := zeroOnePermanent_sharpPMetricComplete.2 enc f hf
  have hreq : ComputableInPolyTime (fun p : α × ℕ => encPair Spec.enc encNat (IQ q (r p.1), p.2))
      (encPair enc encUnary) encBits := by
    have h := encoding_comp (((PT.IQ q).comp (hr.comp (fst enc encUnary))).prod
      (PT.u2b (snd enc encUnary)))
    exact h
  have hcnt : ComputableInPolyTime (fun a => cntQ (r a)) enc encUnary := PT.cntQ.comp hr
  have hpost : ComputableInPolyTime (fun p : α × List Bool => post1 (p.1, postQ (r p.1, p.2)))
      (encPair enc encBits) encNat := by
    have h := hpost1.comp ((fst enc encBits).prod
      (PT.postQ.comp ((hr.comp (fst enc encBits)).prod (snd enc encBits))))
    exact h
  refine oracle_of_bits _ f _ hreq _ hcnt _ hpost fun a => ?_
  have hbits : (List.ofFn fun i : Fin (cntQ (r a)) =>
      decide (encPair Spec.enc encNat (IQ q (r a), (i : ℕ)) ∈
        bitGraph Spec.enc (count (.qnt ⟨q, hq0, hq1⟩)))) =
      List.ofFn fun i : Fin (cntQ (r a)) => (count (.qnt ⟨q, hq0, hq1⟩) (IQ q (r a))).testBit i := by
    congr 1; funext i
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact answersBits_bitGraph Spec.enc _ _ _
  rw [hfr a]
  simp only
  rw [hbits, postQ_correct hq0 hq1]

end Proof
