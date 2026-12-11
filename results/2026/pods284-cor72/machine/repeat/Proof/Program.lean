import Proof.PolyPost
import Proof.Card
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# The oracle program for `#SAT`

The program reads, bit by bit, the values `count(D_r)` and `count(D'_r)` for `r = 0, …, N`,
decodes them and returns `∑_r κ_r (Shapley(D'_r) - Shapley(D_r)) + [φ = []] = #SAT(φ)`.
-/

namespace Problem

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL Cslib.Complexity Cslib.Probability

variable {P : Param} (pt : Pattern P.query)

/-- The word asking for bit `i mod B` of the value number `i / B`. -/
def reqOf (φ : CNF ℕ) (i : ℕ) : List Bool :=
  encPair encRawInst encNat
    ((rawInst pt φ (i / Bof φ / 2) (decide (i / Bof φ % 2 = 1))), i % Bof φ)

/-- The number of bits read. -/
def cntOf (φ : CNF ℕ) : ℕ := (Nof φ + Nof φ + 2) * Bof φ

theorem reqOf_eq (φ : CNF ℕ) (i : ℕ) :
    reqOf pt φ i = encPair Spec.enc encNat
      (qInst pt φ (i / Bof φ / 2) (decide (i / Bof φ % 2 = 1)), i % Bof φ) := by
  unfold reqOf
  rw [← toInst_rawInst]
  simp only [encPair_apply, enc_toInst]

theorem computableInPolyTime_reqOf :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => reqOf pt p.1 p.2) (encPair encCNF encUnary)
      encBits := by
  have hB := computableInPolyTime_Bof
  have hR := computableInPolyTime_rawInst pt
  have hg : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (p.1, (p.2 / Bof p.1 / 2, decide (p.2 / Bof p.1 % 2 = 1))))
      (encPair encCNF encUnary) (encPair encCNF (encPair encUnary encBool)) := by fun_prop
  have hm0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 % Bof p.1) (encPair encCNF encUnary)
      encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 % Bof p.1) (encPair encCNF encUnary)
      encNat := unary_to_binary.comp hm0
  have hpair := (hR.comp hg).prod hm
  exact ComputableInPolyTime.encoding_comp hpair

theorem computableInPolyTime_cntOf : ComputableInPolyTime cntOf encCNF encUnary := by
  have hN := computableInPolyTime_Nof
  have hB := computableInPolyTime_Bof
  unfold cntOf
  fun_prop

theorem chunk_ofFn (φ : CNF ℕ) (A : Set (List Bool)) (hA : AnswersBits Spec.enc (count P) A)
    {c : ℕ} (hc : c < Nof φ + Nof φ + 2) [DecidablePred (· ∈ A)] :
    chunk (Bof φ) c (List.ofFn fun i : Fin (cntOf φ) => decide (reqOf pt φ i ∈ A)) =
      Cslib.BitString.lowBits (Bof φ) (count P (qInst pt φ (c / 2) (decide (c % 2 = 1)))) := by
  set B := Bof φ
  have hcnt : (c + 1) * B ≤ cntOf φ := Nat.mul_le_mul_right _ (by omega)
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · simp only [chunk, List.length_take, List.length_drop, List.length_ofFn,
      Cslib.BitString.length_lowBits]
    have : c * B + B ≤ cntOf φ := by rw [add_one_mul] at hcnt; exact hcnt
    omega
  · have hj : j < B := by simpa [Cslib.BitString.lowBits] using h2
    simp only [chunk, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
    have hdiv : (c * B + j) / B = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
    have hmod : (c * B + j) % B = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, reqOf_eq, hdiv, hmod]
    exact hA _ _

theorem valOf_eq (φ : CNF ℕ) (A : Set (List Bool)) (hA : AnswersBits Spec.enc (count P) A)
    {c : ℕ} (hc : c < Nof φ + Nof φ + 2) [DecidablePred (· ∈ A)] :
    valOf (Bof φ) c (List.ofFn fun i : Fin (cntOf φ) => decide (reqOf pt φ i ∈ A)) =
      shapleyOf P (qInst pt φ (c / 2) (decide (c % 2 = 1))) := by
  rw [valOf, chunk_ofFn pt φ A hA hc, ofBits_lowBits, decodeRat_count (qInst_valid pt φ _ _)]
  exact count_qInst_lt pt φ (by omega) _

theorem post_correct (φ : CNF ℕ) (A : Set (List Bool)) (hA : AnswersBits Spec.enc (count P) A)
    [DecidablePred (· ∈ A)] :
    post (φ, List.ofFn fun i : Fin (cntOf φ) => decide (reqOf pt φ i ∈ A)) = SharpSAT φ := by
  have hN : Nof φ = (baseSet pt φ).card := (card_baseSet pt φ).symm
  have hsum : postSum φ (List.ofFn fun i : Fin (cntOf φ) => decide (reqOf pt φ i ∈ A)) =
      (φ.modelCount : ℚ) := by
    have hl : ∀ (n : ℕ) (g : ℕ → ℚ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i :=
      fun n g => rfl
    rw [modelCount_eq_sum pt φ, postSum, ← hN, hl]
    have hφ : (if φ.length = 0 then (1 : ℚ) else 0) = if φ = [] then 1 else 0 := by
      simp [List.length_eq_zero_iff]
    rw [hφ]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [valOf_eq pt φ A hA (by omega), valOf_eq pt φ A hA (by omega)]
    have h1 : (r + r + 1) / 2 = r := by omega
    have h2 : (r + r) / 2 = r := by omega
    have h3 : decide ((r + r + 1) % 2 = 1) = true := by simp; omega
    have h4 : decide ((r + r) % 2 = 1) = false := by simp; omega
    rw [h1, h2, h3, h4]
  simp only [post, SharpSAT, hsum, Rat.num_natCast, Int.toNat_natCast]

/-- **`#SAT` is computable in polynomial time with the oracle `count P`.** -/
theorem sharpSAT_oracle (pt : Pattern P.query) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count P)) SharpSAT encCNF encNat := by
  classical
  have hread := isOraclePPTOn_readBitsProgram (computableInPolyTime_reqOf pt)
    computableInPolyTime_cntOf
  have hpost : ComputableInPolyTime (fun q : CNF ℕ × List Bool => post (q.1, q.2))
      (encPair encCNF encBits) encNat := computableInPolyTime_post
  refine ⟨fun φ => (fun bits => post (φ, bits)) <$> readBitsProgram (reqOf pt) cntOf φ,
    ?_, fun φ => ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using
      hread.map_with (f := fun φ bits => post (φ, bits)) hpost
  · rw [Cslib.OracleComp.interpret_map, interpret_readBitsProgram]
    exact post_correct pt φ _ (answersBits_bitGraph Spec.enc (count P))

end Problem

/-- **Corollary 7.2 (hardness).** -/
theorem Problem.mainStatement : MainStatement := by
  intro P α enc f hf
  obtain ⟨pt⟩ := Problem.exists_pattern P.query P.notAllHierarchical
  obtain ⟨r, hr, hfr⟩ := Cslib.Complexity.CookLevin.SharpSAT_sharpPHard enc f hf
  have h := (Problem.sharpSAT_oracle pt).preprocess hr
  have hf' : f = fun a => Cslib.Complexity.SharpSAT (r a) := funext hfr
  rw [hf']
  exact h
