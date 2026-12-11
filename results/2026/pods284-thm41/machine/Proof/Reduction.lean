import Proof.Post
import Proof.Encode
import Proof.Oracle

/-! The oracle program computing the 0/1 permanent from the Shapley values. -/

namespace Proof

open Problem Turing.MultiTapeTM Cslib.Complexity Polynomial

open Classical

variable (c : Case) (W : Witness c.1.query)

/-- The oracle language. -/
def O : Set (List Bool) := bitGraph Spec.enc (count (paramOf c W))

/-- The `t`-th request: bit `t % L` of the value on the instance `t / L`. -/
def reqF (A : List (List Bool)) (t : ℕ) : List Bool :=
  encPair Spec.enc encNat (inst W (rst A (t / Lbits A)), t % Lbits A)

/-- The number of requests. -/
def cntF (A : List (List Bool)) : ℕ := (Dval A + 1) * Lbits A

theorem reqF_eq (A : List (List Bool)) (t : ℕ) :
    reqF c W A t = encPair encData encNat (instData W A (t / Lbits A), t % Lbits A) := by
  simp only [reqF, encPair_apply, enc_inst]

theorem reqF_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => reqF c W p.1 p.2)
      (encPair encBoolTable encUnary) encBits := by
  simp only [reqF_eq]
  apply ComputableInPolyTime.encoding_comp
  have hL : ComputableInPolyTime (fun p : List (List Bool) × ℕ => Lbits p.1)
      (encPair encBoolTable encUnary) encUnary := by fun_prop
  have hdiv : ComputableInPolyTime (fun p : List (List Bool) × ℕ => (p.1, p.2 / Lbits p.1))
      (encPair encBoolTable encUnary) (encPair encBoolTable encUnary) :=
    (ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.snd _ _) hL)
  have hmod : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.2 % Lbits p.1)
      (encPair encBoolTable encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd _ _) hL)
  exact ((instData_polyTime W).comp hdiv).prod hmod

theorem cntF_polyTime : ComputableInPolyTime cntF encBoolTable encUnary := by
  unfold cntF
  fun_prop

/-- The bits read by the program. -/
noncomputable def bitsF (A : List (List Bool)) : List Bool :=
  List.ofFn fun i : Fin (cntF A) => decide (reqF c W A i ∈ O c W)

lemma Lbits_pos (A : List (List Bool)) : 0 < Lbits A := by unfold Lbits; omega

theorem chunk_eq (A : List (List Bool)) (m : ℕ) (hm : m ≤ Dval A) :
    ((bitsF c W A).drop (m * Lbits A)).take (Lbits A) =
      Cslib.BitString.lowBits (Lbits A) (count (paramOf c W) (inst W (rst A m))) := by
  have hL := Lbits_pos A
  have hlen : (bitsF c W A).length = (Dval A + 1) * Lbits A := by simp [bitsF, cntF]
  have hle : m * Lbits A + Lbits A ≤ (Dval A + 1) * Lbits A := by
    have := Nat.mul_le_mul_right (Lbits A) (show m + 1 ≤ Dval A + 1 by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  apply List.ext_getElem
  · simp [Cslib.BitString.lowBits, hlen]; omega
  · intro k h1 h2
    simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop, bitsF, List.getElem_ofFn]
    have hk : k < Lbits A := by simpa [Cslib.BitString.lowBits] using h2
    have hdiv : (m * Lbits A + k) / Lbits A = m := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (m * Lbits A + k) % Lbits A = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    unfold reqF O
    rw [hdiv, hmod]
    exact answersBits_bitGraph Spec.enc _ _ _

theorem valueAt_eq (A : List (List Bool)) (m : ℕ) (hm : m ≤ Dval A) :
    valueAt A (bitsF c W A) m = ilin (X ^ m * Ppoly A (reps A)) := by
  unfold valueAt
  rw [chunk_eq c W A m hm, ofBits_lowBits (count_lt c W A m hm), count_inst,
    decodeRat_encodeRat]

theorem post_eq (A : List (List Bool)) :
    post A (bitsF c W A) = ZeroOnePermanent A := by
  unfold post
  rw [sysOf'_eq, solve_correct]
  · simp
  · intro m hm
    rw [rhsOf, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    exact valueAt_eq c W A m hm
  · rw [rhsOf, List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- **The 0/1 permanent is computable in polynomial time with the oracle.** -/
theorem permanent_oracle :
    ComputableInPolyTimeWithOracle (O c W) ZeroOnePermanent encBoolTable encNat := by
  have h := readBits_post (O c W) (reqF_polyTime c W) cntF_polyTime post_polyTime
  have heq : (fun A => post A (List.ofFn fun i : Fin (cntF A) =>
      decide (reqF c W A i ∈ O c W))) = ZeroOnePermanent := by
    funext A
    exact post_eq c W A
  rw [heq] at h
  exact h

end Proof
