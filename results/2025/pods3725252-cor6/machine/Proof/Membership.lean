import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Relation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# MCS Counting is in #P

The verifier checks that the certificate `X` is a common subsequence and that no string obtained
from `X` by inserting one symbol is a common subsequence. This characterizes the MCSs: a common
supersequence `Y ≠ X` of `X` contains such a one-symbol insertion (`exists_ins_sublist`), which
is then also a common subsequence. Subsequences are tested greedily (`subB`).
-/

namespace MCSProof

open List Turing.MultiTapeTM Cslib.Complexity Problem

/-! ### Greedy subsequence test -/

/-- Match the next symbol of the remaining pattern, if it is `y`. -/
def gstep (st : List Bool) (y : Bool) : List Bool :=
  if (st.headD false == y) && !st.isEmpty then st.tail else st

/-- Greedy test for `w <+ L`. -/
def subB (w L : List Bool) : Bool := (L.foldl gstep w).isEmpty

theorem foldl_gstep_nil (L : List Bool) : L.foldl gstep [] = [] := by
  induction L with
  | nil => rfl
  | cons y L ih => simp [gstep, ih]

theorem foldl_gstep_eq_nil_iff : ∀ (L w : List Bool), L.foldl gstep w = [] ↔ w <+ L
  | [], w => by simp
  | y :: L, [] => by simp [gstep, foldl_gstep_nil]
  | y :: L, x :: r => by
    rw [List.foldl_cons]
    by_cases hxy : x = y
    · subst hxy
      simp only [gstep, List.headD_cons, beq_self_eq_true, List.isEmpty_cons, Bool.not_false,
        Bool.and_self, ite_true, List.tail_cons]
      rw [foldl_gstep_eq_nil_iff L r, cons_sublist_cons]
    · have : gstep (x :: r) y = x :: r := by
        simp [gstep, hxy]
      rw [this, foldl_gstep_eq_nil_iff L (x :: r)]
      constructor
      · exact fun h => h.cons _
      · intro h
        rcases sublist_cons_iff.1 h with h | ⟨r', hr', _⟩
        · exact h
        · cases hr'; exact absurd rfl hxy

theorem subB_iff (w L : List Bool) : subB w L = true ↔ w <+ L := by
  rw [subB, List.isEmpty_iff, foldl_gstep_eq_nil_iff]

/-- `w` is a common subsequence of `S`. -/
def isCommon (S : List (List Bool)) (w : List Bool) : Bool := S.all fun L => subB w L

theorem isCommon_iff (S : Instance) (w : List Bool) :
    isCommon S w = true ↔ IsCommonSubseq S w := by
  simp [isCommon, subB_iff, IsCommonSubseq, IsSubseq]

/-! ### One-symbol insertions -/

/-- Insert `b` at position `i` of `w`. -/
def ins (w : List Bool) (i : ℕ) (b : Bool) : List Bool := w.take i ++ b :: w.drop i

theorem sublist_ins (w : List Bool) (i : ℕ) (b : Bool) : w <+ ins w i b := by
  rw [ins]
  conv_lhs => rw [← List.take_append_drop i w]
  exact (Sublist.refl _).append ((Sublist.refl _).cons _)

theorem length_ins {w : List Bool} {i : ℕ} (hi : i ≤ w.length) (b : Bool) :
    (ins w i b).length = w.length + 1 := by
  simp [ins]; omega

theorem ins_cons (a : Bool) (w : List Bool) (i : ℕ) (b : Bool) :
    ins (a :: w) (i + 1) b = a :: ins w i b := by
  simp [ins]

/-- A proper supersequence contains a one-symbol insertion. -/
theorem exists_ins_sublist : ∀ {w Y : List Bool}, w <+ Y → w ≠ Y →
    ∃ i ≤ w.length, ∃ b, ins w i b <+ Y
  | _, _, .slnil, h => absurd rfl h
  | w, _, .cons a h, _ => ⟨0, Nat.zero_le _, a, by simpa [ins] using h.cons_cons a⟩
  | _, _, .cons_cons a h, hne => by
    obtain ⟨i, hi, b, hb⟩ := exists_ins_sublist h (fun he => hne (by rw [he]))
    exact ⟨i + 1, by simpa using hi, b, by rw [ins_cons]; exact hb.cons_cons a⟩

/-- The verifier of MCSs. -/
def verifier (x : List (List Bool) × List Bool) : Bool :=
  isCommon x.1 x.2 && (List.range (x.2.length + 1)).all fun i =>
    !isCommon x.1 (ins x.2 i false) && !isCommon x.1 (ins x.2 i true)

theorem verifier_iff (S : Instance) (w : List Bool) : verifier (S, w) = true ↔ IsMCS S w := by
  simp only [verifier, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    isCommon_iff]
  constructor
  · rintro ⟨hc, hins⟩
    refine ⟨hc, fun Y hwY hY => ?_⟩
    by_contra hne
    obtain ⟨i, hi, b, hb⟩ := exists_ins_sublist hwY (Ne.symm hne)
    have h := hins i (by omega)
    have hcb : IsCommonSubseq S (ins w i b) := fun Si hSi => hb.trans (hY Si hSi)
    rw [← isCommon_iff] at hcb
    cases b
    · rw [hcb] at h; simp at h
    · rw [hcb] at h; simp at h
  · rintro ⟨hc, hmax⟩
    refine ⟨hc, fun i hi => ?_⟩
    have hne : ∀ b, ins w i b ≠ w := fun b he => by
      have := congrArg List.length he
      rw [length_ins (by omega)] at this
      omega
    constructor
    · by_contra h
      simp only [Bool.not_eq_false, isCommon_iff] at h
      exact hne false (hmax _ (sublist_ins w i false) h)
    · by_contra h
      simp only [Bool.not_eq_false, isCommon_iff] at h
      exact hne true (hmax _ (sublist_ins w i true) h)

/-! ### Polynomial time -/

@[fun_prop]
theorem computableInPolyTime_gstep :
    ComputableInPolyTime (fun p : List Bool × Bool => gstep p.1 p.2)
      (encPair encBits encBool) encBits := by
  unfold gstep
  fun_prop

theorem length_gstep_le (st : List Bool) (y : Bool) : (gstep st y).length ≤ st.length := by
  unfold gstep; split_ifs <;> simp

@[fun_prop]
theorem computableInPolyTime_subB :
    ComputableInPolyTime (fun p : List Bool × List Bool => subB p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hfold := ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encPair encBits encBits) (encA := encBool) (encB := encBits) (encL := encBits)
    (list := fun p : List Bool × List Bool => p.2)
    (init := fun p : List Bool × List Bool => p.1)
    (step := fun _ st y => gstep st y)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun _ => 0)
    ⟨PolyBounded.const 0, fun x st v _ => by simpa using length_gstep_le st v⟩
  unfold subB
  fun_prop

@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair (encList encBits) encBits) encBool := by
  unfold verifier isCommon ins
  fun_prop

/-- An MCS is at most as long as the encoding of the instance. -/
theorem length_le_of_isMCS {S : Instance} {w : List Bool} (h : IsMCS S w) :
    w.length ≤ (Spec.enc S).length := by
  cases S with
  | nil => exact absurd h (not_isMCS_nil w)
  | cons a rest =>
    have h1 : w.length ≤ a.length := (h.1 a List.mem_cons_self).length_le
    rw [Spec.enc_length]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **MCS Counting is in #P.** -/
theorem count_mem_SharpP : Problem.count ∈ SharpP Spec.enc := by
  have hR : (fun S w => IsMCS S w) ∈ FNP Spec.enc := by
    refine ⟨⟨Polynomial.X, fun S w h => by simpa using length_le_of_isMCS h⟩, verifier,
      computableInPolyTime_verifier, fun S w => (verifier_iff S w).symm⟩
  have h := searchCount_mem_SharpP hR
  convert h using 1
  funext S
  rw [searchCount, count_eq_ncard, Set.ncard_def]
  rfl

end MCSProof
