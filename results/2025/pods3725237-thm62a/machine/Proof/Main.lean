import Proof.Final
import Spec

/-!
# EXPSPACE-hardness of the minimization problem for CRPQs
-/

namespace Proof

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

/-- The number of address bits used for inputs of length `n`. -/
def mOf (K c : ℕ) (n : ℕ) : ℕ := n ^ K + n + c + 4

theorem two_pow_ge (x : ℕ) : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self

theorem mOf_bounds (K c n : ℕ) :
    2 ≤ mOf K c n ∧ n + 3 ≤ 2 ^ (mOf K c n - 1) ∧ c * 2 ^ (n ^ K) + c + 3 ≤ 2 ^ (mOf K c n - 1) := by
  unfold mOf
  refine ⟨by omega, ?_, ?_⟩
  · have := two_pow_ge (n ^ K + n + c + 4 - 1); omega
  · have h1 : 2 ^ (n ^ K + n + c + 4 - 1) = 2 ^ (n ^ K) * 2 ^ (n + c + 3) := by
      rw [← pow_add]; congr 1; omega
    have h2 : 2 * (n + c + 3) ≤ 2 ^ (n + c + 3) := by
      have := two_pow_ge (n + c + 2)
      rw [show n + c + 3 = (n + c + 2) + 1 by omega, pow_succ]; omega
    have h3 : 1 ≤ 2 ^ (n ^ K) := Nat.one_le_two_pow
    rw [h1]
    nlinarith

end Proof

namespace Proof

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

theorem headBound {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (w : List Bool) {s : ℕ}
    (hs : tm.RunsInSpace w s) (t : ℕ) (i : Fin k) :
    ((tm.runFrom (tm.initCfg w) t).workTapePos i).natAbs < s := by
  set p := MultiTapeNTM.ComputationPath.ofDeterministic tm w t with hp
  have h1 := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath
    (by intro i z; rw [p.head_eq]; rfl) (by intro i; rw [p.head_eq]; rfl) i
  have hlast : p.toRunPath.last = tm.runFrom (tm.initCfg w) t := by
    rw [computationPath_last_eq_runFrom]; rfl
  rw [hlast] at h1
  have h2 : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤ p.space :=
    Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h3 := hs p
  omega

end Proof

namespace Proof

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

/-- The reduction is correct. -/
theorem reduction_correct {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {α : Type} (encA : α ↪ List Bool) (A : Set α) (K c : ℕ)
    (htm : ∀ a, ∃ tt, tm.ComputesInTimeAndSpace (encA a) [indicator A a] tt
      (c * 2 ^ ((encA a).length ^ K) + c)) (a : α) :
    a ∈ A ↔ IsYes (redInstance tm (encA a) (mOf K c (encA a).length)) := by
  obtain ⟨tt, hcomp, -, hspace⟩ := htm a
  set w := encA a
  set m := mOf K c w.length
  obtain ⟨hm, hn, hsb⟩ := mOf_bounds K c w.length
  rw [redInstance_iff tm w hm (by omega)]
  have hsp : ∀ t i, ((tm.runFrom (tm.initCfg w) t).workTapePos i).natAbs + 3 ≤ 2 ^ (m - 1) := by
    intro t i
    have := headBound tm w hspace t i
    have h2 : c * 2 ^ (w.length ^ K) + c + 3 ≤ 2 ^ (m - 1) := hsb
    omega
  rw [TM.exists_valid_iff (by omega) hn hsp]
  obtain ⟨u, hu, hout⟩ := hcomp
  constructor
  · intro ha
    rintro ⟨T, hT, hTout⟩
    have e1 := runFrom_eq_of_halt tm (tm.initCfg w) (le_max_left T u) hT
    have e2 := runFrom_eq_of_halt tm (tm.initCfg w) (le_max_right T u) hu
    rw [← e1, e2, hout] at hTout
    simp [indicator, ha] at hTout
  · intro h
    by_contra ha
    apply h
    exact ⟨u, hu, by rw [hout]; simp [indicator, ha]⟩

/-- **Theorem 6.2**, given that the reduction is computable in polynomial time. -/
theorem main_of_polytime
    (hpoly : ∀ {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
      (tm : MultiTapeTM k Bool State) (K c : ℕ),
      ComputableInPolyTime (fun w : List Bool => redInstance tm w (mOf K c w.length))
        encBits Spec.enc) :
    MainStatement := by
  intro α encA A hA
  obtain ⟨K, hK⟩ := mem_EXPSPACE_iff.1 hA
  obtain ⟨c1, c2, t, hdec⟩ := hK
  obtain ⟨k, State, hfin, tm, htm⟩ := hdec
  haveI := Fintype.ofFinite State
  classical
  refine ⟨fun a => redInstance tm (encA a) (mOf K (c1 + c2) (encA a).length), ?_, ?_⟩
  · have h1 : ComputableInPolyTime (fun a => encA a) encA encBits :=
      ComputableInPolyTime.of_eq (fun a => rfl)
    exact (hpoly tm K (c1 + c2)).comp h1
  · intro a
    apply reduction_correct tm encA A K (c1 + c2)
    intro a
    obtain ⟨h1, h2, h3⟩ := htm a
    refine ⟨_, h1, h2, h3.mono ?_⟩
    have : 1 ≤ 2 ^ ((encA a).length ^ K) := Nat.one_le_two_pow
    nlinarith

end Proof
