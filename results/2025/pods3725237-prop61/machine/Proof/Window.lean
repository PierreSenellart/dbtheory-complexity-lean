import Proof.MachineHist

/-! # A machine running in space `s` keeps its heads within `s` cells of the origin -/

namespace Proof.TM

open Turing

variable {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)

theorem abs_pos_lt_space {input : List Bool} {s : ℕ} (h : tm.RunsInSpace input s) (t : ℕ)
    (i : Fin k) : |(tm.runFrom (tm.initCfg input) t).workTapePos i| + 1 ≤ s := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm input t
  have hs : p.space ≤ s := h p
  obtain ⟨L, R, hLR⟩ := MultiTapeTM.exists_visitedByTapeHead_eq_Icc (tm.initCfg input) t i
  have hcard : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).spaceUsedByTape i ≤ s := by
    refine le_trans ?_ hs
    change _ ≤ ∑ j, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j
    exact Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hcard
  rw [hLR, Int.card_Icc] at hcard
  have h0 : (0 : ℤ) ∈ Finset.Icc L R := by
    rw [← hLR, MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
    exact ⟨0, Nat.zero_le _, rfl⟩
  have ht : (tm.runFrom (tm.initCfg input) t).workTapePos i ∈ Finset.Icc L R := by
    rw [← hLR, MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
    exact ⟨t, le_rfl, rfl⟩
  rw [Finset.mem_Icc] at h0 ht
  have : |(tm.runFrom (tm.initCfg input) t).workTapePos i| ≤ R - L := by
    rw [abs_le]; constructor <;> omega
  omega

end Proof.TM
