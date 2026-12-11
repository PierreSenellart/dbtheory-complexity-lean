import Proof.Sim2
import CslibFrontier.Computability.WordRAM.OfTuring.Space

/-!
# Correctness of the reduction for a space-bounded decider
-/

namespace Red

open Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable {tm : MultiTapeTM k Bool St} {x : List Bool}

/-- The query built from a machine and an input. -/
noncomputable def redM (tm : MultiTapeTM k Bool St) (N : ℕ) (x : List Bool) : Problem.BoolCRPQ :=
  redQ (tmRules tm) N (exL tm x) (gB tm x) (gH tm x)

theorem halted_eq {t1 t2 : ℕ} (h1 : (cfgAt tm x t1).state = none)
    (h2 : (cfgAt tm x t2).state = none) : cfgAt tm x t1 = cfgAt tm x t2 := by
  rcases le_total t1 t2 with h | h
  · exact (MultiTapeTM.runFrom_eq_of_halt tm _ h h1).symm
  · exact MultiTapeTM.runFrom_eq_of_halt tm _ h h2

/-- **Correctness**: for a machine computing `b` on `x` within space `S`, and parameters large
enough, the query is a yes-instance iff `b = true`. -/
theorem isYes_redM_iff {N S : ℕ} {b : Bool} {T : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace x [b] T S)
    (hN : 2 ≤ N) (hx : x.length + 3 ≤ 2 ^ (N - 1)) (hS2 : S + 2 ≤ 2 ^ (N - 1)) :
    Problem.IsYes 8 (redM tm N x) ↔ b = true := by
  have hgood : Good tm x N S := ⟨hN, hx, hS2, fun t i =>
    MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hcomp.2.2 t i⟩
  obtain ⟨u, hu1, hu2⟩ := hcomp.1
  rw [redM, isYes_redQ_iff hN (exL_ne_nil tm x) (by rw [length_exL]; exact hx)]
  constructor
  · intro hno
    by_contra hb
    have hb' : b = false := by simpa using hb
    subst hb'
    apply hno
    have hex : ∃ t, (cfgAt tm x t).state = none := ⟨u, hu1⟩
    classical
    refine ⟨Nat.find hex, _, run_complete hgood (Nat.find_spec hex)
      (fun t ht => Nat.find_min hex ht) ?_⟩
    rw [halted_eq (Nat.find_spec hex) hu1]
    exact hu2
  · rintro rfl ⟨T', R, hrun⟩
    obtain ⟨h1, h2⟩ := run_sound hgood hrun
    rw [halted_eq h1 hu1] at h2
    change (MultiTapeTM.runFrom (tm.initCfg x) u).output.head? = some false at h2
    rw [hu2] at h2
    simp at h2

end Red
