import Proof.Machine

/-!
# Properties of the run of a decider

The run of a machine from the initial configuration: positions of the work heads are bounded by
the space bound, the output only grows, and a halting time exists.
-/

open Turing

namespace Proof

variable {k : ℕ} {St : Type} {x : List Bool} (tm : MultiTapeTM k Bool St)

/-- The configuration after `t` steps. -/
noncomputable def runC (x : List Bool) (t : ℕ) : Cfg k Bool St x := tm.runFrom (tm.initCfg x) t

lemma runC_succ (t : ℕ) : runC tm x (t + 1) = tm.step (runC tm x t) := by
  simp only [runC, MultiTapeTM.runFrom, Function.iterate_succ_apply']

lemma runC_zero : runC tm x 0 = Cfg.init tm.q₀ x := rfl

lemma pos_step (C : Cfg k Bool St x) (j : Fin k) :
    |(tm.step C).workTapePos j - C.workTapePos j| ≤ 1 := by
  rcases hq : C.state with _ | q
  · rw [MultiTapeTM.step_of_halt hq]; simp
  · rw [MultiTapeTM.step_of_state hq]; exact workTapePos_apply_le _ _ _

/-- Every position between the origin and the current position has been visited. -/
lemma visited (j : Fin k) (t : ℕ) (z : ℤ)
    (hz : min 0 ((runC tm x t).workTapePos j) ≤ z ∧ z ≤ max 0 ((runC tm x t).workTapePos j)) :
    ∃ n ≤ t, (runC tm x n).workTapePos j = z := by
  induction t generalizing z with
  | zero =>
    have : (runC tm x 0).workTapePos j = 0 := rfl
    rw [this] at hz
    exact ⟨0, le_rfl, by rw [this]; simp at hz; omega⟩
  | succ t ih =>
    have hs := pos_step tm (runC tm x t) j
    rw [← runC_succ] at hs
    rw [abs_le] at hs
    by_cases h : min 0 ((runC tm x t).workTapePos j) ≤ z ∧ z ≤ max 0 ((runC tm x t).workTapePos j)
    · obtain ⟨n, hn, he⟩ := ih z h
      exact ⟨n, by omega, he⟩
    · refine ⟨t + 1, le_rfl, ?_⟩
      simp only [min_le_iff, le_max_iff] at h hz
      omega

/-- The work heads stay within the space bound. -/
lemma abs_pos_lt {s : ℕ} (hs : tm.RunsInSpace x s) (t : ℕ) (j : Fin k) :
    |(runC tm x t).workTapePos j| < s := by
  classical
  let P := MultiTapeNTM.ComputationPath.ofDeterministic tm x t
  have hP := hs P
  have hle : MultiTapeNTM.RunPath.spaceUsedByTape P.toRunPath j ≤ P.space :=
    Finset.single_le_sum (f := fun i => MultiTapeNTM.RunPath.spaceUsedByTape P.toRunPath i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  set z := (runC tm x t).workTapePos j
  have hsub : Finset.Icc (min 0 z) (max 0 z) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead P.toRunPath j := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    obtain ⟨n, hn, he⟩ := visited tm j t y hy
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    exact ⟨_, ⟨⟨n, by simp [P, MultiTapeNTM.ComputationPath.ofDeterministic,
      MultiTapeNTM.RunPath.ofDeterministic]; omega⟩, rfl⟩, he⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have : MultiTapeNTM.RunPath.spaceUsedByTape P.toRunPath j = (MultiTapeNTM.RunPath.visitedByTapeHead P.toRunPath j).card := rfl
  have hP' : P.space = MultiTapeNTM.RunPath.space P.toRunPath := rfl
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; simp [h] at hcard; omega
  · rw [abs_of_nonpos h]; simp [h] at hcard; omega

/-- The output only grows. -/
lemma output_succ (t : ℕ) : ∃ l, (runC tm x (t + 1)).output = (runC tm x t).output ++ l := by
  rw [runC_succ]
  rcases hq : (runC tm x t).state with _ | q
  · rw [MultiTapeTM.step_of_halt hq]; exact ⟨[], by simp⟩
  · rw [MultiTapeTM.step_of_state hq]; exact ⟨_, rfl⟩

lemma output_prefix {t t' : ℕ} (h : t ≤ t') : (runC tm x t).output <+: (runC tm x t').output := by
  induction t' with
  | zero => rw [show t = 0 by omega]
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h1 | h1
    · obtain ⟨l, hl⟩ := output_succ tm (x := x) t'
      rw [hl]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · rw [show t = t' + 1 by omega]

/-- Halting is permanent. -/
lemma runC_halted {t t' : ℕ} (h : t ≤ t') (ht : (runC tm x t).state = none) :
    runC tm x t' = runC tm x t :=
  MultiTapeTM.runFrom_eq_of_halt tm _ h ht

end Proof
