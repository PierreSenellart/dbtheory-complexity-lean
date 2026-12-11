import Proof.QBFMachine

/-!
# The reduction from `TQBFCNF`, semantically
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-- Every variable of the clauses is quantified. -/
def closedB (x : List (ℕ × ℕ) × CNF ℕ) : Bool :=
  x.2.all fun c => c.all fun l => x.1.any fun p => p.1 == l.1 || p.2 == l.1

theorem closedB_iff (x : List (ℕ × ℕ) × CNF ℕ) :
    closedB x = true ↔ ∀ c ∈ x.2, ∀ l ∈ c, l.1 ∈ QBF.roundVars x.1 := by
  have h : ∀ u, (x.1.any fun p => p.1 == u || p.2 == u) = true ↔ u ∈ QBF.roundVars x.1 := by
    intro u
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, QBF.roundVars, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨p, hp, h | h⟩ <;> exact ⟨p, hp, by tauto⟩
    · rintro ⟨p, hp, h | h⟩ <;> exact ⟨p, hp, by tauto⟩
  simp only [closedB, List.all_eq_true, h]

/-- A yes-instance: no transitions. -/
def trivInst : Instance := ⟨1, 0, 0, [], 0, ∅⟩

theorem trivInst_isYes : IsYes trivInst := by
  refine ⟨⟨by simp [trivInst], by simp [trivInst], by simp [trivInst]⟩, ?_⟩
  intro S _ i j p p' ν ν' τ τ' hr
  obtain ⟨_, hij, _, _, _, h⟩ := hr
  exact absurd (h i le_rfl hij).1 (by simp [trivInst])

/-- The reduction. -/
def red (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  if closedB x then (machine x.1 x.2).toInstance else trivInst

theorem red_correct (x : List (ℕ × ℕ) × CNF ℕ) : x ∈ TQBFCNF ↔ ¬ IsYes (red x) := by
  rw [TQBFCNF, Set.mem_setOf_eq, mem_TQBF, QBF.closed_rounds_ofCNF_iff]
  unfold red
  split_ifs with h
  · have hcl := (closedB_iff x).mp h
    have hwf := Sweep.wellFormed (machine_wf (ps := x.1) (ψ := x.2))
    rw [IsYes, not_and, ← accepts_iff hcl, ← Sweep.reaches_iff_accepts machine_wf,
      ← Sweep.not_sync_iff]
    exact ⟨fun h' _ => h'.2, fun h' => ⟨hcl, h' hwf⟩⟩
  · have hcl : ¬ ∀ c ∈ x.2, ∀ l ∈ c, l.1 ∈ QBF.roundVars x.1 := by
      rw [← closedB_iff]; simpa using h
    simp only [hcl, false_and, false_iff, not_not]
    exact trivInst_isYes

end Hard
