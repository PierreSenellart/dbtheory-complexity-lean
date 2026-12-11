import Spec
import Proof.Positive
import Proof.Negative
import Proof.Computable

/-!
# Theorem 33: all-E-graph termination of EqSat is undecidable

Following Appendix D.2 of the paper, Post's correspondence problem reduces to the question.
A PCP instance `P` (over `Bool`) is sent to the term rewriting system `R_PCP ∪ R_goal ∪ R_st`
of the paper (`Proof.rulesOf`); the empty instance, which has no solution, is sent to an
ill-formed instance.

* If `P` has a solution, EqSat terminates on every E-graph (`Proof.positive`): either no rule
  matches and the E-graph is already saturated, or some `k`/`r`/`goal`-term is present,
  `R_st` adds `k(ε, ε)`, the PCP rules then derive `goal`, and `R_goal` collapses everything
  into one class.
* If `P` has no solution, EqSat does not terminate on the E-graph of `k(ε, ε)`
  (`Proof.negative`): the iterates stay within an explicit invariant PCR, whose number of
  nodes grows at most linearly, while the iterates contain configurations of every size.
-/

open Problem Cslib.PostCorrespondence Proof

theorem isYes_inst_iff (P : List Dom) : IsYes (inst P) ↔ Solvable P := by
  by_cases hP : P = []
  · subst hP
    simp only [inst, ite_true]
    constructor
    · rintro ⟨hwf, -⟩
      have := (hwf ⟨.var 0, .var 1⟩ (by simp [badInst])).2.2 1 Pat.Occurs.var
      rw [Pat.occurs_var_iff] at this
      omega
    · rintro ⟨ds, hne, hmem, -⟩
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
      exact absurd (hmem d (by simp)) (by simp)
  · simp only [inst, hP, ite_false]
    constructor
    · intro h
      by_contra hsol
      exact negative hP hsol (h.2 G0 (G0_isEGraph _))
    · intro hsol
      exact ⟨rulesOf_wf P, positive hsol⟩

theorem main : MainStatement := by
  intro h
  let _ := Spec.primcodable
  apply not_computablePred_solvable_bool
  refine ComputablePred.computable_of_manyOneReducible ⟨inst, computable_inst, ?_⟩ h
  intro P
  exact (isYes_inst_iff P).symm
