import Spec
import Proof.Main

/-!
# Theorem 2: bag containment of a Boolean UCQ in a Boolean CQ over non-trivial structures is
co-RE-hard

The paper reduces from (a variant of) Hilbert's tenth problem, which is not available here. We
reduce instead from FINSAT (Trakhtenbrot's theorem, RE-complete in the library) to the
complement of the problem: the encoded sentence is compiled into a polynomial inequality over
hom-counts of CQs (`Proof.compile`), and the inequality into a pair `(Φ_s, φ_b)` by the paper's
Theorem 2 gadget (`Proof.gadget`: `Good ∧ Planet(♂)`, relativisation `x ↠ φ`, CQ-isation with an
alien `R`-clique, marsification). See `Proof/DESIGN.md`.
-/

open DescriptiveComplexity FirstOrder Proof

theorem main : MainStatement := by
  unfold MainStatement
  refine (cofinalHard_iff _ _).mpr ?_
  intro L'' _ Q hQ
  obtain ⟨g⟩ := finsat_hard_of_sigmaSONewDefinable Qᶜ hQ
  have h := relCompl (g.trans finsatRed)
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at h
  exact ⟨h⟩
