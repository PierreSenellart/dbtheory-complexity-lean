import Spec
import Proof.Final
import DescriptiveComplexity.Problems.Wide.CorridorHard
import DescriptiveComplexity.Exponential.Inclusions

/-!
# Theorem 6.2: the minimization problem for CRPQs is ExpSpace-hard

Every problem `Q` of EXPSPACE reduces to the minimization problem: its complement is in
EXPSPACE, hence reduces to tiling a wide corridor (`wideCorridor_EXPSPACE_hard`); so `Q`
reduces to the complement of the wide corridor, which reduces to the minimization problem
(`Rd.red`, the reduction of the paper's Theorem 6.2 composed with the variation of
Figueira's Lemma 8 of Proposition 6.1).
-/

open DescriptiveComplexity FirstOrder Language

theorem main : MainStatement := by
  unfold MainStatement
  apply EXPSPACE_hard_of_sopfpDefinable
  intro L'' _ Q hQ
  have hQc : Qᶜ ∈ EXPSPACE := (mem_EXPSPACE_compl_iff Q).mpr hQ
  obtain ⟨f⟩ := (cofinalHard_iff (fun {L₀} [_] P => SOPFPDefinable (L := L₀) P) WideCorridor).mp
    wideCorridor_EXPSPACE_hard Qᶜ hQc
  exact ⟨((Rd.relCompl f).congrSource (fun A _ _ => not_not)).trans Rd.red⟩
