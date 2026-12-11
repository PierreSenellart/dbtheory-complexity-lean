import Spec
import Proof.Final

/-!
# Proposition 18, item 3, for effective safety

Effective safety of RA expressions is co-RE-hard. Following the paper, the
proof goes through the undecidability of the emptiness of RA expressions without
external predicates: for such an expression `F`, the expression `L₀ × π_∅(F)` is
effectively safe exactly when `F` is empty on every database
(`Proof.effSafe_wrap`, the oracle argument of Proposition 18, item 1).

The emptiness problem is shown co-RE-hard by an ordered first-order reduction
from Post's correspondence problem (`Proof.red`): the instance is written as a
literal relation (constant tuples, with one-hot values for its elements), and an
RA expression, obtained by Codd's translation of a fixed first-order sentence
`Ψ`, says that a database encodes a match (`Proof.isYes_instOf`). The
interpretation draws the encoding of this instance (`Proof.iso_A`).
-/

open DescriptiveComplexity

theorem main : MainStatement := by
  unfold MainStatement
  refine (cofinalHard_iff (fun P => RE.Mem Pᶜ) _).mpr ?_
  intro L'' _ Q hQ
  obtain ⟨g⟩ := (cofinalHard_iff _ PCP).mp pcp_RE_hard Qᶜ hQ
  have h := Proof.relCompl (g.trans Proof.red)
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at h
  exact ⟨h⟩
