import Spec
import Proof.NPMembership
import Proof.Reduction

/-!
# Lemma 6.1 (second sentence): proof of `MainStatement`

* Membership in `NP` (`RawCheck.yes_mem_NP`): a violated constraint is certified by the set `V`,
  given as its characteristic vector; the verifier checks well-formedness, `V ≠ [n]`, and
  `∑_{i : X_i ⊆ V, Y_i ⊈ V} δ̂_i < 1` exactly, over a common denominator.
* Hardness (`Red.f`, `Red.f_spec`): the paper's reduction from Hitting Set, specialised to
  Vertex Cover (sets of size two). Variables are the distinct declared vertices plus `e*`;
  the constraints are `(∅, {v})` with `δ̂ = 1/(k+1)`, `(S_e, E')` with `δ̂ = 1` for every edge
  set `S_e`, and `({e*}, E')` with `δ̂ = 1`. Every image satisfies the promise, with `λ = k + 2`.
  Degenerate inputs (no proper edge, or `k` larger than the number of vertices), where the
  paper's scaling argument does not apply, are mapped to fixed instances.
-/

open Cslib.Complexity

theorem main : MainStatement := by
  refine ⟨⟨{I | Problem.IsYes I}, RawCheck.yes_mem_NP, fun _ _ => Iff.rfl⟩, fun S hS => ?_⟩
  refine VertexCover_npHard.trans ⟨Red.f, Red.f_poly, fun x => ?_⟩
  obtain ⟨hp, hiff⟩ := Red.f_spec x
  exact hiff.trans (hS _ hp).symm
