import Spec
import Proof.Final

/-!
# Theorem 6.1: `CQEval[Σ, V, Q]` is NP-hard for `V_elem`, `V_pos`, `V^w_elem`, `V^w_pos`, `V_{Q,D}`

All five cases use the same schema (`R` of arity 3, `U` of arity 1), the same query
`Q(x, y, z) ← R(x, y, z), U(x), U(y), U(z)` and the same database construction, a reduction
from `ThreeSATThree` (3SAT with at most three occurrences per variable) in the style of the
paper's reduction from Independent Set on 3-regular graphs (see `Proof/Defs.lean`). The
weighted cases use the weight `1` everywhere, as in the paper. For `m` clauses, `k = m` and the
threshold is `3m` (`4m` for `V_{Q,D}`): the largest possible value, reached exactly when the
selected answers are `m` pairwise non-conflicting literal occurrences, that is, one true
literal per clause under some assignment.
-/

open Cslib.Complexity Cslib.Logic.PL Thm61

theorem main : MainStatement := by
  intro c
  cases c
  · refine ⟨param .elem, rfl, ThreeSATThree_npHard.trans ⟨red 3, pt_red 3, fun φ => ?_⟩⟩
    exact red_iff .elem 3 Problem.ballElem (fun _ _ _ => rfl)
      (fun _ h3 _ ho => card_elem h3 ho) (fun _ h3 _ ho _ ho' hne => disj_elem h3 ho ho' hne) φ
  · refine ⟨param .pos, rfl, ThreeSATThree_npHard.trans ⟨red 3, pt_red 3, fun φ => ?_⟩⟩
    exact red_iff .pos 3 Problem.ballPos (fun _ _ _ => rfl)
      (fun _ _ _ ho => card_pos ho) (fun _ h3 _ ho _ ho' hne => disj_pos h3 ho ho' hne) φ
  · refine ⟨param (.elemW fun _ => 1), rfl,
      ThreeSATThree_npHard.trans ⟨red 3, pt_red 3, fun φ => ?_⟩⟩
    exact red_iff _ 3 Problem.ballElem (fun _ _ _ => by simp [Problem.diversity])
      (fun _ h3 _ ho => card_elem h3 ho) (fun _ h3 _ ho _ ho' hne => disj_elem h3 ho ho' hne) φ
  · refine ⟨param (.posW fun _ => 1), rfl,
      ThreeSATThree_npHard.trans ⟨red 3, pt_red 3, fun φ => ?_⟩⟩
    exact red_iff _ 3 Problem.ballPos (fun _ _ _ => by simp [Problem.diversity])
      (fun _ _ _ ho => card_pos ho) (fun _ h3 _ ho _ ho' hne => disj_pos h3 ho ho' hne) φ
  · refine ⟨param .provenance, rfl, ThreeSATThree_npHard.trans ⟨red 4, pt_red 4, fun φ => ?_⟩⟩
    refine red_iff .provenance 4 provBall (fun φ S hS => ?_)
      (fun _ h3 _ ho => card_prov h3 ho) (fun _ h3 _ ho _ ho' hne => disj_prov h3 ho ho' hne) φ
    simp only [Problem.diversity]
    have : (⋃ a ∈ (S : Set (List ℕ)), Problem.ballProv query (facts φ).toFinset a) =
        ↑(S.biUnion provBall) := by
      rw [Finset.coe_biUnion]
      exact Set.iUnion₂_congr fun a ha => ballProv_eq (hS ha)
    rw [this, Set.ncard_coe_finset]
