import Spec
import Proof.Defs
import Proof.PolyTime
import Proof.Correct

/-!
# Proof of Proposition 7.8 (second language): `RES_set(abcd|bef)` is NP-hard

Following the paper (Proposition 4.11 with the gadget of Figure 16), we reduce from vertex
cover: a graph `G` with `m` (declared, non-loop) listed edges is encoded as the database `Ξ`
(`Proof.db`) with one endpoint fact `s_u -a-> t_u` per vertex and one copy of the pre-gadget of
Figure 16 per edge. Each copy needs two removed facts, plus a third one unless an endpoint fact
of the edge is removed (the condensed hypergraph of matches of the gadget is an odd path of
length 5), so `G` has a vertex cover of size at most `k` iff `RES_set(abcd|bef, Ξ) ≤ k + 2 m`
(`Proof.cover_iff_isYes`). The map is computed in polynomial time under `Spec.enc`
(`Proof.target_polyTime`), which requires listing the facts sorted by `Spec.factKey`.
-/

open Problem Cslib.Complexity Proof

/-- The fixed instance `noInst` is a no-instance. -/
theorem noInst_not_isYes : ¬ IsYes noInst := by
  rintro ⟨D', -, hcard, hsat⟩
  have hD' : D' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
  subst hD'
  apply hsat
  refine ⟨[.b, .e, .f], by simp [L], 0, 1, ?_, 2, ?_, 3, ?_, trivial⟩ <;> simp [noInst]

theorem main : MainStatement := by
  refine VertexCover_npHard.trans ?_
  refine PolyTimeReducible.of_guard noInst guard_polyTime target_polyTime noInst_not_isYes ?_
  intro x
  rw [mem_VertexCover_iff_exists_card_le, cover_iff_isYes]
  simp [Proof.guard, Proof.target]
