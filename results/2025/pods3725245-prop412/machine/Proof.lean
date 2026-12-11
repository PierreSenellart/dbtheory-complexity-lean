import Spec
import Proof.Main

/-!
# Proposition 4.12 (4.13 in the full version): `Res_set(axb|cxd)` is NP-hard

Following the paper, we reduce from vertex cover: every edge of the input graph is replaced by a
copy of the hardness gadget of Figure 4a of the full version (`Proof.gadget`), whose hypergraph of
matches condenses to an odd path of length 9 (`Proof.P`, `Proof.M`, `Proof.walk_hits`), so that the
encoding has resilience `≤ k + 4 m` iff the graph has a vertex cover of size `≤ k`
(`Proof.forward`, `Proof.backward`). The reduction is polynomial-time (`Proof.reduce_polyTime`).
-/

theorem main : MainStatement :=
  Cslib.Complexity.VertexCover_npHard.trans
    ⟨Proof.reduce, Proof.reduce_polyTime, Proof.reduce_correct⟩
