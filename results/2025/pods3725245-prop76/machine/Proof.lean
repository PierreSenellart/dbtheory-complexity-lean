import Spec
import Proof.Correct

/-!
# Proof of Proposition 7.6: `RES_set(ab|bc|ca)` is NP-hard

Following the paper (Proposition 7.6, via Proposition 4.11), we reduce from minimum vertex
cover (the library's `Cslib.Complexity.VertexCover`). Each edge of the input graph is replaced by
a copy of the pre-gadget of Figure 13, glued to endpoint facts `s_u →ᵃ t_u` of its endpoints.
In each completed copy, the graph of matches of `ab|bc|ca` is an odd path with 7 edges
(`Proof.match_cases`), so the resilience of the encoding is the vertex cover number plus `3m`
(`Proof.resSet_gdb_le_iff`, which is Proposition 4.2 of the paper specialised to this gadget).
The construction is computed in polynomial time, directly in the canonical order of the
encoding of the output (`Proof.reduce_polyTime`).
-/

open Cslib.Complexity

theorem main : MainStatement :=
  VertexCover_npHard.trans ⟨Proof.reduce, Proof.reduce_polyTime, Proof.reduce_correct⟩
