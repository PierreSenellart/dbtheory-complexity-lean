import Spec
import Proof.Gadget
import Proof.Reduction
import Proof.PolyTime

/-!
# Proof of Proposition 4.1: `RES_set(aa)` is NP-hard

Following the paper, we reduce from minimum vertex cover (`Cslib.Complexity.VertexCover`, proved
NP-hard in the library): the graph `G` is oriented as its edges are listed, the database `Ξ` is
built from one fact `s_u → t_u` per vertex and the four-fact gadget `D_e` per edge
(`Gadget.db`), and `G` has a vertex cover of size at most `k` iff `RES_set(aa, Ξ) ≤ k + 2m`,
since the graph of `aa`-matches of `Ξ` is the 5-subdivision of `G` (`Gadget.pair`,
`Gadget.dir1`, `Gadget.dir2`, i.e. Proposition 4.2 with `ℓ = 5`).
-/

open Cslib.Complexity

theorem main : MainStatement :=
  VertexCover_npHard.trans ⟨Red.reduce, Red.reduce_polyTime, Red.reduce_correct⟩
