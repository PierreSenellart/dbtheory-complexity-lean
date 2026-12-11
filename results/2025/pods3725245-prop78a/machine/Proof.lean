import Spec
import Proof.Main

/-!
# Proof of Proposition 7.8 (first language): `RES_set(abcd|be|ef)` is NP-hard

Following the paper (Proposition 7.12 of the full version, via Proposition 4.11), we reduce from
minimum vertex cover using the gadget of Figure 15. Every vertex `p` of the input graph gives a
fact `s_p --a--> t_p`, and every (declared, non-loop) edge `(u, v)` gives a copy of the
pre-gadget with in-element `t_u` and out-element `t_v` (module `Proof.Defs`). The condensed
hypergraph of matches of a gadget copy is an odd path with 7 edges, so the resilience is the
vertex cover number plus `3m`. We prove the two resulting inequalities directly, without the
general condensation framework:

* `Red.yes_of_cover` (`Proof.Cover`): a cover `C` gives a contingency set of `|C| + 3m` facts.
  This is the "only if" part of Proposition 4.2 transported through the gadgets.
* `Red.cover_of_cont` (`Proof.Count`): a contingency set of `k + 3m` facts gives a cover with
  `k` vertices. Each gadget contains three pairwise disjoint matches avoiding the vertex facts,
  and four if neither endpoint's vertex fact is removed. This is the "if" part of
  Proposition 4.2.

The facts are produced already sorted in the order used by `Spec.enc` (`Proof.Sorted`), and the
production is polynomial-time (`Proof.PolyTime`).
-/

theorem main : MainStatement :=
  Cslib.Complexity.VertexCover_npHard.trans ⟨Red.red, Red.pt_red, Red.red_mem_iff⟩
