import Spec
import Proof.NP
import Proof.Reduction

/-!
# Proof of Theorem 4, item 1 (`s = 1`)

* Membership in NP (`PT.mem_NP`): the witness is the set `Γ`, each transformation written as the
  preorder token lists of its body and head (variables renamed to small numbers), together with,
  for each example pair that is not already equal, the transformation used, the context of the
  rewritten subtree (as the token lists before and after it), and the valuation. The verifier
  checks that the token lists are serializations of tree patterns, that `|Γ| ≤ r`, and that the
  instantiated body and head, put into the context, give the two trees (`PT.check`).
* NP-hardness: the reduction from VertexCover of Proposition 5 of the paper (`PT.red`), with a
  star in place of the full binary tree (the binary-tree shape is only needed for the stronger
  statement about binary trees): one pair per edge `(u, v)` between distinct declared vertices,
  the source a root labelled `0` with one leaf per vertex, labelled `u + 1` at `u` and `v` and
  `0` elsewhere, the target a single node labelled `u + 1`. Correctness is `PT.red_correct`; the
  key step `PT.key` extracts from each transformation one vertex covering every edge it
  explains.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ⟨PT.mem_NP, VertexCover_npHard.trans ⟨PT.red, PT.red_pt, fun x => PT.red_correct x⟩⟩
