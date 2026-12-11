import Spec
import Proof.Cases
import Proof.Reduction
import Proof.Membership

/-!
# Theorem 6.1: `RES_set(L)` is NP-complete

For a reduced finite language `L` with a word with a repeated letter:

* membership in NP is an existential second-order definition (`Proof.Membership`);
* hardness: `L` or its reversal has a hardness gadget (`Proof.Cases`, following the case
  analysis of the paper's proof, through four-legged languages and the gadgets of Figures 5–9
  and 12, realized and checked in `Proof.Realize` and `Proof.SymGadgets`); a gadget gives a
  first-order reduction from Vertex Cover (`Proof.Reduction`, Proposition 4.11 of the paper),
  and the reversal reduction (`Proof.Reverse`, Proposition 6.3) transfers hardness from `L^R`
  to `L`.
-/

open DescriptiveComplexity

theorem main : MainStatement := by
  intro q
  refine ⟨Res.mem_NP, ?_⟩
  rcases Res.exists_gadget q with hG | hG
  · obtain ⟨G⟩ := hG
    exact Res.Gadget.np_hard G
  · obtain ⟨G⟩ := hG
    exact Res.np_hard_of_rev q (Res.Gadget.np_hard G)
