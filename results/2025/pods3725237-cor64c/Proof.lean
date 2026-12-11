import Spec
import Proof.Key

/-!
# Corollary 6.4 (3): CRPQ and UCRPQ minimization over SREs are Π^p_2-hard

The proof is a relativized ordered first-order reduction from `QBFPi 2`
(`∀ X ∃ Y φ` with `φ` in CNF, Π^p_2-complete in the library).

* `Proof.General`: the semantic core, following Lemma 6.3 and Lemma E.17 of
  the paper. For a Boolean query `γ = δ₁ ∧ γ₂` whose `δ₁` part has a marker
  self-loop on every variable and atoms labelled by single disjunctions of
  letters without parallel overlaps, `γ` is equivalent to a (U)CRPQ whose
  disjuncts have at most `|atoms(δ₁)|` atoms iff `δ₁ ⊆ γ₂`.
* `Proof.Frame*`, `Proof.Pres`: a generic first-order interpretation building,
  from a description by kinds (`PF.Gadget`), a well-formed `crpqMin`
  structure, and the computation of the instance `Spec.parse` reads from it.
* `Proof.Gadget*`, `Proof.Key*`: the gadget for `∀ X ∃ Y φ` (here `δ₁` encodes
  the expansions as the choices of the universal variables, `γ₂` the
  clauses), and the proof that `δ₁ ⊆ γ₂` iff the formula is true.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem PF PF.Gadget PQ

theorem main : MainStatement := by
  intro q
  let red : QBFPi 2 ≤ʳᶠᵒ[≤] (wellFormed q ⊓ problem q) :=
    { Tag := Tag VK AK LK
      dim := 3
      toRelInterpretation := G.interp
      dom_nonempty := fun A _ _ _ _ => ⟨.disj, fun _ => m0 A, dom_disj (G := G)⟩
      correct := fun A _ _ _ _ => (key A).trans (yes_iff good q).symm }
  exact @ComplexityClass.hard_of_relOrderedReduction (PiP 2) (Language.qbf 2) (Spec.L q) _ _
    (QBFPi 2) _ red (QBFPi_complete 1).hard
