import Spec
import Proof.Correct

/-!
# Theorem 6.2: non-zeroness of FNNs in `K(1, 1)` is NP-hard

The paper reduces from 3-SAT: it reads the binary digits of the input with a
network `N^split`, simulates the formula by min/max gadgets, and uses a
gap argument (Claim 2) so that a final `ReLU(2 · _ - 1)` vanishes everywhere on
unsatisfiable formulas.

Here the reduction is a relativized ordered first-order interpretation
(`FNNRed.interp`, see `Proof/Interp.lean`), from Max Cut, which the library
proves NP-hard. It keeps the paper's bit extraction (the nodes `P v`, `Q v`
compute `lsig` of the remainder, with place values `2^{rank v}` written in
binary on the bit positions, which are the elements of the input in their
order) and the final `ReLU` cut at a threshold. The cut gadget
`ReLU(f_a - f_b)` is convex in the extracted values, so the gap argument becomes
a rounding to a vertex of the cube (`FNNRed.round`): on every input, the output
is `ReLU(1 + Φ f - k)` with `Φ f` at most the size of some cut, and it is non-zero
on the input encoding a cut of size at least `k`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FNNRed

/-- The reduction from Max Cut to non-zeroness of well-formed FNNs. -/
noncomputable def red : MaxCut ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.pos, fun _ => Classical.arbitrary A, (dom_iff _ _).mpr rfl⟩
  correct := fun A _ _ _ _ => by
    have := Fintype.ofFinite A
    change HasLargeCut A ↔ (M A ⊨ Spec.wfSentence) ∧ Spec.Holds (M A)
    rw [Spec.realize_wfSentence]
    constructor
    · rintro ⟨-, S, hS⟩
      exact ⟨wfProp, acyclic, yes_dir S hS⟩
    · rintro ⟨-, -, hc⟩
      exact ⟨inferInstance, no_dir hc⟩

end FNNRed

theorem main : MainStatement :=
  NP.hard_of_relOrderedReduction FNNRed.red maxCut_NP_hard
