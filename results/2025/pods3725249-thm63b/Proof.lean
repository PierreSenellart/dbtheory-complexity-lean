import Spec
import Proof.Iso

/-!
# Theorem 6.3, second sentence: `eval-#^fms_ACQ` is `#P`-hard

The reduction is from #Directed Hamilton Circuit (`DescriptiveComplexity.SharpDirHamCircuit`,
parsimoniously `#P`-hard in the library), not from #PerfMatch as in the paper. A digraph
`G` with `n` vertices is sent to the instance `(q, n, D)`, where `q` is the path query
`E(y₀, y₁) ∧ ⋯ ∧ E(y_{n-1}, y_n)` (an acyclic CQ with self-joins and no constants),
and `D` holds the arcs of `G`. The minimal supports of `q` in `D` with exactly `n`
facts are the arc sets of the Hamilton circuits of `G` (`ProofHam.count_eq`), so the
reduction is parsimonious.
-/

open FirstOrder Language DescriptiveComplexity ProofHam

/-- The relativized ordered parsimonious reduction of #Directed Hamilton Circuit to
`eval-#^fms_ACQ`. -/
noncomputable def sharpDirHamCircuit_rel_ordered_parsimonious_fms :
    SharpDirHamCircuit ≤ʳᵖ[≤] Spec.problem.restrict Spec.wfSentence where
  Tag := T
  dim := 2
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨.at, ![a, a], (realize_domF .at ![a, a]).2 rfl⟩
  correct A _ _ _ _ := by
    let := Fintype.ofFinite A
    rw [← count_inst A, Spec.faithful (inst A)]
    exact ((Spec.problem.restrict Spec.wfSentence).iso_invariant (isoEnc A)).symm

theorem main : MainStatement :=
  oneCallHard_sharpP_of_parsimoniousHard
    (SharpP.parsimoniousHard_of_relOrderedParsimonious
      sharpDirHamCircuit_rel_ordered_parsimonious_fms sharpDirHamCircuit_sharpP_parsimoniousHard)
