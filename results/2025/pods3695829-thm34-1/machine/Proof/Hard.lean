import Proof.HardMachine

/-!
# Lower bound of Theorem 3.4(1)

For every class `PT`, `WhyMinimal_PT[Q⋆]` is `P`-hard under logarithmic-space reductions for the
fixed query `Q⋆ = (Σ⋆, Ans)` of `Proof.HardDatalog`. A problem `A ∈ P` is decided by a machine
`tm` in polynomial time; an instance `a` is mapped to the database of the tableau circuit of `tm`
on `enc a` (`Proof.HardTableau`), together with the empty tuple and `D' = D`. The database is in
the whyminimal-provenance of `Ans()` iff the circuit outputs true, i.e. iff `a ∈ A`
(`Problem.Hard.isYes_iff`), and the map is computable in logarithmic space
(`Problem.Hard.computableInLogSpace_inst`).

This follows the paper's proof of Lemma 4.4 (the database is made "rigid" by a chain through all
its facts, so that every proof tree has the whole database as support), applied directly to the
Datalog query evaluating circuits rather than to an abstract `P`-hard Datalog query.
-/

namespace Problem.Hard

open Turing MultiTapeTM Cslib Cslib.Complexity CircuitValue

theorem logSpaceReducible_of_mem_P (pt : Case) {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ P enc) : LogSpaceReducible enc Spec.enc A {i | IsYes (hParam pt) i} := by
  obtain ⟨f, hfpoly, hAf⟩ := hA
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hfpoly
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨fun a => inst (tabCirc tm C d (enc a)),
    (computableInLogSpace_inst tm C d).comp (computableInLogSpace_frame enc), fun a => ?_⟩
  rw [hAf a, Set.mem_setOf_eq, isYes_iff (good_tabCirc tm C d (enc a)) pt, val_out_eq,
    eval_tableau_of_computesFun tm C d htm htle]

/-- **Lower bound**: `WhyMinimal_PT[Q⋆]` is `P`-hard under logarithmic-space reductions. -/
theorem logSpaceHard (pt : Case) : LogSpaceHard @P Spec.enc {i | IsYes (hParam pt) i} :=
  fun _ _ _ hA => logSpaceReducible_of_mem_P pt hA

end Problem.Hard
