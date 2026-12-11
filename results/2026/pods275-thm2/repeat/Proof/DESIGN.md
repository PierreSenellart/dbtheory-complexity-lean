# Design of the proof of `MainStatement`

`MainStatement = coRE.Hard (wellFormed ⊓ problem)`. The paper reduces from Hilbert's 10th
problem (Fact 37), which is in neither the library nor Mathlib. We reduce instead from FINSAT
(RE-hard in the library: `finsat_hard_of_sigmaSONewDefinable`) to the *complement*
`(wellFormed ⊓ problem)ᶜ`. We keep the paper's Theorem 2 gadget (Good, Planet(♂), relativisation
`x ↠ φ`, CQ-isation with an alien R-clique), and replace "polynomials over valuations" by
"polynomials over hom-counts of CQs in an arbitrary structure D'".

## Layers
1. `Proof/Count.lean`: abstract atoms `AAtom W` over a variable type `W`, `cnt D S` = number of
   `f : W → D.Dom` satisfying all atoms; `setEval_conc` links it to `Spec.setEval`.
2. `Proof/Gadget.lean`: the paper's Theorem 2 argument, abstractly:
   `(∀ D nontrivial, Σ_k cnt D (small k) ≤ cnt D big) ↔ (∀ D', Σ_k cnt D' (Ms k) ≤ 1 + Σ_i cnt D' (Mb i))`.
   R and V are padded to arity `k+1`: `R(u, w, …, w)`.
3. `Proof/Compile.lean`: FINSAT instance A (well-formed) ↦ polynomial over CQ counts.
   Relations of D': `U` (arity n, pattern U(x,…,x)), `T g` (arity n), `Sel κ` (arity n+1),
   `R s` (arity n), with n = |A| (slots = elements of A in order).
   Clause instance κ = (kind, g, a, b). Every monomial carries a factor `U(z0)` (A-factor).
   Ps = 1 + [WF]·A + Σ N, Pb = Σ P, where for each constraint P ≥ N automatically.
   Ps > 1 + Pb  ⟺  A ≥ 1 ∧ WF ∧ every constraint tight  ⟺  finite model exists.
4. `Proof/Interp.lean`: the FO interpretation (generic over a "monomial system"), binary names
   `2^rank(position)`, positions: slots (one per element of A), extra, then name positions.
5. `Proof.lean`: glue (complement of reductions, cofinal hardness).

## Progress (all compiled, no sorry)
- Count.lean: `setEval_conc`, `cnt`.
- Gadget.lean: `gadget` (paper's Thm 2 argument), with `smallA`, `bigA`, `GadgetHyp`.
- Sys.lean: monomial system data (`MT`, `AK`, `RK`, `Sym`, `mex`, `aex`, `asym`, `aarg`, `aext`, `mkAtom`, `mono`).
- Defin.lean: `Defin` (uniform FO(≤) definability) and closure lemmas.
- Occ/Mono/Sem/Counts/Constraint/Node/Compile/Sound/Complete/CompileMain:
  `compile : FinSatOn A ↔ ∃ D, 1 + Σ_{BIdx} cntO D (mono ..) < Σ_{SIdx} cntO D (mono ..)`.

## FO layer (done)
- Glue.lean: `glue` (gadget + compile, with injective namings).
- Out/OutStr/OutWF/ReadGen/OutRead/OutNames/OutAtoms/OutAtoms2/OutHolds: the semantic output
  structure `Out A` (tagged 10-tuples), `out_wf : Spec.WF (Out A)`,
  `holds_out_iff : Spec.Holds (Out A) ↔ ¬ FinSatOn A`.
- DefAtoms/OutFO/DefDom/DefRel: first-order definability of the domain and of every relation.
- Interp/Main: `interp`, `isoOut : interp.MapRel A ≃[Spec.L] Out A`,
  `finsatRed : FINSAT ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)ᶜ`; `Proof.lean` concludes by complementing
  and composing with `finsat_hard_of_sigmaSONewDefinable`.
