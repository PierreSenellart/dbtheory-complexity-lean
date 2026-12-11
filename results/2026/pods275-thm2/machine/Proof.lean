import Spec
import Proof.Reduction
import Proof.Computable
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Theorem 2: containment of a Boolean UCQ in a Boolean CQ over non-trivial structures is
undecidable

The paper derives Theorem 2 from a version of Hilbert's tenth problem (Fact 37) by CQ-izing the
UCQ representation of a polynomial (Section 9). The library has no form of Hilbert's tenth
problem, so we keep the construction of Section 9 (relativization to Mars, `Good`, CQ-ization,
marsification; `Proof/Section9.lean`) but feed it with a different source of undecidability:
Trakhtenbrot's theorem (`Cslib.Logic.FO.RawFormula.not_computablePred_finSat`).

For a raw sentence `ψ`, `Red.T ψ = (Φ_s, φ_b)` where
`Φ_s = ⋁_k Good ∧ Planet(♂) ∧ (♂ ↠ σ_k)` and `φ_b = cq(⋁_m β_m)`, the source UCQs `⋁ σ_k`
(`srcSmall`) and `⋁ β_m` (`srcBig`) counting, by inclusion–exclusion, the violations of a
Tseitin/Skolem normal form of `ψ` (`Proof/Defs.lean`, `Proof/Pieces.lean`). Then
`ψ` is finitely satisfiable iff `T ψ` is a no-instance (`Red.reduction`), and `T` is
primitive recursive (`Red.computable_T`).
-/

open Cslib.Logic.FO

theorem main : MainStatement := by
  intro h
  apply RawFormula.not_computablePred_finSat
  let _ := Spec.primcodable
  have h1 : ComputablePred fun ψ : RawFormula => Problem.IsYes (Red.T ψ) :=
    ComputablePred.comp h Red.computable_T
  exact h1.not.of_eq fun ψ => (Red.reduction ψ).symm
