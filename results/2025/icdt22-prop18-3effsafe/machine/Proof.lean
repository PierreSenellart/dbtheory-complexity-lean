import Spec
import Proof.Primrec
import Proof.Main

/-!
# Proposition 18.3 (effective safety): undecidability

Following the paper's proof sketch, we reduce from the undecidability of emptiness of RA
expressions without external predicates (made explicit here as a reduction from finite
satisfiability of first-order sentences, Trakhtenbrot's theorem, which the library provides as
`Cslib.Logic.FO.RawFormula.not_computablePred_finSat`). For a formula `φ` the instance
`RAProof.inst φ` is the expression `L₀ × F_φ`, where `L₀` is an external predicate (with only
the trivial access pattern) and `F_φ = RAProof.tr (varBound φ + 1) φ` is an RA expression
without external predicates that is nonempty on some database iff `φ` is finitely satisfiable.

* If `F_φ` is empty on every database, so is `L₀ × F_φ`, and the algorithm that returns `∅`
  without any oracle call witnesses effective safety.
* If `F_φ(D) ∋ t` for some database `D`, then under the interpretation `λ(L₀) = V¹` the set
  `⟦L₀ × F_φ⟧(λ, D) ⊇ {(a) ++ t | a ∈ V}` is infinite, so it has no finite overapproximation.

So `IsYes (inst φ) ↔ ¬ FinSat φ` (`RAProof.isYes_inst_iff`), and `inst` is primitive recursive
(`RAProof.primrec_inst`), so a decision procedure for `IsYes` would decide `FinSat`.
-/

open Cslib.Logic.FO RawFormula

theorem main : MainStatement := by
  intro h
  apply not_computablePred_finSat
  have h2 : ComputablePred fun φ : RawFormula => Problem.IsYes (RAProof.inst φ) :=
    @ComputablePred.comp _ _ _ Spec.primcodable _ _ h RAProof.primrec_inst.to_comp
  have h3 : ComputablePred fun φ : RawFormula => ¬FinSat φ :=
    h2.of_eq RAProof.isYes_inst_iff
  exact h3.not.of_eq fun φ => not_not
