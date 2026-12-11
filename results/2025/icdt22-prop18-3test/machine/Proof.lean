import Spec
import Proof.Use
import Proof.Translate
import Proof.Reduction
import Proof.Computable

/-!
# Undecidability of testability (Proposition 18, item 3)

Following the paper: finite satisfiability of first-order sentences (equivalently, nonemptiness
of RA expressions without external predicates on some database) is undecidable (Trakhtenbrot's
theorem, `Cslib.Logic.FO.RawFormula.not_computablePred_finSat`), and `π₁(L) × F` is testable iff
`F` is empty on every database (`Proof.isYes_inst_iff`).

* `Proof.Use`: the use principle for oracle codes;
* `Proof.Translate`: the translation `tr` of formulas over one binary relation into RA
  expressions, and its correctness;
* `Proof.Reduction`: the instance `π₁(L) × tr n ψ` is testable iff `ψ` is not finitely
  satisfiable;
* `Proof.Computable`: the reduction is primitive recursive for the coding of `Spec`.
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

/-- The reduction from finite satisfiability: `φ ↦ π₁(L) × tr n ψ`, where `ψ` is the equivalent
formula over a single binary relation symbol `0`, and `n = varBound ψ + 1`. -/
def red (φ : RawFormula) : Instance :=
  inst (tr ((singleRel 0 2 φ).varBound + 1) (singleRel 0 2 φ))

theorem isYes_red (φ : RawFormula) : IsYes (red φ) ↔ ¬FinSat φ := by
  have h := isSentenceOver_singleRel (s := 0) (le_refl 2) φ
  rw [red, isYes_inst_iff (Nat.le_add_left 1 _) (Nat.le_succ _) (fun a ha => h.2 a ha),
    finSat_singleRel]

attribute [local instance] Spec.primcodable

theorem primrec_inst : Primrec inst := by
  refine Primrec.encode_iff.1 ?_
  have : Primrec fun F : Expr => Nat.pair (Encodable.encode ([2, 1] : List ℕ))
      (Nat.pair (Encodable.encode ([(2, [])] : List (ℕ × List (Finset ℕ × Finset ℕ))))
        (Encodable.encode (Expr.prod (.proj [1] (.ext 0)) F))) :=
    Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp (Primrec.const _)
      (Primrec.encode_iff.2 (primrec_prod (Primrec.const _) Primrec.id)))
  exact this.of_eq fun F => rfl

theorem primrec_red : Primrec red :=
  primrec_inst.comp (primrec_tr.comp (Primrec.succ.comp (primrec_varBound.comp
    (primrec_singleRel 0 2))) (primrec_singleRel 0 2))

end Proof

open Proof in
theorem main : MainStatement := by
  intro h
  apply Cslib.Logic.FO.RawFormula.not_computablePred_finSat
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 h
  refine ComputablePred.computable_iff.2
    ⟨fun φ => !f (red φ), Primrec.not.to_comp.comp (hf.comp primrec_red.to_comp), ?_⟩
  funext φ
  have := isYes_red φ
  rw [hfe] at this
  apply propext
  cases hb : f (red φ) <;> simp_all
