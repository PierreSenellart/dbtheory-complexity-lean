import Proof.Correct
import Proof.Computable

/-!
# Corollary 4.3, item 3: `MA^RA_dec` is undecidable

Following the paper (Theorem 4.2 together with the undecidability of satisfiability for the
relational algebra), we reduce finite satisfiability of first-order sentences, which is
undecidable by Trakhtenbrot's theorem (`Cslib.Logic.FO.RawFormula.not_computablePred_finSat`),
to `MA^RA_dec`. A raw first-order formula `φ` is translated into a Boolean relational algebra
query `queryOf φ` (relativized to a unary domain relation), and `φ` is mapped to the input
`⟨queryOf φ, ∅, ()⟩`, exactly as in the proof of Theorem 4.2 (empty instance, empty tuple):
`Proof.finSat_iff_isYes` shows that `φ` is finitely satisfiable iff this input has a repair, and
`Proof.primrec_instOf` that the map is primitive recursive.
-/

theorem main : MainStatement := by
  intro h
  let _ := Spec.primcodable
  exact Cslib.Logic.FO.RawFormula.not_computablePred_finSat
    ((h.comp Proof.primrec_instOf.to_comp).of_eq fun φ => (Proof.finSat_iff_isYes φ).symm)
