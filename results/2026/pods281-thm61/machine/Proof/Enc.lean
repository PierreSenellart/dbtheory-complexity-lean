import Proof.Sort
import Proof.PolyTime

/-! # The reduction `red` is computable in polynomial time under `Spec.enc` -/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace Thm61

theorem enc_eq_toG (i : Problem.Instance) :
    Spec.enc i = encPair (encList encBits) (encPair encNat encRat) (toG i) := rfl

theorem dbWords_facts (φ : CNF ℕ) :
    Spec.dbWords (facts φ).toFinset = sortW ((facts φ).map Spec.encTuple) := by
  rw [sortW_eq, Spec.dbWords]
  congr 1
  ext w
  simp

theorem redG_eq (r : ℕ) (φ : CNF ℕ) : redG r φ = toG (red r φ) := by
  unfold redG red
  split_ifs
  · rfl
  · simp only [toG, dbWords_facts]
  · rfl

theorem pt_red (r : ℕ) : ComputableInPolyTime (red r) encCNF Spec.enc :=
  (pt_redG r).of_enc_eq fun φ => by rw [enc_eq_toG, redG_eq]

end Thm61
