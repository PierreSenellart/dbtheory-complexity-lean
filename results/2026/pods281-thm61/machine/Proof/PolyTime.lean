import Proof.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-! # The reduction is computable in polynomial time -/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL ComputableInPolyTime

namespace Thm61

abbrev encO : Occ ↪ List Bool := encOccurrence encNat

theorem pt_before :
    ComputableInPolyTime (fun p : Occ × Occ => before p.1 p.2) (encPair encO encO) encBool := by
  unfold before; fun_prop
attribute [local fun_prop] pt_before

theorem pt_isFirst : ComputableInPolyTime (fun p : List Occ × Occ => isFirst p.1 p.2)
    (encPair (encList encO) encO) encBool := by
  unfold isFirst; fun_prop
attribute [local fun_prop] pt_isFirst

theorem pt_compl :
    ComputableInPolyTime (fun p : Occ × Occ => compl p.1 p.2) (encPair encO encO) encBool := by
  unfold compl; fun_prop
attribute [local fun_prop] pt_compl

theorem pt_slot1 : ComputableInPolyTime (fun p : (List Occ × Occ) × Occ => slot1 p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encO) encO) encO) encBool := by
  unfold slot1; fun_prop

theorem pt_slot2 : ComputableInPolyTime (fun p : (List Occ × Occ) × Occ => slot2 p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encO) encO) encO) encBool := by
  unfold slot2; fun_prop

theorem pt_token :
    ComputableInPolyTime (fun p : Occ × Occ => token p.1 p.2) (encPair encO encO) encNat := by
  unfold token; fun_prop

theorem pt_dummy (s : ℕ) : ComputableInPolyTime (fun o : Occ => dummy o s) encO encNat := by
  unfold dummy; fun_prop
attribute [local fun_prop] pt_slot1 pt_slot2 pt_token pt_dummy

theorem pt_s1 : ComputableInPolyTime (fun p : List Occ × Occ => s1 p.1 p.2)
    (encPair (encList encO) encO) encNat := by
  unfold s1
  exact optionElimWithInput (by fun_prop) (by fun_prop) (by fun_prop)

theorem pt_s2 : ComputableInPolyTime (fun p : List Occ × Occ => s2 p.1 p.2)
    (encPair (encList encO) encO) encNat := by
  unfold s2
  exact optionElimWithInput (by fun_prop) (by fun_prop) (by fun_prop)
attribute [local fun_prop] pt_s1 pt_s2

theorem pt_tup : ComputableInPolyTime (fun p : List Occ × Occ => tup p.1 p.2)
    (encPair (encList encO) encO) (encList encNat) := by
  unfold tup; fun_prop
attribute [local fun_prop] pt_tup

theorem pt_facts :
    ComputableInPolyTime facts encCNF (encList (encPair encNat (encList encNat))) := by
  unfold facts encCNF; fun_prop

theorem pt_encTuple : ComputableInPolyTime (fun t : Problem.Tuple => Spec.encTuple t)
    (encPair encNat (encList encNat)) encBits :=
  of_eq fun _ => rfl

theorem pt_lex {α : Type} {enc : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool :=
  bits_lex_le.comp (hf.prod hg)

theorem pt_rank : ComputableInPolyTime (fun p : List (List Bool) × List Bool => rank p.1 p.2)
    (encPair (encList encBits) encBits) encUnary := by
  unfold rank
  refine countPWithInput (by fun_prop) ?_
  have := pt_lex (enc := encPair (encPair (encList encBits) encBits) encBits)
    (f := fun p => p.1.2) (g := fun p => p.2) (by fun_prop) (by fun_prop)
  fun_prop
attribute [local fun_prop] pt_rank pt_facts pt_encTuple

theorem pt_sortW : ComputableInPolyTime sortW (encList encBits) (encList encBits) := by
  unfold sortW
  refine flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  have h1 : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ => p.1.filter (fun w => decide (rank p.1 w = p.2)))
      (encPair (encList encBits) encUnary) (encList encBits) := by
    refine filterWithInput (by fun_prop) ?_
    have := pt_rank.comp ((ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encBits))
    fun_prop
  exact (takeUnary encBits).comp (h1.prod (const 1))
attribute [local fun_prop] pt_sortW

theorem pt_syntaxOK : ComputableInPolyTime syntaxOK encCNF encBool := by
  unfold syntaxOK; fun_prop

theorem pt_redG (r : ℕ) :
    ComputableInPolyTime (redG r) encCNF (encPair (encList encBits) (encPair encNat encRat)) := by
  unfold redG
  have hw : ComputableInPolyTime (fun φ : CNF ℕ => sortW ((facts φ).map Spec.encTuple)) encCNF
      (encList encBits) := by
    fun_prop
  have hl : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat :=
    unary_to_binary.comp (by unfold encCNF; fun_prop)
  have hq : ComputableInPolyTime (fun φ : CNF ℕ => (((r * φ.length : ℕ) : ℤ) : ℚ)) encCNF
      encRat := by
    have : ComputableInPolyTime (fun φ : CNF ℕ => r * φ.length) encCNF encNat :=
      unary_to_binary.comp (unary_mul' (const r) (by unfold encCNF; fun_prop))
    exact rat_intCast.comp (intBin_natCast.comp this)
  have he : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by
    unfold encCNF; fun_prop
  exact ite pt_syntaxOK (ite he (const _) (hw.prod (hl.prod hq))) (const _)

end Thm61
