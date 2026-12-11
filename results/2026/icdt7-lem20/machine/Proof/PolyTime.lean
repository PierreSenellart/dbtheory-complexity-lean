import Proof.Defs
import Spec
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

theorem polyTime_capOf : ComputableInPolyTime capOf encUnary encNat := by
  unfold capOf blk
  refine binary_sum.comp ?_
  refine mapWithInput (range.comp (by fun_prop)) ?_
  exact binary_two_pow.comp (by fun_prop)


theorem polyTime_edgeWeight : ComputableInPolyTime (fun p : List (List Bool) × ℕ => edgeWeight p.1 p.2)
    (encPair encBoolTable encUnary) encNat := by
  have hn : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1.length)
      (encPair encBoolTable encUnary) encUnary := (length_list _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.2)
      (encPair encBoolTable encUnary) encUnary := snd _ _
  have hdiv := unary_div' hk hn
  have hmod := unary_mod' hk hn
  unfold edgeWeight blk
  refine ite' (encC := encBool) ?_ ?_ ?_
  · fun_prop
  · exact binary_add' (binary_two_pow.comp (by fun_prop)) (binary_two_pow.comp (by fun_prop))
  · exact binary_add' (polyTime_capOf.comp hn) (const 1)

theorem polyTime_weightList : ComputableInPolyTime weightList encBoolTable (encList encNat) := by
  unfold weightList
  exact mapWithInput (range.comp (by fun_prop)) polyTime_edgeWeight

theorem polyTime_red : ComputableInPolyTime red encBoolTable Spec.enc := by
  have h : ComputableInPolyTime (fun A => Spec.toTriple (red A)) encBoolTable
      (encPair (encList encNat) (encPair encNat encNat)) := by
    unfold red Spec.toTriple
    have hn : ComputableInPolyTime (fun A : List (List Bool) => A.length) encBoolTable encUnary :=
      length_list _
    refine prod (cons' (const 1) polyTime_weightList) (prod (polyTime_capOf.comp hn) (const 1))
  have he : ComputableInPolyTime (fun t : List ℕ × ℕ × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : Problem.Instance))
      (encPair (encList encNat) (encPair encNat encNat)) Spec.enc := of_eq fun _ => rfl
  exact he.comp h

theorem polyTime_post : ComputableInPolyTime post (encPair encBoolTable encNat) encNat := by
  have hn : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1.length)
      (encPair encBoolTable encNat) encUnary := (length_list _).comp (fst _ _)
  unfold post mult
  refine binary_div' (snd _ _) (binary_mul' (binary_factorial.comp (by fun_prop))
    (binary_factorial.comp (by fun_prop)))

end Proof
