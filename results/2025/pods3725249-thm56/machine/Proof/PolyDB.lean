import Proof.Assemble
import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial time: the list of facts of the database
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity

abbrev eR := encList (encPair encUnary encUnary)
abbrev eE := encPair encNat (encPair encNat encUnary)

theorem t1 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => Diam.rU p.1 p.2) (encPair eR encUnary) encUnary := by
  unfold Diam.rU; fun_prop

theorem t2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 0 p.2, Nat.pair 1 (Nat.pair p.2 0), (1:ℕ))) (encPair eR encUnary) eE := by
  fun_prop

theorem t3 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 1 (Nat.pair p.2 2), Nat.pair 2 (Diam.rU p.1 p.2), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1
  fun_prop

theorem t4 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (List.range 8).flatMap fun a =>
    [(Nat.pair 1 (Nat.pair p.2 a), Nat.pair 1 (Nat.pair p.2 (a + 1)), (0:ℕ)),
      (Nat.pair 1 (Nat.pair p.2 (a + 1)), Nat.pair 1 (Nat.pair p.2 a), (0:ℕ))]) (encPair eR encUnary) (encList eE) := by
  fun_prop

theorem tv : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => Diam.rV p.1 p.2) (encPair eR encUnary) encUnary := by
  unfold Diam.rV; fun_prop

theorem te1 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 0 p.2, Nat.pair 1 (Nat.pair p.2 0), (1:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 0 p.2, Nat.pair 1 (Nat.pair p.2 8), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te3 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 1 (Nat.pair p.2 0), Nat.pair 0 (p.2 + 1), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te4 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 1 (Nat.pair p.2 8), Nat.pair 0 (p.2 + 1), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te5 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 1 (Nat.pair p.2 2), Nat.pair 2 (Diam.rU p.1 p.2), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te6 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 2 (Diam.rU p.1 p.2), Nat.pair 1 (Nat.pair p.2 3), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te7 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 1 (Nat.pair p.2 5), Nat.pair 3 (Diam.rV p.1 p.2), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem te8 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (Nat.pair 3 (Diam.rV p.1 p.2), Nat.pair 1 (Nat.pair p.2 6), (0:ℕ))) (encPair eR encUnary) eE := by
  have := t1; have := tv
  fun_prop

theorem t5 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => natRowEdges p.1 p.2) (encPair eR encUnary) (encList eE) := by
  unfold natRowEdges
  refine ComputableInPolyTime.listAppend' ?_ t4
  refine ComputableInPolyTime.cons' te1 ?_
  refine ComputableInPolyTime.cons' te2 ?_
  refine ComputableInPolyTime.cons' te3 ?_
  refine ComputableInPolyTime.cons' te4 ?_
  refine ComputableInPolyTime.cons' te5 ?_
  refine ComputableInPolyTime.cons' te6 ?_
  refine ComputableInPolyTime.cons' te7 ?_
  refine ComputableInPolyTime.cons' te8 ?_
  exact ComputableInPolyTime.const _

theorem t6 : ComputableInPolyTime (fun R : List (ℕ × ℕ) => natEdges R) eR (encList eE) := by
  have := t5
  unfold natEdges
  fun_prop

theorem pt_gadget (βs : List ℕ) (M0 : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => DB.gadget M0 βs p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encUnary)) (encList Spec.encFact) := by
  unfold DB.gadget DB.layer DB.dPath pathFacts DB.dY DB.chX DB.vX DB.vY DB.lsB Spec.encFact
  fun_prop

theorem pt_rowsOf : ComputableInPolyTime rowsOf encBoolTable eR := by
  unfold rowsOf
  fun_prop

theorem pt_mOf : ComputableInPolyTime mOf encBoolTable encUnary := by
  unfold mOf
  have := pt_rowsOf
  fun_prop

theorem pt_Uof : ComputableInPolyTime Uof encBoolTable encUnary := by
  unfold Uof
  have := pt_rowsOf
  fun_prop

theorem pt_Kof : ComputableInPolyTime Kof encBoolTable encUnary := by
  unfold Kof
  have := pt_rowsOf
  have := pt_Uof
  fun_prop

theorem pt_dbList (c d : ℕ) (αs βs γs : List ℕ) :
    ComputableInPolyTime (dbList c d αs βs γs) encBoolTable (encList Spec.encFact) := by
  unfold dbList
  have h1 := pt_gadget βs (DB.off c d)
  have h2 := t6
  have h3 := pt_rowsOf
  have h4 := pt_mOf
  have h5 := pt_Uof
  unfold DB.vH
  fun_prop

theorem polytime_digit :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => digitOf p.1 p.2)
      (encPair encBoolTable encNat) encNat := by
  unfold digitOf
  have hm : ComputableInPolyTime (fun p : List (List Bool) × ℕ => mOf p.1)
      (encPair encBoolTable encNat) encUnary := pt_mOf.comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : List (List Bool) × ℕ => Kof p.1)
      (encPair encBoolTable encNat) encUnary := pt_Kof.comp (ComputableInPolyTime.fst _ _)
  have hmk : ComputableInPolyTime (fun p : List (List Bool) × ℕ => mOf p.1 * Kof p.1)
      (encPair encBoolTable encNat) encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.2)
      (encPair encBoolTable encNat) encNat := ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_div' hz (ComputableInPolyTime.binary_two_pow.comp hmk))
    (ComputableInPolyTime.binary_two_pow.comp hm)

end Proof
