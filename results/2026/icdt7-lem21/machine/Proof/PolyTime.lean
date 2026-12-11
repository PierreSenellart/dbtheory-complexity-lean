import Proof.Construction
import Spec
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificates for the instance map
-/

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

namespace Lemma21

theorem polytime_dv : ComputableInPolyTime dv encCNF (encList encNat) :=
  CNF.computableInPolyTime_distinctVars encNat

theorem polytime_n : ComputableInPolyTime (fun ψ : CNF ℕ => (dv ψ).length) encCNF encUnary :=
  (ComputableInPolyTime.length_list encNat).comp polytime_dv

theorem polytime_lit : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => lit p.1 p.2)
    (encPair encCNF (encPair encNat encBool)) encNat := by
  have hidx : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => (dv p.1).idxOf p.2.1)
      (encPair encCNF (encPair encNat encBool)) encUnary :=
    ComputableInPolyTime.idxOfWithInput (polytime_dv.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _).fst'
  have hb : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => p.2.2)
      (encPair encCNF (encPair encNat encBool)) encBool := (ComputableInPolyTime.snd _ _).snd'
  have hu : ComputableInPolyTime
      (fun p : CNF ℕ × Literal ℕ => 2 * (dv p.1).idxOf p.2.1 + (if p.2.2 then 1 else 2))
      (encPair encCNF (encPair encNat encBool)) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx)
      (ComputableInPolyTime.ite hb (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2))
  exact ComputableInPolyTime.unary_to_binary.comp hu

attribute [local irreducible] lit dv

theorem polytime_translated :
    ComputableInPolyTime (fun ψ : CNF ℕ => ψ.map (fun c => c.map (lit ψ))) encCNF
      (encList (encList encNat)) := by
  have hclause : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.map (lit p.1))
      (encPair encCNF (encList (encPair encNat encBool))) (encList encNat) :=
    have hsel : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => (q.1.1, q.2))
        (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
        (encPair encCNF (encPair encNat encBool)) :=
      ((ComputableInPolyTime.fst _ _).fst').prod (ComputableInPolyTime.snd _ _)
    have hf : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => lit q.1.1 q.2)
        (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
        encNat := polytime_lit.comp hsel
    have hl : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2)
        (encPair encCNF (encList (encPair encNat encBool))) (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.snd _ _
    ComputableInPolyTime.mapWithInput (f := fun p l => lit p.1 l) hl hf
  have hid : ComputableInPolyTime (fun ψ : CNF ℕ => ψ) encCNF
      (encList (encList (encPair encNat encBool))) := ComputableInPolyTime.id'
  exact ComputableInPolyTime.mapWithInput (f := fun ψ c => c.map (lit ψ)) hid hclause

theorem polytime_pairClauses :
    ComputableInPolyTime pairClauses encUnary (encList (encList encNat)) := by
  unfold pairClauses
  have hi : ComputableInPolyTime (fun i : ℕ => [2 * i + 1, 2 * i + 2]) encUnary
      (encList encNat) := by
    have h1 : ComputableInPolyTime (fun i : ℕ => 2 * i + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime (fun i : ℕ => 2 * i + 2) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact (ComputableInPolyTime.cons encNat).comp (h1.prod
      ((ComputableInPolyTime.cons encNat).comp (h2.prod (ComputableInPolyTime.const []))))
  exact (ComputableInPolyTime.mapWithInput (list := List.range) ComputableInPolyTime.range
    (hi.comp (ComputableInPolyTime.snd _ _)))

theorem polytime_baseClauses :
    ComputableInPolyTime baseClauses encCNF (encList (encList encNat)) :=
  (ComputableInPolyTime.listAppend (encList encNat)).comp
    ((polytime_pairClauses.comp polytime_n).prod polytime_translated)

theorem polytime_zclause :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range' (2 * (dv p.1).length + 1) (p.2 + 1))
      (encPair encCNF encUnary) (encList encNat) := by
  have e : (fun p : CNF ℕ × ℕ => List.range' (2 * (dv p.1).length + 1) (p.2 + 1)) =
      fun p => (List.range (p.2 + 1)).map (fun t => 2 * (dv p.1).length + 1 + t) := by
    funext p
    rw [List.range'_eq_map_range]
  rw [e]
  have hn := polytime_n.comp (ComputableInPolyTime.fst encCNF encUnary)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hn' := hn.comp (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn')
      (ComputableInPolyTime.const 1)) (ComputableInPolyTime.snd _ _))

attribute [local irreducible] baseClauses

theorem polytime_inst :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => inst p.1 p.2) (encPair encCNF encUnary) Spec.enc := by
  have hn := polytime_n.comp (ComputableInPolyTime.fst encCNF encUnary)
  have hm : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 2 * (dv p.1).length + 1 + p.2)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1)) (ComputableInPolyTime.snd _ _)
  have hz : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 2 * (dv p.1).length + 1)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1))
  have h1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => baseClauses p.1)
      (encPair encCNF encUnary) (encList (encList encNat)) :=
    polytime_baseClauses.comp (ComputableInPolyTime.fst _ _)
  have h2 := polytime_zclause.prod h1
  have h3 := (ComputableInPolyTime.cons (encList encNat)).comp h2
  have h4 := hm.prod (hz.prod h3)
  have htuple : ComputableInPolyTime (fun p : CNF ℕ × ℕ => Spec.toTuple (inst p.1 p.2))
      (encPair encCNF encUnary) Spec.encTuple := h4
  exact ComputableInPolyTime.of_enc_eq htuple fun _ => rfl

end Lemma21
