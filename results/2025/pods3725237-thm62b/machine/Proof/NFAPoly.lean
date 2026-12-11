import Spec
import Proof.NFA
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Polynomial-time certificates of the NFA combinators -/

namespace Red

open Turing.MultiTapeTM Spec

@[fun_prop]
theorem unionList_polyTime : ComputableInPolyTime unionList (encList encNFA) encNFA := by
  unfold unionList tagTrans tagStates tg; polytime

@[fun_prop]
theorem concat_polyTime :
    ComputableInPolyTime (fun p : Problem.NFAData × Problem.NFAData => concat p.1 p.2)
      (encPair encNFA encNFA) encNFA := by
  unfold concat tagTrans tagStates tg; polytime

@[fun_prop]
theorem union_polyTime :
    ComputableInPolyTime (fun p : Problem.NFAData × Problem.NFAData => union p.1 p.2)
      (encPair encNFA encNFA) encNFA := by
  unfold union unionList tagTrans tagStates tg; polytime

@[fun_prop]
theorem plus_polyTime : ComputableInPolyTime plus encNFA encNFA := by
  unfold plus; polytime

@[fun_prop]
theorem star_polyTime : ComputableInPolyTime star encNFA encNFA := by
  unfold star union unionList tagTrans tagStates tg epsN; polytime

@[fun_prop]
theorem chain_polyTime : ComputableInPolyTime chain (encList (encList encNat)) encNFA := by
  unfold chain; polytime

end Red

namespace Red

open Turing.MultiTapeTM Spec

@[fun_prop]
theorem concat_poly' {α : Type} {e : α ↪ List Bool} {f g : α → Problem.NFAData}
    (hf : ComputableInPolyTime f e Spec.encNFA) (hg : ComputableInPolyTime g e Spec.encNFA) :
    ComputableInPolyTime (fun a => concat (f a) (g a)) e Spec.encNFA :=
  (concat_polyTime.comp (ComputableInPolyTime.prod hf hg) :)

@[fun_prop]
theorem union_poly' {α : Type} {e : α ↪ List Bool} {f g : α → Problem.NFAData}
    (hf : ComputableInPolyTime f e Spec.encNFA) (hg : ComputableInPolyTime g e Spec.encNFA) :
    ComputableInPolyTime (fun a => union (f a) (g a)) e Spec.encNFA :=
  (union_polyTime.comp (ComputableInPolyTime.prod hf hg) :)

end Red
