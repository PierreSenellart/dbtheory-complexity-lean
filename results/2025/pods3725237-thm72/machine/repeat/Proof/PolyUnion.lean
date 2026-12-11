import Proof.Chain
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

namespace PolyC

open Turing.MultiTapeTM Chains
open scoped Spec

/-- Encoding of chains. -/
enc_structure encChain : Chains.Chain where
  init : (encList encNat), steps : (encList (encPair (encList encNat) (encList encNat)))

/-- The transitions of a chain, in a form built from certified operations. -/
def transC (ch : Chain) (o : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (ch.steps.length + 1)).flatMap (fun i =>
    (if i = 0 then ch.init else (ch.steps.getD (i - 1) ([], [])).2).map fun a => (o + i, a, o + i)) ++
  (List.range ch.steps.length).flatMap (fun i =>
    (ch.steps.getD i ([], [])).1.map fun a => (o + i, a, o + i + 1))

theorem transC_eq (ch : Chain) (o : ℕ) : transC ch o = ch.trans o := by
  unfold transC Chain.trans Chain.len Chain.advAt
  congr 1
  congr 1
  funext i
  rcases i with _ | i <;> simp [Chain.loopAt]

example : ComputableInPolyTime (fun p : Chain × ℕ => p.1.steps.length) (encPair encChain encUnary) encUnary := by
  polytime

theorem stepAt_polyTime :
    ComputableInPolyTime (fun p : List (List ℕ × List ℕ) × ℕ => p.1.getD p.2 ([], []))
      (encPair (encList (encPair (encList encNat) (encList encNat))) encUnary)
      (encPair (encList encNat) (encList encNat)) :=
  ComputableInPolyTime.listGetD ([], [])

@[fun_prop]
theorem stepFst_polyTime {γ : Type} {encIn : γ ↪ List Bool} {steps : γ → List (List ℕ × List ℕ)}
    {idx : γ → ℕ}
    (hs : ComputableInPolyTime steps encIn (encList (encPair (encList encNat) (encList encNat))))
    (hi : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => ((steps x).getD (idx x) ([], [])).1) encIn (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    (stepAt_polyTime.comp (hs.pair hi))

@[fun_prop]
theorem stepSnd_polyTime {γ : Type} {encIn : γ ↪ List Bool} {steps : γ → List (List ℕ × List ℕ)}
    {idx : γ → ℕ}
    (hs : ComputableInPolyTime steps encIn (encList (encPair (encList encNat) (encList encNat))))
    (hi : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => ((steps x).getD (idx x) ([], [])).2) encIn (encList encNat) :=
  (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
    (stepAt_polyTime.comp (hs.pair hi))

theorem transC_polyTime :
    ComputableInPolyTime (fun p : Chain × ℕ => transC p.1 p.2) (encPair encChain encUnary)
      (encList Spec.encTransition) := by
  unfold transC Spec.encTransition
  refine ComputableInPolyTime.listAppend' ?_ ?_
  · refine .flatMapWithInput (by polytime) ?_
    polytime
  · refine .flatMapWithInput (by polytime) ?_
    polytime

/-- The union of chains, in a form built from certified operations. -/
def unionC (W : ℕ) (chs : List Chain) : Problem.NFAData :=
  ⟨chs.zipIdx.flatMap (fun p => transC p.1 (p.2 * W)), chs.zipIdx.map (fun p => p.2 * W),
    chs.zipIdx.map (fun p => p.2 * W + p.1.steps.length)⟩

theorem unionC_eq (W : ℕ) (chs : List Chain) : unionC W chs = union W chs := by
  unfold unionC union Chain.len
  simp only [transC_eq]

theorem unionC_polyTime' :
    ComputableInPolyTime (fun p : ℕ × List Chain => unionC p.1 p.2)
      (encPair encUnary (encList encChain)) Spec.encNFA := by
  unfold unionC
  have ht := transC_polyTime
  polytime

end PolyC
