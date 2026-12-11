import Proof.SearchDefs

/-!
# The step of the search is polynomial-time
-/

open Turing.MultiTapeTM Problem

namespace Proof.Search

variable (w : List ℕ)

abbrev encCtx : ℕ × List (ℕ × List ℕ) ↪ List Bool :=
  encPair encNat (encList (encPair encNat (encList encNat)))

theorem thetaF_pt : ComputableInPolyTime (fun p : (ℕ × List (ℕ × List ℕ)) × ℕ => thetaF w p.1 p.2)
    (encPair encCtx encNat) (encList encNat) := by
  unfold thetaF
  polytime

theorem applyC_pt : ComputableInPolyTime (fun p : (ℕ × List (ℕ × List ℕ)) × List Sym =>
    applyC w p.1 p.2) (encPair encCtx (encList Spec.encSym)) (encList encNat) := by
  have h := thetaF_pt w
  unfold applyC
  polytime

theorem goalOf_pt : ComputableInPolyTime (fun p : (ℕ × List (ℕ × List ℕ)) × Atom =>
    goalOf w p.1 p.2) (encPair encCtx Spec.encAtom) encGoal := by
  have h := thetaF_pt w
  unfold goalOf
  polytime

theorem bodyGoals_pt : ComputableInPolyTime (fun p : (ℕ × List (ℕ × List ℕ)) × List Atom =>
    bodyGoals w p.1 p.2) (encPair encCtx (encList Spec.encAtom)) (encList encGoal) := by
  have h := goalOf_pt w
  unfold bodyGoals
  polytime

theorem eqOK_pt : ComputableInPolyTime (fun p : (ℕ × List (ℕ × List ℕ)) × Atom =>
    eqOK w p.1 p.2) (encPair encCtx Spec.encAtom) encBool := by
  have h1 := thetaF_pt w
  have h2 := applyC_pt w
  unfold eqOK
  polytime

theorem arrange_pt : ComputableInPolyTime (fun p : List Goal × ℕ => arrange p.1 p.2)
    (encPair (encList encGoal) encUnary) (encList encGoal) := by
  unfold arrange
  polytime

theorem valsOK_pt : ComputableInPolyTime (valsOK w)
    (encList (encPair encNat (encList encNat))) encBool := by
  unfold valsOK
  polytime

/-- `ruleStep`, uncurried. -/
def ruleStep' (q : ((ℕ × Goal) × (List Goal × St)) × Rule) : Bool :=
  ruleStep w q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2

theorem ruleStep_pt : ComputableInPolyTime (ruleStep' w)
    (encPair (encPair (encPair encNat encGoal) (encPair (encList encGoal) encSt)) Spec.encRule)
    encBool := by
  have h1 := thetaF_pt w
  have h2 := eqOK_pt w
  have h3 := bodyGoals_pt w
  have h4 := arrange_pt
  have h5 := valsOK_pt w
  unfold ruleStep' ruleStep
  polytime

theorem step_pt : ComputableInPolyTime (fun q : Program × St × St => step w q.1 q.2.1 q.2.2)
    (encPair Spec.enc (encPair encSt encSt)) encBool := by
  have h := ruleStep_pt w
  have : (fun q : Program × St × St => step w q.1 q.2.1 q.2.2) = fun q =>
      if q.2.1.1.isEmpty then decide (q.2.2 = finalSt) else
        ((q.1.rules.drop q.2.2.2.2.1).take 1).any fun ρ =>
          ruleStep' w (((q.1.univVar, q.2.1.1.headD default), (q.2.1.1.tail, q.2.2)), ρ) := rfl
  rw [this]
  unfold finalSt
  polytime

end Proof.Search
