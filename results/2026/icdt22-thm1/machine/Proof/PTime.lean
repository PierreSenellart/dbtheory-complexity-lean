import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# A deterministic tactic for polynomial-time certificates of arithmetic expressions

`ptime` proves `ComputableInPolyTime (fun x => e) enc encNat` (or `encBool` for decisions) for
expressions `e` built from projections of `x`, numerals, `+ - * / %`, comparisons, `∧`, `¬`, and
`if then else`, by applying the matching closure rule according to the head symbol of `e`.
-/

namespace Proof

open Lean Meta Elab Tactic Turing.MultiTapeTM

private def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n)

/-- One step: the subgoals produced by the rule matching the head symbol. -/
partial def ptimeStep (g : MVarId) : TermElabM (Option (List MVarId)) := do
  let t ← instantiateMVars (← g.getType)
  let t ← whnfR t
  unless t.isAppOfArity ``ComputableInPolyTime 5 do return none
  let f := t.getArg! 2
  let f ← instantiateMVars f
  if f.isAppOf ``Prod.fst then return some (← applyConst g ``ComputableInPolyTime.fst)
  if f.isAppOf ``Prod.snd then return some (← applyConst g ``ComputableInPolyTime.snd)
  let .lam _ _ body _ := f | return none
  if body.isBVar then return some (← applyConst g ``ComputableInPolyTime.id')
  if !body.hasLooseBVars then
    return some (← applyConst g ``ComputableInPolyTime.const)
  let fn := body.getAppFn
  let some name := fn.constName? | return none
  match name with
  | ``ite => return some (← applyConst g ``ComputableInPolyTime.ite_decide)
  | ``Decidable.decide =>
    let p := body.getArg! 0
    match p.getAppFn.constName? with
    | some ``And => return some (← applyConst g ``ComputableInPolyTime.decide_and)
    | some ``Or => return some (← applyConst g ``ComputableInPolyTime.decide_or)
    | some ``Not => return some (← applyConst g ``ComputableInPolyTime.decide_not)
    | some ``LT.lt => return some (← applyConst g ``ComputableInPolyTime.binary_lt')
    | some ``LE.le => return some (← applyConst g ``ComputableInPolyTime.binary_le')
    | some ``Ne =>
      if (p.getArg! 0).isConstOf ``Bool then
        return some (← Lean.Elab.Tactic.run g (do
          evalTactic (← `(tactic| apply ComputableInPolyTime.decide_ne (encB := encBool)))))
      return some (← Lean.Elab.Tactic.run g (do
        evalTactic (← `(tactic| apply ComputableInPolyTime.decide_ne (encB := encNat)))))
    | some ``Eq =>
      if (p.getArg! 0).isConstOf ``Bool then
        return some (← Lean.Elab.Tactic.run g (do
          evalTactic (← `(tactic| apply ComputableInPolyTime.decide_eq' (encB := encBool)))))
      return some (← Lean.Elab.Tactic.run g (do
        evalTactic (← `(tactic| apply ComputableInPolyTime.decide_eq' (encB := encNat)))))
    | _ => return none
  | ``HAdd.hAdd => return some (← applyConst g ``ComputableInPolyTime.binary_add')
  | ``HSub.hSub => return some (← applyConst g ``ComputableInPolyTime.binary_sub')
  | ``HMul.hMul => return some (← applyConst g ``ComputableInPolyTime.binary_mul')
  | ``HDiv.hDiv => return some (← applyConst g ``ComputableInPolyTime.binary_div')
  | ``HMod.hMod => return some (← applyConst g ``ComputableInPolyTime.binary_mod')
  | ``Prod.fst =>
    if (body.getArg! 2).isBVar then return some (← applyConst g ``ComputableInPolyTime.fst)
    else return some (← applyConst g ``ComputableInPolyTime.fst')
  | ``Prod.snd =>
    if (body.getArg! 2).isBVar then return some (← applyConst g ``ComputableInPolyTime.snd)
    else return some (← applyConst g ``ComputableInPolyTime.snd')
  | _ => return none

partial def ptimeLoop (gs : List MVarId) (stuck : List MVarId) : TermElabM (List MVarId) := do
  match gs with
  | [] => return stuck.reverse
  | g :: gs =>
    if ← g.isAssigned then ptimeLoop gs stuck else
    match ← (try ptimeStep g catch _ => pure none) with
    | some new => ptimeLoop (new ++ gs) stuck
    | none => ptimeLoop gs (g :: stuck)

elab "ptime" : tactic => do
  let gs ← getGoals
  let rest ← ptimeLoop gs []
  let rest ← rest.filterM fun g => return !(← g.isAssigned)
  setGoals rest

end Proof
