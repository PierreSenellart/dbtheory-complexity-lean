import Proof.Reduction

/-!
# Membership in NP: the verifier

The certificate is the repair `E` itself. The check is written with unary indices (from
`List.range` of list lengths) so that every loop is polynomial in the input length.
-/

open Turing.MultiTapeTM Cslib.Complexity
open scoped Spec

namespace Proof
namespace Ver

/-- Read a list at a binary index. -/
def lookup {α : Type} (l : List α) (x : ℕ) (d : α) : α :=
  ((l.zipIdx.filter fun q => decide (ub q.2 = x)).map Prod.fst).headD d

/-- Binary comparison, with its own `fun_prop` rule. -/
def ltB (a b : ℕ) : Bool := decide (a < b)

@[fun_prop] theorem ltB_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => ltB (f x) (g x)) encIn encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact h.comp (hf.prod hg)

/-- Well-formedness. -/
def wfB (I : Problem.Instance) : Bool :=
  decide (I.dist.length = I.numPoints) && I.dist.all (fun row => decide (row.length = I.numPoints)) &&
  decide (I.constraint.length = I.numPoints) &&
  I.constraint.all (fun Γv => Γv.all fun p => decide (p.length = I.numAttrs)) &&
  I.cells.all (fun c => decide (c.1 < I.numAttrs) && decide (c.2 < I.numPoints))

/-- The metric axioms, with unary indices. -/
def metricB (I : Problem.Instance) : Bool :=
  (List.range I.dist.length).all fun x => (List.range I.dist.length).all fun y =>
    decide (0 ≤ (I.dist.getD x []).getD y 0) &&
    (decide ((I.dist.getD x []).getD y 0 = 0) == decide (x = y)) &&
    decide ((I.dist.getD x []).getD y 0 = (I.dist.getD y []).getD x 0) &&
    (List.range I.dist.length).all fun z =>
      decide ((I.dist.getD x []).getD z 0 ≤
        (I.dist.getD x []).getD y 0 + (I.dist.getD y []).getD z 0)

/-- Satisfaction of the constraint, with unary indices. -/
def satB (I : Problem.Instance) (D : Problem.Database) : Bool :=
  (List.range I.constraint.length).all fun v =>
    (I.constraint.getD v []).any fun p =>
      decide (p.length = I.numAttrs) && p.zipIdx.all fun q => decide (q.1 = ub (D.count (ub q.2, ub v)))

/-- The bounded-repair condition on the cells. -/
def repB (I : Problem.Instance) (E : Problem.Database) : Bool :=
  decide (E.length = I.cells.length) &&
  (I.cells.zip E).all fun ce => decide (ce.2.1 = ce.1.1) && ltB ce.2.2 I.numPoints &&
    decide (lookup (lookup I.dist ce.1.2 []) ce.2.2 0 ≤ I.threshold)

/-- The verifier's check. -/
def check (x : Problem.Instance × Problem.Database) : Bool :=
  wfB x.1 && metricB x.1 && decide (0 < x.1.threshold) && !satB x.1 x.1.cells &&
    repB x.1 x.2 && satB x.1 x.2

theorem lookup_polyTime {α : Type} (e : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (fun p : List α × ℕ => lookup p.1 p.2 d) (encPair (encList e) encNat) e := by
  unfold lookup; fun_prop

@[fun_prop] theorem lookup_polyTime' {α γ : Type} {encIn : γ ↪ List Bool} (e : α ↪ List Bool)
    (d : α) {l : γ → List α} {x : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList e)) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun p => lookup (l p) (x p) d) encIn e :=
  (lookup_polyTime e d).comp (hl.prod hx)

theorem wfB_polyTime : ComputableInPolyTime wfB Spec.enc encBool := by
  unfold wfB; fun_prop

theorem metricB_polyTime : ComputableInPolyTime metricB Spec.enc encBool := by
  unfold metricB; fun_prop

theorem satB_polyTime : ComputableInPolyTime (fun x : Problem.Instance × Problem.Database => satB x.1 x.2)
    (encPair Spec.enc (encList (encPair encNat encNat))) encBool := by
  unfold satB; fun_prop

end Ver
end Proof

namespace Proof.Ver
attribute [local fun_prop] satB_polyTime wfB_polyTime metricB_polyTime

theorem repB_polyTime : ComputableInPolyTime (fun x : Problem.Instance × Problem.Database => repB x.1 x.2)
    (encPair Spec.enc (encList (encPair encNat encNat))) encBool := by
  unfold repB; fun_prop

attribute [local fun_prop] repB_polyTime

theorem check_polyTime :
    ComputableInPolyTime check (encPair Spec.enc (encList (encPair encNat encNat))) encBool := by
  unfold check
  have h1 : ComputableInPolyTime (fun x : Problem.Instance × Problem.Database => satB x.1 x.1.cells)
    (encPair Spec.enc (encList (encPair encNat encNat))) encBool := by
    exact satB_polyTime.comp (show ComputableInPolyTime
      (fun x : Problem.Instance × Problem.Database => (x.1, x.1.cells))
      (encPair Spec.enc (encList (encPair encNat encNat)))
      (encPair Spec.enc (encList (encPair encNat encNat))) by fun_prop)
  fun_prop
end Proof.Ver
