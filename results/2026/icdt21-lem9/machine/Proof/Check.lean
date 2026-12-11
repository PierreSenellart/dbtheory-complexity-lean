import Proof.Basic

open Turing.MultiTapeTM

namespace Proof
open Problem Spec

/-- All terms of `Φ₁` (relational atoms and equalities). -/
def posTerms (q : Instance) : List Term :=
  q.posAtoms.flatMap (fun a => a.args) ++ q.eqs.flatMap (fun e => [e.1, e.2])

/-- A term is a constant or a variable of `x̄`. -/
def okT (q : Instance) (t : Term) : Bool :=
  (termToSum t).isLeft || decide (t ∈ posTerms q)

/-- Boolean well-formedness test. -/
def wfB (q : Instance) : Bool :=
  q.schema.all (fun p => decide (p.2 ≠ 0)) &&
  q.schema.all (fun p => q.schema.all (fun p' => !(decide (p.1 = p'.1)) || decide (p.2 = p'.2))) &&
  q.posAtoms.all (fun a => decide ((a.pred, a.args.length) ∈ q.schema)) &&
  q.negConj.all (fun B => B.all (fun a => decide ((a.pred, a.args.length) ∈ q.schema))) &&
  !q.posAtoms.isEmpty &&
  q.answer.all (fun v => decide (ofSum (.inr v) ∈ posTerms q)) &&
  q.neqs.all (fun e => okT q e.1 && okT q e.2) &&
  q.negConj.all (fun B => !B.isEmpty)

/-- Some path of the list starts at `s` and ends at `t`. -/
def conn (paths : List (List Term)) (s t : Term) : Bool :=
  paths.any (fun path => decide (path.head? = some s) && decide (path.reverse.head? = some t))

/-- Consecutive terms of the path are related by an equality of `Φ₁`. -/
def validPath (q : Instance) (path : List Term) : Bool :=
  (path.zip path.tail).all (fun e => decide (e ∈ q.eqs) || decide ((e.2, e.1) ∈ q.eqs))

/-- Lookup in an association list, defaulting to the key. -/
def lookupG (G : List (Term × Term)) (t : Term) : Term :=
  ((G.find? (fun p => decide (p.1 = t))).map Prod.snd).getD t

/-- Image of a term of a negated conjunction under the candidate assignment. -/
def mapT (q : Instance) (G : List (Term × Term)) (t : Term) : Term :=
  if okT q t then t else lookupG G t

/-- Witnesses: a pair of terms, a negated conjunction, an assignment, matching atoms, paths. -/
abbrev W := (Term × Term) × List Atom × List (Term × Term) × List Atom × List (List Term)

def checkAB (q : Instance) (w : W) : Bool :=
  conn w.2.2.2.2 w.1.1 w.1.2 &&
    (((termToSum w.1.1).isLeft && (termToSum w.1.2).isLeft && decide (w.1.1 ≠ w.1.2)) ||
      decide (w.1 ∈ q.neqs))

def checkC (q : Instance) (w : W) : Bool :=
  decide (w.2.1 ∈ q.negConj) && decide (w.2.1.length = w.2.2.2.1.length) &&
    (w.2.1.zip w.2.2.2.1).all (fun ap => decide (ap.2 ∈ q.posAtoms) &&
      decide (ap.1.pred = ap.2.pred) && decide (ap.1.args.length = ap.2.args.length) &&
      ((ap.1.args.map (mapT q w.2.2.1)).zip ap.2.args).all
        (fun st => conn w.2.2.2.2 st.1 st.2))

/-- The verifier for the complement of `IsYes`. -/
def check (x : Instance × W) : Bool :=
  !wfB x.1 || (x.2.2.2.2.2.all (validPath x.1) && (checkAB x.1 x.2 || checkC x.1 x.2))

end Proof
