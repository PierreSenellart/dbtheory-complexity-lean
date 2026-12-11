import Spec

/-!
# The certificate check for `WhyMultiplicity_ALL[Q]`

A certificate lists ground rule instances (a rule index, the values of the variables, and a
number of uses written in binary). This is the guessed set `E'` of hyperedges of the ground
hypergraph with their multiplicities `n_e` in the algorithm `ALLWhyMult[Q]` of the paper
(Section 5.1). The check verifies that the instances are well formed, that each one hangs from the
root `R(t̄)` or from an earlier one (reachability), and that the in- and out-degrees are balanced,
the database facts being counted with the multiplicities of the bag.
-/

open Problem

namespace Proof.Mem

/-- A certificate entry: rule index, values of the variables `0, 1, …`, number of uses. -/
abbrev Entry := ℕ × (List ℕ × ℕ)

def instAtom (hs : List ℕ) (a : RAtom) : Fact := ⟨a.pred, a.args.map (fun x => hs.getD x 0)⟩

def headsOf (P : Program) (e : Entry) : List Fact :=
  (P.zipIdx.filter (fun σj => decide (e.1 = σj.2))).map (fun σj => instAtom e.2.1 σj.1.head)

def headOf (P : Program) (e : Entry) : Fact := (headsOf P e).headD ⟨⟨0, 0⟩, []⟩

def bodyOf (P : Program) (e : Entry) : List Fact :=
  ((P.zipIdx.filter (fun σj => decide (e.1 = σj.2))).map
    (fun σj => σj.1.body.map (instAtom e.2.1))).flatten

def idbList (P : Program) : List Pred := P.map (·.head.pred)

def schList (P : Program) : List Pred := idbList P ++ P.flatMap (·.body.map (·.pred))

def edbB (P : Program) (p : Pred) : Bool := decide (p ∈ schList P) && !decide (p ∈ idbList P)

def inDomB (D : List Fact) (c : ℕ) : Bool := D.any (fun f => decide (c ∈ f.args))

def bagMu (bag : List (Fact × ℕ)) (α : Fact) : ℕ :=
  ((bag.filter (fun q => decide (q.1 = α))).map Prod.snd).headD 0

def validInput (P : Program) (R : Pred) (I : Instance) : Bool :=
  I.db.all (fun f => edbB P f.pred && decide (f.args.length = f.pred.arity))
  && decide (I.tuple.length = R.arity)
  && I.tuple.all (fun c => inDomB I.db c)
  && I.bag.all (fun q => decide (q.1 ∈ I.db) && !decide (q.2 = 0))
  && I.bag.all (fun q => (I.bag.filter (fun q' => decide (q.1 = q'.1))).all
      (fun q' => decide (q.2 = q'.2)))

def validEntries (P : Program) (I : Instance) (C : List Entry) : Bool :=
  C.all (fun e => decide (e.1 < P.length) && !decide (e.2.2 = 0) &&
    (headOf P e).args.all (fun c => inDomB I.db c))

def ordStep (P : Program) (R : Pred) (I : Instance) (C : List Entry) (ei : Entry × ℕ) : Bool :=
  decide (headOf P ei.1 = ⟨R, I.tuple⟩) ||
    (C.take ei.2).any (fun e' => decide (headOf P ei.1 ∈ bodyOf P e'))

def ordered (P : Program) (R : Pred) (I : Instance) (C : List Entry) : Bool :=
  C.zipIdx.all (fun ei => ordStep P R I C ei)

def outDeg (P : Program) (I : Instance) (C : List Entry) (α : Fact) : ℕ :=
  ((C.filter (fun e => decide (headOf P e = α))).map (fun e => e.2.2)).sum + bagMu I.bag α

def inDeg (P : Program) (R : Pred) (I : Instance) (C : List Entry) (α : Fact) : ℕ :=
  (C.flatMap (fun e => ((bodyOf P e).filter (fun β => decide (β = α))).map (fun _ => e.2.2))).sum
    + (if α = ⟨R, I.tuple⟩ then 1 else 0)

def relevant (P : Program) (R : Pred) (I : Instance) (C : List Entry) : List Fact :=
  ⟨R, I.tuple⟩ :: (C.map (headOf P) ++ C.flatMap (bodyOf P) ++ I.bag.map Prod.fst)

def balanced (P : Program) (R : Pred) (I : Instance) (C : List Entry) : Bool :=
  (relevant P R I C).all (fun α => decide (outDeg P I C α = inDeg P R I C α))

/-- The certificate check. -/
def check (P : Program) (R : Pred) (p : Instance × List Entry) : Bool :=
  validInput P R p.1 && validEntries P p.1 p.2 && ordered P R p.1 p.2 && balanced P R p.1 p.2

end Proof.Mem
