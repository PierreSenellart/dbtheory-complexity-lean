import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-!
# Raw list representation of instances, and the checks of the DP algorithm
-/

namespace Proof

open Problem

/-- A fact or atom. -/
abbrev RFact : Type := ℕ × List ℕ
/-- A data example with its facts listed. -/
abbrev REx : Type := List RFact × List ℕ
/-- A CQ as `(head, body)`. -/
abbrev RCQ : Type := List ℕ × List RFact
/-- An instance `(q, ((E⁺, E⁻), q'))` with sets listed. -/
abbrev RInst : Type := RCQ × ((List REx × List REx) × RCQ)

/-- Lookup in an association list, default `0`. -/
def lk {K : Type} [DecidableEq K] (S : List (K × ℕ)) (k : K) : ℕ :=
  ((S.filter fun p => decide (p.1 = k)).map Prod.snd).headD 0

/-- An association list is functional. -/
def functional {K : Type} [DecidableEq K] (S : List (K × ℕ)) : Bool :=
  S.all fun p => S.all fun p' => !decide (p.1 = p'.1) || decide (p.2 = p'.2)

/-- Variables of a CQ (head and body). -/
def vars (Q : RCQ) : List ℕ := Q.1 ++ Q.2.flatMap Prod.snd

/-- Values of an example (facts and tuple). -/
def adomR (e : REx) : List ℕ := e.1.flatMap Prod.snd ++ e.2

/-- The canonical example of `q`. -/
def ex0 (R : RInst) : REx := (R.1.2, R.1.1)

/-- The canonical example of `q` and the positive examples. -/
def exs (R : RInst) : List REx := ex0 R :: R.2.1.1

/-- The canonical example of `q` and the first `b` positive examples. -/
def exsT (b : ℕ) (R : RInst) : List REx := ex0 R :: R.2.1.1.take b

/-! ### Homomorphisms from `q'` to examples -/

/-- Candidate assignments `((e, v), a)` for homomorphisms from `Q` into the examples `l`. -/
def homCands (Q : RCQ) (l : List REx) : List ((REx × ℕ) × ℕ) :=
  l.flatMap fun e => (vars Q).flatMap fun v => (adomR e).map fun a => ((e, v), a)

/-- The assignment `S` gives a homomorphism from `Q` into `e`. -/
def homOK (Q : RCQ) (S : List ((REx × ℕ) × ℕ)) (e : REx) : Bool :=
  (Q.2.all fun α => decide ((α.1, α.2.map fun v => lk S (e, v)) ∈ e.1)) &&
    decide ((Q.1.map fun v => lk S (e, v)) = e.2)

/-- Check for `q'` mapping to every example of `exs`. -/
def check2 (p : RInst × List ((REx × ℕ) × ℕ)) : Bool :=
  functional p.2 && (exs p.1).all fun e => homOK p.1.2.2 p.2 e

/-- Check for `q'` mapping to some negative example. -/
def check4 (p : RInst × List ((REx × ℕ) × ℕ)) : Bool :=
  functional p.2 && p.1.2.1.2.any fun e => homOK p.1.2.2 p.2 e

/-! ### Products -/

/-- Choices of one element from each of the first `n` lists. -/
def secN {α : Type} : ℕ → List (List α) → List (List α)
  | 0, _ => [[]]
  | n + 1, L => if L.isEmpty then [[]] else
      (L.headD []).flatMap (fun a => (secN n L.tail).map (a :: ·))

/-- A combination of facts with a common relation symbol. -/
def validC (c : List RFact) : Bool :=
  c.all fun f => decide (f.1 = (c.headD (0, [])).1) && decide (f.2.length = (c.headD (0, [])).2.length)

/-- Facts of the product of the examples `l`, as combinations. -/
def combosL (n : ℕ) (l : List REx) : List (List RFact) :=
  (secN n (l.map Prod.fst)).filter validC

/-- The product atom of a combination, with tuples as elements. -/
def patom (c : List RFact) : ℕ × List (List ℕ) :=
  ((c.headD (0, [])).1,
    (List.range (c.headD (0, [])).2.length).map fun j => c.map fun f => f.2.getD j 0)

/-- The answer tuple of the product. -/
def headTL (k : ℕ) (l : List REx) : List (List ℕ) :=
  (List.range k).map fun j => l.map fun e => e.2.getD j 0

/-- All elements of the product. -/
def elemsL (n k : ℕ) (l : List REx) : List (List ℕ) :=
  (combosL n l).flatMap (fun c => (patom c).2) ++ headTL k l

/-- The product for an instance. -/
def combos (b : ℕ) (R : RInst) : List (List RFact) := combosL (b + 1) (exsT b R)

def headT (b : ℕ) (R : RInst) : List (List ℕ) := headTL R.1.1.length (exsT b R)

/-- Candidate assignments from product elements to variables of `q'`. -/
def cands3 (b : ℕ) (R : RInst) : List (List ℕ × ℕ) :=
  (elemsL (b + 1) R.1.1.length (exsT b R)).flatMap fun t => (vars R.2.2).map fun v => (t, v)

/-- Check for the product mapping to `q'`. -/
def check3 (b : ℕ) (p : RInst × List (List ℕ × ℕ)) : Bool :=
  functional p.2 &&
    ((combos b p.1).all fun c => decide (((patom c).1, (patom c).2.map (lk p.2)) ∈ p.1.2.2.2)) &&
    decide ((headT b p.1).map (lk p.2) = p.1.2.2.1)

/-! ### Syntactic conditions -/

def safeB (Q : RCQ) : Bool := Q.1.all fun v => Q.2.any fun α => decide (v ∈ α.2)

def wfB (R : RInst) : Bool :=
  safeB R.1 && safeB R.2.2 && decide (R.2.2.1.length = R.1.1.length) &&
    (R.2.1.1 ++ R.2.1.2).all fun e => decide (e.2.length = R.1.1.length) &&
      e.2.all fun a => e.1.any fun f => decide (a ∈ f.2)

def symB (R : RInst) : Bool :=
  R.2.2.2.all fun α => (R.1.2.any fun β => decide (β.1 = α.1) && decide (β.2.length = α.2.length)) ||
    (R.2.1.1 ++ R.2.1.2).any fun e => e.1.any fun f =>
      decide (f.1 = α.1) && decide (f.2.length = α.2.length)

def check1 (b : ℕ) (R : RInst) : Bool :=
  wfB R && symB R && decide (R.2.1.1.length + R.2.1.2.length ≤ b)

end Proof
