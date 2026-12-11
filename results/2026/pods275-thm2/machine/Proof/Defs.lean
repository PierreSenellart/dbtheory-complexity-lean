import Problem
import CslibFrontier.Logics.FirstOrder.Raw.Primrec

/-!
# The reduction: definitions

We reduce finite satisfiability of raw first-order sentences (Trakhtenbrot's theorem, as in the
library) to the complement of `Problem.IsYes`.

Given a formula `ψ`, we first build a "source" pair of lists of CQs (with variable counts),
`srcS ψ` and `srcB ψ`, over a signature `Σ`, whose bag-semantics counts on a structure measure
(by inclusion–exclusion) the violations of a Tseitin/Skolem normal form of `ψ`. Then we apply
the construction of Section 9 of the paper (relativization to Mars, `Good`, CQ-ization) to get
the instance `(Φ_s, φ_b)`.
-/

open Problem Cslib.Logic.FO

namespace Red

/-! ### Relation names -/

/-- The binary relation `R` of the paper. -/
def nR : ℕ := 0
/-- The binary relation `V` ("visible") of the paper. -/
def nV : ℕ := 1
/-- The ternary relation `E(z, a, b)`, standing for equality. -/
def nE : ℕ := 2
/-- The relation standing for source relation symbol `r` used with `k` arguments. -/
def nP (r k : ℕ) : ℕ := 4 * Nat.pair r k + 3
/-- The Tseitin relation of the subformula with code `c`. -/
def nT (c : ℕ) : ℕ := 4 * c + 4
/-- The Skolem relation of the subformula with code `c` (a universal quantification). -/
def nS (c : ℕ) : ℕ := 4 * c + 5

/-! ### Argument lists

Variable layout: `var 0` is `z`, `var (k+1)` is the formula variable `k` (for `k < N`),
`var (N+1)` is `y`, `var (N+2)` is `y'`. -/

/-- `[var 0, …, var (n-1)]`. -/
def tup (n : ℕ) : List Term := (List.range n).map Term.var

/-- `[var 0, …, var N]` with `var (i+1)` replaced by `var (N+1)`. -/
def tupSub (N i : ℕ) : List Term :=
  (List.range (N + 1)).map fun k => if k = i + 1 then Term.var (N + 1) else Term.var k

def atT (N c : ℕ) : Atom := ⟨nT c, tup (N + 1)⟩
def atTSub (N c i : ℕ) : Atom := ⟨nT c, tupSub N i⟩
def atS (N c : ℕ) : Atom := ⟨nS c, tup (N + 1) ++ [Term.var (N + 1)]⟩
def atE (i j : ℕ) : Atom := ⟨nE, [Term.var 0, Term.var (i + 1), Term.var (j + 1)]⟩
def atP (r : ℕ) (args : List ℕ) : Atom :=
  ⟨nP r args.length, Term.var 0 :: args.map fun a => Term.var (a + 1)⟩
def atErefl : Atom := ⟨nE, [Term.var 0, Term.var 1, Term.var 1]⟩

/-! ### Pieces -/

/-- A piece of the violation count. `p0 P K`, `p1 P X K`, `p2 P X Y K`: assignments of the `K`
variables satisfying all atoms of `P` and none of the listed negative atoms. `deg s n`: the sum
over tuples `t` of length `n` of `(d - 1)²`, where `d` is the number of `u` with `s(t, u)`. -/
inductive Piece where
  | p0 (P : CQ) (K : ℕ)
  | p1 (P : CQ) (X : Atom) (K : ℕ)
  | p2 (P : CQ) (X Y : Atom) (K : ℕ)
  | deg (s n : ℕ)
  deriving DecidableEq

/-- The two atoms of the `deg²` term. -/
def degAt (s n : ℕ) : Atom := ⟨s, tup n ++ [Term.var n]⟩
def degAt' (s n : ℕ) : Atom := ⟨s, tup n ++ [Term.var (n + 1)]⟩

/-- Positive part of a piece. -/
def Piece.pos : Piece → List (CQ × ℕ)
  | .p0 P K => [(P, K)]
  | .p1 P _ K => [(P, K)]
  | .p2 P X Y K => [(P, K), (P ++ [X, Y], K)]
  | .deg s n => [([degAt s n, degAt' s n], n + 2), ([], n)]

/-- Negative part of a piece. -/
def Piece.neg : Piece → List (CQ × ℕ)
  | .p0 _ _ => []
  | .p1 P X K => [(P ++ [X], K)]
  | .p2 P X Y K => [(P ++ [X], K), (P ++ [Y], K)]
  | .deg s n => [([degAt s n], n + 1), ([degAt s n], n + 1)]

/-- The pieces contributed by a subformula itself. -/
def own (N : ℕ) : RawFormula → List Piece
  | .falsum => [.p0 [atT N 0] (N + 1)]
  | .equal i j =>
    let c := (RawFormula.equal i j).toNat
    [.p1 [atT N c] (atE i j) (N + 1), .p1 [atE i j] (atT N c) (N + 1)]
  | .rel r args =>
    let c := (RawFormula.rel r args).toNat
    [.p1 [atT N c] (atP r args) (N + 1), .p1 [atP r args] (atT N c) (N + 1)]
  | .imp φ χ =>
    let c := (RawFormula.imp φ χ).toNat
    [.p1 [atT N c, atT N φ.toNat] (atT N χ.toNat) (N + 1),
      .p1 [atT N χ.toNat] (atT N c) (N + 1),
      .p2 [] (atT N c) (atT N φ.toNat) (N + 1)]
  | .all i φ =>
    let c := (RawFormula.all i φ).toNat
    [.p1 [atT N c] (atTSub N φ.toNat i) (N + 2),
      .p1 [atS N c, atTSub N φ.toNat i] (atT N c) (N + 2),
      .deg (nS c) (N + 1)]

/-- The pieces of all subformulas. -/
def pieces (N : ℕ) : RawFormula → List Piece
  | .falsum => own N .falsum
  | .equal i j => own N (.equal i j)
  | .rel r args => own N (.rel r args)
  | .imp φ χ => own N (.imp φ χ) ++ (pieces N φ ++ pieces N χ)
  | .all i φ => own N (.all i φ) ++ pieces N φ

/-- Existential closure over the variables below `varBound`. -/
def clo (ψ : RawFormula) : RawFormula :=
  (List.range ψ.varBound).foldr (fun i φ => RawFormula.ex i φ) ψ

/-- Number of formula variables. -/
def NN (ψ : RawFormula) : ℕ := (clo ψ).varBound

/-- All pieces. -/
def allPieces (ψ : RawFormula) : List Piece :=
  .p1 [] (atT (NN ψ) (clo ψ).toNat) (NN ψ + 1) :: .p1 [] atErefl 2 :: .deg nE 2 ::
    pieces (NN ψ) (clo ψ)

def srcA (ψ : RawFormula) : List (CQ × ℕ) := (allPieces ψ).flatMap Piece.pos
def srcB (ψ : RawFormula) : List (CQ × ℕ) := (allPieces ψ).flatMap Piece.neg

/-- The source small UCQ: `2·B + 2·[z]`. -/
def srcSmall (ψ : RawFormula) : List (CQ × ℕ) := srcB ψ ++ srcB ψ ++ [([], 1), ([], 1)]
/-- The source big UCQ: `2·A`. -/
def srcBig (ψ : RawFormula) : List (CQ × ℕ) := srcA ψ ++ srcA ψ

/-! ### The construction of Section 9 -/

def planet (t : Term) : CQ := [⟨nR, [Term.venus, t]⟩, ⟨nR, [t, Term.venus]⟩]

/-- Relativization `t ↠ q` (with the variables of `q` being `var 0, …, var (K-1)`). -/
def relat (t : Term) (q : CQ) (K : ℕ) : CQ :=
  q ++ planet t ++ (List.range K).map fun j => ⟨nV, [t, Term.var j]⟩

/-- The ♀-version of an atom. -/
def venusAtom (a : Atom) : Atom := ⟨a.rel, a.args.map fun _ => Term.venus⟩

/-- `Good`, for the relation symbols occurring in a list of atoms. -/
def good (as : List Atom) : CQ :=
  ⟨nV, [Term.venus, Term.venus]⟩ :: ⟨nR, [Term.venus, Term.venus]⟩ :: as.map venusAtom

def alien (j : ℕ) : Term := Term.var (Nat.pair j 0)

def renameTerm (j : ℕ) : Term → Term
  | .var s => .var (Nat.pair j (s + 1))
  | t => t

def renameAtom (j : ℕ) (a : Atom) : Atom := ⟨a.rel, a.args.map (renameTerm j)⟩

/-- The `j`-th disjunct of a CQ-ization, relativized to its alien. -/
def disj (j : ℕ) (p : CQ × ℕ) : CQ :=
  p.1.map (renameAtom j) ++ planet (alien j) ++
    (List.range p.2).map fun s => ⟨nV, [alien j, Term.var (Nat.pair j (s + 1))]⟩

/-- The aliens form an `R`-clique. -/
def clique (m : ℕ) : CQ :=
  (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b => if b = a then [] else [⟨nR, [alien a, alien b]⟩]

/-- CQ-ization of a UCQ. -/
def cqize (L : List (CQ × ℕ)) : CQ :=
  clique L.length ++ (List.range L.length).flatMap fun j =>
    match L[j]? with
    | some p => disj j p
    | none => []

def goodOf (ψ : RawFormula) : CQ := good ((srcSmall ψ ++ srcBig ψ).flatMap Prod.fst)

def small (ψ : RawFormula) : UCQ :=
  (srcSmall ψ).map fun p => goodOf ψ ++ planet Term.mars ++ relat Term.mars p.1 p.2

def big (ψ : RawFormula) : CQ := cqize (srcBig ψ)

/-- The reduction. -/
def T (ψ : RawFormula) : Instance := ⟨small ψ, big ψ⟩

end Red
