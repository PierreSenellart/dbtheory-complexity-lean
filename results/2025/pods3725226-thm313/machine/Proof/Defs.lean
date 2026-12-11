import Spec
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The reduction from 3SAT to D-3GMOP

The reduction follows Lemmas 3.15 and 3.16 of the paper, with two adaptations.

* Instead of the paper's Special-3SAT construction (Lemma 3.15), the occurrences are split in the
  style of Papadimitriou (Proposition 9.3): after renaming the variables of the input formula to
  `0, …, K-1` (`CNF.compact`), variable `k` gets `B = 3m` copies `k * B + s` (`s < B`), the
  literal at position `i` of clause `j` uses copy `k * B + 3 j + i`, and the copies of every
  variable are linked by a cycle of implications. In the resulting formula each literal occurs in
  at most two clauses, which is what bounds the degrees by 3 in the graph of Lemma 3.16.
* In the graph of Lemma 3.16, the fallback edge `{c_{1,j}, d_{2,j}}` is only present if `C_j`
  contains a positive literal, and `{c_{2,j}, d_{1,j}}` only if `C_j` contains a negative literal.
  This keeps the degree of the clause nodes at most 3 for clauses with three literals of the same
  sign (which the paper excludes through condition (1) of Definition 3.14).

Node numbering of the graph for a formula `ψ` with `M` clauses and variables below `N`:
`V₁` and `V₂` are both `{0, …, N + 2M - 1}`; node `k < N` is `v_{1,k}` (resp. `v_{2,k}`),
node `N + j` is `c_{1,j}` (resp. `c_{2,j}`) and node `N + M + j` is `d_{1,j}` (resp. `d_{2,j}`).
Weights are given over the common denominator `2`.
-/

open Cslib.Logic.PL

namespace Proof

/-- A heavy edge (weight `2/2 = 1`) between node `k` of `V₁` and node `k` of `V₂`. -/
def heavy (k : ℕ) : ℕ × ℕ × ℕ := (k, k, 2)

/-- The light edges (weight `1/2`) of clause `j`: one per literal, plus the fallback edges. -/
def clauseEdges (N M : ℕ) (c : Clause ℕ) (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  c.map (fun l => if l.2 then (l.1, N + j, 1) else (N + j, l.1, 1)) ++
  ((if c.any (fun l => l.2) then [(N + j, N + M + j, 1)] else []) ++
  (if c.any (fun l => !l.2) then [(N + M + j, N + j, 1)] else []))

/-- All edge entries of the graph of Lemma 3.16, possibly with repetitions. -/
def gadgetEdges (N : ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range N).map heavy ++
  ((List.range ψ.length).map (fun j => heavy (N + ψ.length + j)) ++
  ψ.zipIdx.flatMap (fun p => clauseEdges N ψ.length p.1 p.2))

/-- The relation identifying edge entries with the same endpoints. -/
def sameEnds (a b : ℕ × ℕ × ℕ) : Bool := decide ((a.1, a.2.1) = (b.1, b.2.1))

/-- The D-3GMOP instance of Lemma 3.16 for a formula `ψ` whose variables are below `N`. -/
def gadget (x : ℕ × CNF ℕ) : Problem.Instance where
  n₁ := x.1 + 2 * x.2.length
  n₂ := x.1 + 2 * x.2.length
  edges := (gadgetEdges x.1 x.2).eraseDupsBy sameEnds
  den := 2
  qNum := x.1 + 2 * x.2.length
  qDen := x.1 + 3 * x.2.length

/-- Clause `j` of `χ`, with the literal at position `i` on variable `k` replaced by the copy
`k * B + 3 j + i`. -/
def splitClauses (B : ℕ) (χ : CNF ℕ) : CNF ℕ :=
  χ.zipIdx.map (fun p => p.1.zipIdx.map (fun q => (q.1.1 * B + 3 * p.2 + q.2, q.1.2)))

/-- The successor of copy `s` in the cycle of copies `0, …, B - 1`. -/
def cyc (B s : ℕ) : ℕ := if s + 1 = B then 0 else s + 1

/-- The implication cycles `k * B + s → k * B + cyc B s` for `k < K`, `s < B`. -/
def cycleClauses (K B : ℕ) : CNF ℕ :=
  (List.range K).flatMap (fun k => (List.range B).map
    (fun s => [(k * B + s, false), (k * B + cyc B s, true)]))

/-- Occurrence splitting of a formula with variables below `K`: the number of variables of the
result (plus one) and the result. -/
def split (K : ℕ) (χ : CNF ℕ) : ℕ × CNF ℕ :=
  (K * (3 * χ.length) + 1, splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length))

/-- A fixed no-instance (its threshold is `0`). -/
def badInstance : Problem.Instance := ⟨0, 0, [], 1, 0, 1⟩

/-- The reduction from 3SAT to D-3GMOP. -/
def reduce (φ : CNF ℕ) : Problem.Instance :=
  if φ.all (fun c => decide (c.length ≤ 3)) then gadget (split φ.vars.length φ.compact)
  else badInstance

end Proof
