import Spec
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# The reduction from `#SAT` to the counting problems of Theorem 12: definitions

A CNF formula `φ` with distinct variables `x_0, …, x_{n-1}` is turned into a positive CNF formula
over `m = 2n + n t` variables, `t = n + 1`: `p_j` (column `2j`) stands for `x_j`, `q_j`
(column `1 + 2j`) for `¬x_j`, and `y_{j,s}` (column `2n + (s + t j)`) are auxiliary. Its clauses are
* the clauses of `φ`, with `x_j ↦ p_j` and `¬x_j ↦ q_j`;
* `p_j ∨ q_j`;
* `p_j ∨ y_{j,s}` and `q_j ∨ y_{j,s}`.
A clause is the row of the matrix with ones at its variables (its *support*).
-/

namespace Thm12

open Cslib.Logic.PL

/-- The distinct variables of `φ`. -/
def vs (φ : CNF ℕ) : List ℕ := φ.distinctVars

/-- The number of distinct variables. -/
def nv (φ : CNF ℕ) : ℕ := (vs φ).length

/-- The number of auxiliary variables per variable. -/
def tt (φ : CNF ℕ) : ℕ := nv φ + 1

/-- The number of columns. -/
def mcols (φ : CNF ℕ) : ℕ := nv φ * 2 + nv φ * tt φ

/-- The column of a literal. -/
def litCol (φ : CNF ℕ) (l : Literal ℕ) : ℕ := (if l.2 then 0 else 1) + 2 * (vs φ).idxOf l.1

/-- The support of a clause of `φ`. -/
def clauseSupp (φ : CNF ℕ) (C : Clause ℕ) : List ℕ := C.map (litCol φ)

/-- The supports `{p_j, q_j}`. -/
def pairSupps (n : ℕ) : List (List ℕ) := (List.range n).map fun j => [0 + 2 * j, 1 + 2 * j]

/-- The supports `{p_j, y_{j,s}}` and `{q_j, y_{j,s}}`. -/
def auxSupps (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun j => (List.range (n + 1)).flatMap fun s =>
    [[0 + 2 * j, n * 2 + (s + (n + 1) * j)], [1 + 2 * j, n * 2 + (s + (n + 1) * j)]]

/-- All supports. -/
def supps (φ : CNF ℕ) : List (List ℕ) :=
  φ.map (clauseSupp φ) ++ (pairSupps (nv φ) ++ auxSupps (nv φ))

/-- The 0/1 row with support `S`. -/
def rowOf (m : ℕ) (S : List ℕ) : List Bool := (List.range m).map fun c => S.contains c

/-- The rows of the positive clauses. -/
def posRows (φ : CNF ℕ) : List (List Bool) := (supps φ).map (rowOf (mcols φ))

/-- The instance for the ascending rankings: the clause rows, then a zero row, which is the row of
interest; `k = 1`. -/
def instAsc (φ : CNF ℕ) : Problem.Instance :=
  ⟨mcols φ, posRows φ ++ [List.replicate (mcols φ) false], (posRows φ).length + 1, 1⟩

/-- The instance for `r^dsc_Max`: a zero row, the row of interest, then the clause rows;
`k` is the number of clause rows. -/
def instDsc (φ : CNF ℕ) : Problem.Instance :=
  ⟨mcols φ, List.replicate (mcols φ) false :: posRows φ, 1, (posRows φ).length⟩

/-- The instance for a ranking function. -/
def inst : Problem.Param → CNF ℕ → Problem.Instance
  | .maxDsc => instDsc
  | _ => instAsc

/-- The recovery map for the ascending rankings. -/
def postAsc (p : CNF ℕ × ℕ) : ℕ := p.2 % 2 ^ tt p.1

/-- The recovery map for `r^dsc_Max`. -/
def postDsc (p : CNF ℕ × ℕ) : ℕ := (2 ^ mcols p.1 - p.2) % 2 ^ tt p.1

/-- The recovery map for a ranking function. -/
def post : Problem.Param → CNF ℕ × ℕ → ℕ
  | .maxDsc => postDsc
  | _ => postAsc

end Thm12
