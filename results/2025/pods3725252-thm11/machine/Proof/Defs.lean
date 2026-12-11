import Spec
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

/-!
# Definitions for the proof of Theorem 1.1

Executable definitions used by the verifier (NP membership) and by the reduction from EU3SAT
(the paper's reduction from 3-SAT, Section 3).

## The reduction

A formula `φ` (exactly three distinct variables per clause) is first renamed: its variables are
numbered `0, …, v - 1` by first occurrence (`CNF.distinctVars`), and two unit clauses on the fresh
variables `v` and `v + 1` are appended, so that no variable occurs in every clause (the paper's
assumption "no variable appears in every clause"). With `N = v + 2` variables, the literal `x_k`
is the symbol `2k` and `x̄_k` the symbol `2k + 1`, and

* `S0 N = x_0 x̄_0 … x_{N-1} x̄_{N-1}` (the paper's `S_0`);
* `RR N = x_{N-1} x̄_{N-1} … x_0 x̄_0` (the paper's `R`);
* `SC N c = B_0 R B_1 R … R B_{N-1}`, where `B_k` is the literal of `c` on variable `k`, if any
  (the paper's `S_i = R^{α-1} ℓ₁ R^{β-α} ℓ₂ R^{γ-β} ℓ₃ R^{v-γ}`);
* `Zstr N i` is `S0 N` with `x_i x̄_i` removed (the paper's `Z_i`).

Each clause string is prefixed by a distinct fresh symbol `2N + j` that does not occur in `S0 N`;
this does not change the common subsequences, and makes the list of strings strictly increasing
in lexicographic order, so that it is literally the sorted list used by `Spec.enc`.
-/

open Cslib.Logic.PL Cslib.Complexity

namespace AMCS

/-! ### Subsequence test -/

/-- One greedy step of the subsequence test. -/
def subStep (rem : List ℕ) (a : ℕ) : List ℕ :=
  if rem.headD 0 = a ∧ rem ≠ [] then rem.tail else rem

/-- Greedy subsequence test: `isSub X T` iff `X` is a subsequence of `T`. -/
def isSub (X T : List ℕ) : Bool := (T.foldl subStep X).isEmpty

/-- `X` is a subsequence of every string of the list. -/
def isCommonB (Sl : List (List ℕ)) (X : List ℕ) : Bool := Sl.all (fun T => isSub X T)

/-- `X` is a maximal common subsequence: it is a common subsequence, the list is nonempty, and no
insertion of a symbol of the first string gives a common subsequence. -/
def isMCSB (Sl : List (List ℕ)) (X : List ℕ) : Bool :=
  !Sl.isEmpty && isCommonB Sl X &&
    (List.range (X.length + 1)).all (fun k => (Sl.headD []).all (fun a =>
      !isCommonB Sl (X.take k ++ a :: X.drop k)))

/-- The check of the verifier, on the sorted lists of strings of `S` and of `Z` and a candidate
witness `X`. -/
def checkL (p : (List (List ℕ) × List (List ℕ)) × List ℕ) : Bool :=
  p.1.2.all (isMCSB p.1.1) &&
    (decide (p.1.2.length = 0) || p.1.1.any (fun T => decide (p.1.2.length ≤ T.length))) &&
    isMCSB p.1.1 p.2 && !decide (p.2 ∈ p.1.2)

/-- The check of the verifier on an instance and a witness. -/
def check (p : Problem.Instance × List ℕ) : Bool :=
  checkL ((Spec.sortedList p.1.S, Spec.sortedList p.1.Z), p.2)

/-! ### The reduction -/

/-- The symbol of a literal: `2k` for `x_k`, `2k + 1` for `x̄_k`. -/
def sym (l : ℕ × Bool) : ℕ := 2 * l.1 + (if l.2 then 0 else 1)

/-- The two literals of variable `k`. -/
def pair (k : ℕ) : List ℕ := [2 * k, 2 * k + 1]

/-- The paper's `S_0`. -/
def S0 (N : ℕ) : List ℕ := (List.range N).flatMap pair

/-- The paper's `R`. -/
def RR (N : ℕ) : List ℕ := (List.range N).reverse.flatMap pair

/-- The literals of the clause `c` on variable `k`. -/
def block (c : List (ℕ × Bool)) (k : ℕ) : List ℕ := (c.filter (fun l => l.1 = k)).map sym

/-- `b₀ sep b₁ sep … sep bₙ`. -/
def interR (sep : List ℕ) (bs : List (List ℕ)) : List ℕ :=
  bs.headD [] ++ bs.tail.flatMap (fun b => sep ++ b)

/-- The string of a clause. -/
def SC (N : ℕ) (c : List (ℕ × Bool)) : List ℕ := interR (RR N) ((List.range N).map (block c))

/-- The paper's `Z_i`. -/
def Zstr (N i : ℕ) : List ℕ := ((List.range N).filter (fun k => k ≠ i)).flatMap pair

/-- The strings of `S`, with the fresh prefixes of the clause strings. -/
def Slist (N : ℕ) (ψ : List (List (ℕ × Bool))) : List (List ℕ) :=
  S0 N :: ψ.zipIdx.map (fun p => (2 * N + p.2) :: SC N p.1)

/-- The strings of `Z`, in increasing lexicographic order. -/
def Zlist (N : ℕ) : List (List ℕ) := (List.range N).reverse.map (Zstr N)

/-- Renaming of the variables by first occurrence, and the two padding clauses. -/
def rename (φ : CNF ℕ) : List (List (ℕ × Bool)) :=
  φ.map (fun c => c.map (fun l => (φ.distinctVars.idxOf l.1, l.2))) ++
    [[(φ.distinctVars.length, true)], [(φ.distinctVars.length + 1, true)]]

/-- The reduction, on lists of strings. Formulas failing the syntax test go to `(∅, ∅)`. -/
def gred (φ : CNF ℕ) : List (List ℕ) × List (List ℕ) :=
  if EUThreeSAT.syntaxCheck φ then
    (Slist (φ.distinctVars.length + 2) (rename φ), Zlist (φ.distinctVars.length + 2))
  else ([], [])

/-- The reduction. -/
def fred (φ : CNF ℕ) : Problem.Instance := ⟨(gred φ).1.toFinset, (gred φ).2.toFinset⟩

end AMCS
