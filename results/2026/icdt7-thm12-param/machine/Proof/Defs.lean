import Spec
import CslibFrontier.Computability.Complexity.CookLevin.Counting

/-!
# The reduction from `#SAT` to `EXP⟨r, e^k_top⟩`

Given a CNF formula `φ` with distinct variables `v₀, …, v_{n-1}` (in order of first occurrence),
the matrix has `m = 1 + n + n + n·t` columns, `t = n + 1`: a column `d`, columns `x_i` and `y_i`
(the positive and negative literal of `v_i`), and gadget columns `z_{i,j}` (`j < t`). Its rows
are the incidence vectors of the clauses of the positive CNF formula

`d ∧ ⋀_{C ∈ φ} C[v_i ↦ x_i, ¬v_i ↦ y_i] ∧ ⋀_i (x_i ∨ y_i) ∧ ⋀_{i,j} (x_i ∨ z_{i,j}) ∧ (y_i ∨ z_{i,j})`,

preceded by `k - 1` zero rows and followed by one zero row, as in Lemma 14 of the paper.
-/

namespace Red

open Cslib.Logic.PL

def vs (φ : CNF ℕ) : List ℕ := φ.distinctVars

def nv (φ : CNF ℕ) : ℕ := (vs φ).length

def tw (φ : CNF ℕ) : ℕ := nv φ + 1

def nc (φ : CNF ℕ) : ℕ := 1 + (nv φ + (nv φ + nv φ * tw φ))

def clauseEntry (φ : CNF ℕ) (C : Clause ℕ) (c : ℕ) : Bool :=
  if 1 ≤ c ∧ c ≤ nv φ then C.contains ((vs φ).getD (c - 1) 0, true)
  else if nv φ + 1 ≤ c ∧ c ≤ nv φ + nv φ then C.contains ((vs φ).getD (c - 1 - nv φ) 0, false)
  else false

def clauseRow (φ : CNF ℕ) (C : Clause ℕ) : List Bool := (List.range (nc φ)).map (clauseEntry φ C)

def dRow (φ : CNF ℕ) : List Bool := (List.range (nc φ)).map (fun c => c == 0)

def varRow (φ : CNF ℕ) (i : ℕ) : List Bool :=
  (List.range (nc φ)).map (fun c => c == 1 + i || c == 1 + (nv φ + i))

def gadRow (φ : CNF ℕ) (i j : ℕ) (b : Bool) : List Bool :=
  (List.range (nc φ)).map (fun c => (if b then c == 1 + i else c == 1 + (nv φ + i)) ||
    c == 1 + (nv φ + (nv φ + (j + tw φ * i))))

def zeroRow (φ : CNF ℕ) : List Bool := (List.range (nc φ)).map (fun _ => false)

def gadPair (φ : CNF ℕ) (i j : ℕ) : List (List Bool) := [gadRow φ i j true, gadRow φ i j false]

def gadRowsI (φ : CNF ℕ) (i : ℕ) : List (List Bool) := (List.range (tw φ)).flatMap (gadPair φ i)

def gadRows (φ : CNF ℕ) : List (List Bool) := (List.range (nv φ)).flatMap (gadRowsI φ)

def clauseRows (φ : CNF ℕ) : List (List Bool) :=
  dRow φ :: (φ.map (clauseRow φ) ++ ((List.range (nv φ)).map (varRow φ) ++ gadRows φ))

def matrix (k : ℕ) (φ : CNF ℕ) : List (List Bool) :=
  List.replicate (k - 1) (zeroRow φ) ++ (clauseRows φ ++ [zeroRow φ])

def reduce (k : ℕ) (φ : CNF ℕ) : Problem.Instance := ⟨matrix k φ, (matrix k φ).length⟩

def pairBits (l : List Bool) : List Bool := l.flatMap (fun b => [true, b])

def flatEnc (M : List (List Bool)) : List Bool :=
  (M.flatMap (fun row => pairBits row ++ [false, false]) ++ [false, true]) ++ pairBits M.length.bits

/-- The recovery map: the number of satisfying assignments of `φ` is the count of the
instance modulo `2 ^ (n + 1)`, with `n` the number of variables of `φ`. -/
def post (p : CNF ℕ × ℕ) : ℕ := p.2 % 2 ^ (p.1.vars.toFinset.card + 1)

end Red
