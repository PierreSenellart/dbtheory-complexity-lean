import Problem

/-! Definitions of the one-query reduction from the 0/1 permanent. -/

namespace Thm16

/-- Entry `(i, j)` of the 0/1 table `A`. -/
def edge (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false

/-- Adjacency of vertex `v` (row vertices `0..n-1`, column vertices `n..2n-1`) with its partner
`w` on the other side. -/
def edgeV (A : List (List Bool)) (v w : ℕ) : Bool :=
  if v < A.length then edge A v w else edge A w (v - A.length)

/-- Number of copies of each block. -/
def kk (n : ℕ) : ℕ := n * n + 2
/-- Number of blocks: `2n` base blocks, `2n²` pad blocks, `n²` slot blocks. -/
def nb (n : ℕ) : ℕ := 2 * n + 2 * n * n + n * n
/-- Number of main columns. -/
def mm (n : ℕ) : ℕ := nb n * kk n
/-- Number of `Y` columns (and rows). -/
def pp (n : ℕ) : ℕ := 2 * mm n + 2 * n + 10
/-- Number of test rows. -/
def MM (n : ℕ) : ℕ := 2 * n + pp n
/-- Number of rows. -/
def NN (n : ℕ) : ℕ := 3 * MM n + 1
/-- Number of columns. -/
abbrev WW (n : ℕ) : ℕ := mm n + pp n

/-- Whether block `b` belongs to the clause of vertex `v`. -/
def inC (A : List (List Bool)) (v b : ℕ) : Bool :=
  if b < 2 * A.length then b == 2 * A.length - 1 - v
  else if b < 2 * A.length + 2 * A.length * A.length then
    (b - 2 * A.length) / A.length == v && !edgeV A v ((b - 2 * A.length) % A.length)
  else
    edge A ((b - 2 * A.length - 2 * A.length * A.length) / A.length)
        ((b - 2 * A.length - 2 * A.length * A.length) % A.length) &&
      (v == (b - 2 * A.length - 2 * A.length * A.length) / A.length ||
        v == A.length + (b - 2 * A.length - 2 * A.length * A.length) % A.length)

/-- Entry `(i, c)` of the query matrix. -/
def entry (A : List (List Bool)) (i c : ℕ) : Bool :=
  if i < 4 * A.length then
    (i % 2 == 0 && (decide (c < mm A.length) && inC A (i / 2) (c / kk A.length)))
  else if i < 4 * A.length + 1 then false
  else if i < 4 * A.length + 1 + 2 * pp A.length then
    ((i - 4 * A.length - 1) % 2 == 0 &&
      c == mm A.length + pp A.length - 1 - (i - 4 * A.length - 1) / 2)
  else false

/-- The query matrix (for `r^asc_Max`, `r_Sum`, `r_Lex`). -/
def query (A : List (List Bool)) : List (List Bool) :=
  (List.range (NN A.length)).map fun i => (List.range (WW A.length)).map fun c => entry A i c

/-- Whether the ranking is by `Max`. -/
def isMax : Problem.Param → Bool
  | .maxAsc => true
  | .maxDsc => true
  | _ => false

/-- The value of the effect when some clause is falsified. -/
def K1 (q : Problem.Param) (n : ℕ) : ℕ := 2 * MM n + 1 + (if isMax q then 0 else pp n)
/-- The value of the effect when all clauses are satisfied. -/
def K2 (q : Problem.Param) (n : ℕ) : ℕ := 2 * MM n - (if isMax q then 0 else 2 * n)

/-- The recovery map. -/
def post (q : Problem.Param) (x : List (List Bool) × ℕ) : ℕ :=
  ((K1 q x.1.length * 2 ^ mm x.1.length - x.2 / (2 ^ pp x.1.length - 1)) /
      (K1 q x.1.length - K2 q x.1.length) / (2 ^ kk x.1.length - 1) ^ x.1.length) %
    (2 ^ kk x.1.length - 1)

end Thm16
