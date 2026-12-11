# Notes on Problem.lean

Source: full version, Section 9.3 of the appendix (text in `paper/full-version.txt`, around
"We call this problem p-Boolean Matrix Column Flipping"), immediately before Proposition 9.1
("p-BMCF is NP-complete, for every integer p ⩾ 0"). Paper definition: *Fix an integer p ⩾ 0.
The input is a Boolean matrix B of dimension m × n and an integer ℓ ⩽ n. Is there a set
T ⊆ {1,…,n} with |T| ⩽ ℓ such that, after flipping every column of B whose index is in T, the
weight of at least m − p rows of the resulting matrix is at most |T| − 1?* (flipping a column
swaps 0s and 1s in it; the weight of a row is its number of 1s).

## Definitions

- `Param := ℕ` — the fixed integer p ⩾ 0 (the paper restricts p to be non-negative, so ℕ).
- `Instance` — the pair (B, ℓ): `rows : List (List Bool)` is B given row by row (`true` = 1),
  so m = `rows.length`; `numCols` is n; `ell : ℤ` is ℓ.
- `size` — one unit per matrix entry (m·n bits for a well-formed matrix), plus one unit per
  row (row separators, so that m counts even when n = 0), plus the binary length of n
  (`Nat.size`), plus the binary length of ℓ (one sign bit + `Nat.size |ℓ|`).
- `flippedWeight T r` — the weight of row r after flipping the columns in T.
- `numLightRows T rows` — the number of rows whose weight after flipping the columns in T is
  at most |T| − 1.
- `IsYes p I` — the yes-instances of p-BMCF.

## Modeling choices

- **Well-formedness in `IsYes`.** The instance carries data only. That B is an m × n matrix
  (every row has length n = `numCols`) and the paper's input restriction ℓ ⩽ n are both
  conjuncts of `IsYes`; an input violating either is a no-instance.
- **n is stored explicitly** so that the dimension is determined even when m = 0.
- **ℓ is an integer (`ℤ`)**, as in the paper ("an integer ℓ ⩽ n"). A negative ℓ simply gives
  a no-instance (no T with |T| ⩽ ℓ).
- **Column indices** are 0-based (`Fin n`) instead of the paper's {1,…,n}; this is a mere
  renaming.
- **Arithmetic without truncation.** "weight ⩽ |T| − 1" is written `weight + 1 ≤ |T|`, and
  "at least m − p rows" is written `m ≤ (#rows) + p`, so that natural-number truncated
  subtraction plays no role (e.g. when |T| = 0 no row qualifies; when p ⩾ m the condition is
  trivially met, as with integer m − p ⩽ 0).
- **Rows are counted with multiplicity** (B is a matrix, so identical rows are distinct rows).
