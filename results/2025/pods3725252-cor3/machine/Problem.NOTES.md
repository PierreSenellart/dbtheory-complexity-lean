# Notes on Problem.lean

The formalized problem is **MCS Assessment** (Problem 4 of Buzzega, Conte, Kobayashi, Kurita,
Punzi, *The Complexity of Maximal Common Subsequence Enumeration*, PODS 2025). It is restricted to
the instances that Corollary 3 considers, namely those with `z = O(n)`, where `n` is the maximum
length of an input string.

## Correspondence with the paper

| Lean declaration | Paper |
|---|---|
| `Str` (`List ℕ`) | A string, i.e. an element of `Σ*` (Section 2, Preliminaries). |
| `Instance` (`strings : Finset Str`, `z : ℤ`) | Problem 4: "Given a set S of strings and an integer z". |
| `IsCommonSubseq S X` | Section 2: "X is a common subsequence of S if for any 1 ≤ i ≤ k, Sᵢ contains X as a subsequence". Mathlib's `List.Sublist X T` is the paper's subsequence relation, which uses an increasing arrangement `δ₁ < … < δ_|X|`. |
| `IsMCS S X` | Section 2: "If any supersequence of X is not common subsequence of S, X is an MCS of S". Read as: X is a common subsequence, and every common subsequence that is a supersequence of X equals X. The paper also states this in the Introduction: S is not a subsequence of any other common subsequence. |
| `maxLen S` | `n`, "the maximum length of an input string" (Corollary 3, Table 1). |
| `size` | Size of the input: the strings (total length ‖S‖, with each symbol written in binary) plus the binary length of `z`. |
| `IsYes I` | Problem 4: "whether or not the number of maximal common subsequences in S is more than z", together with the Corollary 3 restriction `z = O(n)`. |

## Modeling choices

1. **Restriction `z = O(n)` modeled as `z ≤ n`.** An asymptotic bound `z = O(n)` is not a property
   of a single instance, so a constant has to be fixed. I chose the constant 1, so the condition is
   `z ≤ maxLen S`. The constant 1 is enough for the instances in the paper's argument: they have
   `z = |Z(φ)| = v`, and `S₀` alone already has length `2v`. As the task requires, this condition
   is a conjunct of `IsYes` and is not a constraint on `Instance`. An input with `z > n` is
   therefore a no-instance.
2. **"More than z" MCSs.** This is stated as: there exists a finite set `F` of pairwise distinct
   strings, each an MCS of `S`, with `z < |F|`. This is equivalent to "the number of MCSs of S is
   greater than z", and it needs no separate finiteness argument for the set of MCSs.
3. **`z` is an integer (`ℤ`).** The paper says "an integer z", so negative values are allowed. A
   negative `z` that satisfies `z ≤ n` is a yes-instance exactly when "number of MCSs > z" holds,
   which is always true (take `F = ∅`).
4. **Alphabet.** The alphabet is not fixed or bounded in the paper; the Section 3 reduction uses
   `2v` symbols. Symbols are natural numbers, and the alphabet is not a separate part of the
   input. This does not change which strings are MCSs: a common subsequence of a nonempty `S` only
   uses symbols that occur in `S`.
5. **Set of strings.** `S` is a `Finset` of strings, matching "a set S of strings". The paper does
   not require `S` to be nonempty, so the empty set is allowed. In that case every string is a
   common subsequence and no MCS exists; the count is 0.
6. **`n` when S is empty.** For empty `S`, `n` is taken as 0, the supremum of an empty set of
   lengths.
7. **Size.** The paper only names ‖S‖ (total length). The textbook encoding used here:
   - Each symbol `a` is written in binary with `bits a = ⌊log₂ a⌋ + 1` bits (1 bit for `0`).
   - Each string adds one delimiter.
   - `z` costs one sign bit plus the binary length of `|z|`.

   `z` is a number given in binary, since the paper does not say it is given in unary.
