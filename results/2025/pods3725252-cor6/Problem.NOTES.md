# Notes on `Problem.lean`

The formalized problem is **MCS Counting** (Problem 5 of the paper, §1.2),
restricted to binary strings as in Corollary 6 ("MCS Counting is #P-complete,
even on binary strings"). Given a set `S` of strings, the problem asks for the
number of maximal common subsequences of `S`.

## Definitions and the paper's definitions they formalize

- `BinString := List Bool`: a binary string, i.e. an element of `Σ*` with
  `|Σ| = 2` (§2, Preliminaries: "If |Σ| = 2, an element in Σ* is called a binary
  string").
- `Instance := List BinString`: the input set of strings
  `S = {S₁, …, S_k}` of Problem 5 (and §2), with every `Sᵢ` binary.
- `IsSubseq Y X` (`List.Sublist Y X`): `Y` is a subsequence of `X` (§2): there
  are positions `δ₁ < ⋯ < δ_|Y|` with `X[δ₁]⋯X[δ_|Y|] = Y` (an "arrangement" of
  `Y` for `X`). Equivalently, `X` is a supersequence of `Y`.
- `IsCommonSubseq S X`: `X` is a common subsequence of `S`, i.e. every `Sᵢ`
  contains `X` as a subsequence (§2).
- `IsMCS S X`: `X` is an MCS (maximal common subsequence) of `S` (§2): `X` is a
  common subsequence, and no supersequence of `X` other than `X` itself is a
  common subsequence of `S`.
- `size S = Σᵢ |Sᵢ| + k`: the paper's total size `‖S‖ = Σᵢ |Sᵢ|` (§2), plus one
  per string (see choices below).
- `count S`: the number of MCSs of `S` (Problem 5). The theorem
  `count_eq_ncard` states `count S = Set.ncard {X | IsMCS S X}`, i.e. that
  `count` is the cardinality of the set of MCSs as defined in the paper.
- Auxiliary: `IsMCSWithin a S X` is `IsMCS` with the supersequences `Y`
  restricted to the subsequences of the string `a`. The theorem
  `isMCS_iff_isMCSWithin` shows it is equivalent to `IsMCS` when `a` is one of
  the strings of `S`. With it, `count` can be written as a computable
  definition: the acceptance script requires `count` to be compilable, and
  `Set.ncard` is not. `not_isMCS_nil` shows that the empty instance has no MCS.

## Modeling choices

1. **Binary alphabet.** The alphabet `Σ` with `|Σ| = 2` is fixed to `Bool`. Any
   two-letter alphabet is the same up to renaming letters, and renaming does not
   change the number of MCSs. No string uses a letter outside the alphabet.
   This is how "on binary strings" in Corollary 6 is captured. The strings in
   the paper's reduction (Theorem 1.2) use the letters `0` and `1`.
2. **Set of strings as a list.** The paper's "set `S = {S₁, …, S_k}`" is
   represented as a `List` of strings, so the order is fixed and duplicates are
   allowed. Neither changes which strings are common subsequences, so the count
   is unaffected. The paper itself indexes the strings as `S₁, …, S_k`.
3. **Proper supersequences in maximality.** The paper says "If any
   supersequence of `X` is not common subsequence of `S`, `X` is an MCS". `X`
   is a supersequence of itself, so this has to mean supersequences different
   from `X`. Hence `IsMCS` requires `Y = X` for every common-subsequence
   supersequence `Y` of `X`.
4. **Empty instance (`k = 0`).** The paper does not discuss `S = ∅`. Under the
   literal definitions, every binary string is a common subsequence, and none is
   maximal, so the set of MCSs is empty and `count [] = 0`. This is a
   consequence of the definitions, not an extra convention. When `k ≥ 1` the set
   of MCSs is finite and nonempty: the empty string is a common subsequence, and
   every common subsequence is a subsequence of `S₁`. So `count` is the actual
   number of MCSs in that case.
5. **Empty strings in the input.** Empty strings are allowed in `S`. If one is
   present, the only MCS is the empty string `ε` (the count is 1).
6. **Size.** The paper measures an instance by `‖S‖ = Σᵢ |Sᵢ|`. Each binary
   symbol takes constant space. I add the number `k` of strings, which counts
   one delimiter per string in a standard encoding, so that instances with many
   empty strings do not get size 0. When no string is empty, this is at most
   `2‖S‖`, so it is the same as `‖S‖` up to a constant factor. No numbers occur
   in an instance, so binary encoding of numbers is not an issue.
7. **No input restrictions.** Corollary 6 places no condition on the input
   beyond the strings being binary, which the type enforces. So no input gets a
   default count of 0. The only case where `count` is 0 is the empty instance in
   item 4, and that value follows from the definitions.
