# Notes on Problem.lean

Formalized result: Theorem 1.1 of Buzzega, Conte, Kobayashi, Kurita, Punzi,
"The Complexity of Maximal Common Subsequence Enumeration" ("Another MCS is
NP-complete, even for instances where |Z| = O(n), where n is the maximum length
of an input string"). The problem is **Another MCS** (Problem 2, Section 1.2),
with instances restricted to those where |Z| = O(n).

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `Str` (`List ℕ`) | a string, an element of Σ* (Section 2, Preliminaries). |
| `Instance` (fields `S`, `Z : Finset Str`) | the input of Problem 2: "a set S of strings and a set Z of maximal common subsequences of S". |
| `IsSubseq X Y` (`List.Sublist X Y`) | "Y is a subsequence of X if there is an increasing sequence of integers δ₁ < … < δ_{|Y|} such that X[δ₁]…X[δ_{|Y|}] equals Y" (Section 2; note the argument order: `IsSubseq X Y` means X is a subsequence of Y). |
| `IsCommonSubseq S X` | "X is a common subsequence of S if for any 1 ≤ i ≤ k, Sᵢ contains X as a subsequence" (Section 2). |
| `IsMCS S X` | "If any supersequence of X is not common subsequence of S, X is an MCS of S" (Section 2), read as: X is a common subsequence and no supersequence of X other than X itself is a common subsequence. |
| `maxLen S` | n, "the maximum length of an input string" (Theorem 1.1). |
| `zBoundConst`, the clause `Z.card ≤ zBoundConst * maxLen S` | the restriction |Z| = O(n) of Theorem 1.1. |
| `size` | the input size; the paper uses ‖S‖ = Σ|Sᵢ| (Section 1.2/2) and ‖S‖ + ‖Z‖ for an instance of Another MCS (proof of Theorem 1.5). |
| `IsYes` | "whether there exists a maximal common subsequence of S that is not contained in Z" (Problem 2), together with the promise on Z and the restriction on |Z|. |

## Modeling choices

1. **Alphabet.** The paper fixes an alphabet Σ without bounding its size (the
   reduction uses 2v symbols x₁, x̄₁, …, x_v, x̄_v). Symbols are encoded as
   natural numbers, so strings are `List ℕ`; the alphabet effectively in use is
   the finite set of symbols occurring in the instance.
2. **Sets of strings.** S and Z are sets in the paper; they are `Finset (List ℕ)`.
   S may be empty (then no MCS exists, so the promise forces Z = ∅ and the
   answer is no); the paper does not exclude this degenerate case explicitly.
3. **Promise on Z.** Problem 2 only admits inputs where Z is a set of maximal
   common subsequences of S. As requested, `Instance` carries data only, and
   this condition is the first conjunct of `IsYes`: an input in which some
   string of Z is not an MCS of S is a no-instance.
4. **Restriction |Z| = O(n).** Theorem 1.1 restricts instances to |Z| = O(n),
   with n the maximum length of a string of S. "O(n)" is made concrete with a
   fixed constant: |Z| ≤ c · n with c = `zBoundConst` = 1. The constant is a
   fixed definition, not part of the instance (if c were part of the input, the
   restriction would be vacuous). The paper does not name a constant; the
   value 1 was chosen as the simplest one. Like the promise, the
   restriction is a conjunct of `IsYes`, so inputs violating it are
   no-instances. |Z| is the cardinality of the finite set Z. n is the maximum
   length over the strings of S only ("input strings" = the strings of S); it
   is 0 when S is empty. Since every string of Z is an MCS of S, the strings of
   Z are never longer than n anyway.
5. **"Not contained in Z".** Interpreted as non-membership: X ∉ Z (the answer
   is yes iff the set of MCSs of S is not a subset of Z, matching the argument
   of Section 1.3 about M(S) and Z).
6. **Size.** A string w costs 1 + Σ_{a ∈ w} (1 + bitlength(a)), i.e. its length
   plus the binary length of each symbol plus one separator; the instance size
   is 1 plus the sum over all strings of S and of Z. This is ‖S‖ + ‖Z‖ of the
   paper, up to the logarithmic factor of writing each symbol in binary, as
   required by the convention that numbers are counted by their binary length.
   (`Nat.size 0 = 0`, hence the extra unit per symbol.)
