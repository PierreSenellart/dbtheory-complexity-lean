import Mathlib

/-!
# Another MCS, restricted to instances with |Z| = O(n)

Problem 2 of Buzzega, Conte, Kobayashi, Kurita, Punzi,
"The Complexity of Maximal Common Subsequence Enumeration":
given a set `S` of strings and a set `Z` of maximal common subsequences of `S`,
decide whether there is a maximal common subsequence of `S` that is not in `Z`.

The instances are restricted to those with `|Z| ≤ c · n`, where `n` is the
maximum length of a string of `S` and `c` is the fixed constant `zBoundConst`.
-/

namespace Problem

/-- Strings over an alphabet whose symbols are encoded as natural numbers. -/
abbrev Str : Type := List ℕ

/-- An instance of Another MCS: the set `S` of input strings and the set `Z` of
strings (claimed to be maximal common subsequences of `S`). -/
structure Instance : Type where
  S : Finset Str
  Z : Finset Str
  deriving DecidableEq

/-- `X` is a subsequence of `Y` (Mathlib's `List.Sublist`, `X <+ Y`): there is an
increasing sequence of positions of `Y` spelling out `X`. -/
def IsSubseq (X Y : Str) : Prop := List.Sublist X Y

/-- `X` is a common subsequence of the set of strings `S`: every string of `S`
contains `X` as a subsequence. -/
def IsCommonSubseq (S : Finset Str) (X : Str) : Prop :=
  ∀ T ∈ S, IsSubseq X T

/-- `X` is a maximal common subsequence (MCS) of `S`: it is a common subsequence
of `S`, and no supersequence of `X` other than `X` itself is a common
subsequence of `S`. -/
def IsMCS (S : Finset Str) (X : Str) : Prop :=
  IsCommonSubseq S X ∧ ∀ Y : Str, IsSubseq X Y → IsCommonSubseq S Y → Y = X

/-- `n`, the maximum length of an input string (of a string of `S`);
it is `0` when `S` is empty. -/
def maxLen (S : Finset Str) : ℕ := S.sup List.length

/-- The constant `c` of the restriction `|Z| = O(n)`, made concrete as
`|Z| ≤ c · n`. -/
def zBoundConst : ℕ := 1

/-- Encoding size of a string: one unit per symbol plus the binary length of
each symbol, plus one unit for the string itself. -/
def strSize (w : Str) : ℕ := 1 + (w.map (fun a => 1 + Nat.size a)).sum

/-- Size of an instance: the encoding size of all strings of `S` and of `Z`
(essentially `‖S‖ + ‖Z‖`, with each symbol counted by its binary length). -/
def size (I : Instance) : ℕ :=
  1 + I.S.sum strSize + I.Z.sum strSize

/-- Yes-instances: the input satisfies the promise of the problem (every string
of `Z` is an MCS of `S`) and the restriction `|Z| ≤ c · n`, and there exists an
MCS of `S` that does not belong to `Z`. -/
def IsYes (I : Instance) : Prop :=
  (∀ X ∈ I.Z, IsMCS I.S X) ∧
  I.Z.card ≤ zBoundConst * maxLen I.S ∧
  ∃ X : Str, IsMCS I.S X ∧ X ∉ I.Z

end Problem
