import Mathlib

/-!
# MCS Assessment, restricted to thresholds `z = O(n)`

Problem 4 (MCS Assessment) of Buzzega, Conte, Kobayashi, Kurita, Punzi,
"The Complexity of Maximal Common Subsequence Enumeration" (PODS 2025):
given a set `S` of strings and an integer `z`, decide whether the number of
maximal common subsequences (MCSs) of `S` is more than `z`.

Corollary 3 concerns the restriction to instances with `z = O(n)`, where `n` is
the maximum length of an input string. Here this restriction is modelled by the
concrete bound `z ≤ n`, which is part of `IsYes`.

Strings are lists over the alphabet `ℕ` (symbols are natural numbers; the
alphabet is unbounded).
-/

namespace Problem

/-- A string over the (unbounded) alphabet `ℕ`. -/
abbrev Str := List ℕ

/-- An instance: a finite set `S` of strings and an integer threshold `z`. -/
structure Instance where
  /-- The set `S = {S₁, …, S_k}` of input strings. -/
  strings : Finset Str
  /-- The threshold `z`. -/
  z : ℤ

/-- `X` is a common subsequence of the set of strings `S`: every `Sᵢ ∈ S`
contains `X` as a (not necessarily contiguous) subsequence. -/
def IsCommonSubseq (S : Finset Str) (X : Str) : Prop :=
  ∀ T ∈ S, List.Sublist X T

/-- `X` is a maximal common subsequence (MCS) of `S`: it is a common subsequence
of `S`, and no supersequence of `X` other than `X` itself is a common
subsequence of `S`. -/
def IsMCS (S : Finset Str) (X : Str) : Prop :=
  IsCommonSubseq S X ∧ ∀ Y : Str, IsCommonSubseq S Y → List.Sublist X Y → Y = X

/-- `n`: the maximum length of an input string (`0` if there is none). -/
def maxLen (S : Finset Str) : ℕ :=
  S.sup List.length

/-- Length of the binary representation of a natural number
(`1` for the number `0`). -/
def bits (a : ℕ) : ℕ :=
  Nat.log 2 a + 1

/-- Size of an instance: each string is encoded as its list of symbols, each
symbol written in binary, plus one delimiter per string; the threshold `z` is
written in binary with one sign bit. -/
def size (I : Instance) : ℕ :=
  (∑ X ∈ I.strings, (1 + (X.map bits).sum)) + (1 + bits I.z.natAbs)

/-- Yes-instances: the instance respects the restriction `z ≤ n` (our concrete
form of `z = O(n)`, with `n` the maximum length of an input string), and `S`
has more than `z` maximal common subsequences, i.e. there are at least `z + 1`
pairwise distinct MCSs of `S`. -/
def IsYes (I : Instance) : Prop :=
  I.z ≤ (maxLen I.strings : ℤ) ∧
    ∃ F : Finset Str, I.z < (F.card : ℤ) ∧ ∀ X ∈ F, IsMCS I.strings X

end Problem
