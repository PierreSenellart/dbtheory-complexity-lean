import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of MCS Assessment instances, and the statement of Corollary 3

An instance `⟨S, z⟩` of `Problem.Instance` is encoded as a bit string by:

* listing the strings of `S` in increasing lexicographic order (`Finset.sort`, with Mathlib's
  lexicographic linear order on `List ℕ`), which gives a canonical list for the finite set;
* encoding this list of strings with `encList (encList encNat)`: every symbol in little-endian
  binary (`encNat`), every string as the concatenation of its framed symbols, and the set as the
  concatenation of its framed strings;
* encoding `z` with `encIntBin`, a sign bit followed by the binary magnitude;
* pairing both with `encPair` (framed list of strings, followed by the code of `z`).

`MainStatement` states Corollary 3: MCS Assessment, restricted to instances with `z ≤ n`
(`Problem.IsYes`), is NP-hard under polynomial-time many-one reductions, with respect to `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The strings of a finite set, listed in increasing lexicographic order. -/
def sortedStrings (S : Finset Problem.Str) : List Problem.Str :=
  S.sort (· ≤ ·)

/-- Encoding of a list of strings: each symbol in binary (`encNat`), framed within its string, and
each string framed within the list. -/
def encStrings : List Problem.Str ↪ List Bool :=
  encList (encList encNat)

/-- Encoding of an instance as a pair: the sorted list of strings and the threshold `z`, in binary
sign-magnitude form. -/
def encPairForm : List Problem.Str × ℤ ↪ List Bool :=
  encPair encStrings encIntBin

/-- An instance, as the pair (sorted list of its strings, threshold). -/
def toPair (i : Problem.Instance) : List Problem.Str × ℤ :=
  (sortedStrings i.strings, i.z)

theorem toPair_injective : Function.Injective toPair := by
  rintro ⟨S, z⟩ ⟨S', z'⟩ h
  simp only [toPair, sortedStrings, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : S = S' := by
    rw [← Finset.sort_toFinset S (· ≤ ·), ← Finset.sort_toFinset S' (· ≤ ·), h1]
  subst this; subst h2; rfl

/-- The encoding of MCS Assessment instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPairForm (toPair i), fun _ _ h => toPair_injective (encPairForm.injective h)⟩

theorem enc_apply (i : Problem.Instance) :
    enc i = frame (encStrings (sortedStrings i.strings)) ++ encIntBin i.z := rfl

/-! ### Length of the encoding -/

theorem size_le_log (a : ℕ) : a.size ≤ Nat.log 2 a + 1 :=
  Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) a)

theorem log_le_size (a : ℕ) : Nat.log 2 a ≤ a.size := by
  calc Nat.log 2 a ≤ Nat.log 2 (2 ^ a.size) := Nat.log_mono_right (Nat.lt_size_self a).le
    _ = a.size := Nat.log_pow (by norm_num) _

theorem length_encNat (a : ℕ) : (encNat a).length = a.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encStr (X : Problem.Str) :
    (encList encNat X).length = (X.map fun a => 2 * a.size + 1).sum := by
  rw [length_encList]; simp [Nat.size_eq_bits_len]

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (∑ X ∈ i.strings, (2 * (X.map fun a => 2 * a.size + 1).sum + 1)) + 1
        + (i.z.natAbs.size + 1) := by
  rw [enc_apply, List.length_append, length_frame, length_encIntBin]
  congr 3
  rw [encStrings, length_encList, sortedStrings,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  simp only [length_encStr]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨12, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hsym : ∀ X : Problem.Str, 2 * (X.map fun a => 2 * a.size + 1).sum + 1
      ≤ 6 * (1 + (X.map Problem.bits).sum) := by
    intro X
    have : (X.map fun a => 2 * a.size + 1).sum ≤ (X.map fun a => 3 * Problem.bits a).sum :=
      List.sum_le_sum (fun a _ => by have := size_le_log a; simp only [Problem.bits]; omega)
    rw [List.sum_map_mul_left] at this
    omega
  have hS := Finset.sum_le_sum (s := i.strings) (fun X _ => hsym X)
  rw [← Finset.mul_sum] at hS
  have hz := size_le_log i.z.natAbs
  simp only [Problem.bits] at *
  nlinarith

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have hsym : ∀ X : Problem.Str, 1 + (X.map Problem.bits).sum
      ≤ 2 * (X.map fun a => 2 * a.size + 1).sum + 1 := by
    intro X
    have : (X.map Problem.bits).sum ≤ (X.map fun a => 2 * a.size + 1).sum :=
      List.sum_le_sum (fun a _ => by have := log_le_size a; simp only [Problem.bits]; omega)
    omega
  have hS := Finset.sum_le_sum (s := i.strings) (fun X _ => hsym X)
  have hz := log_le_size i.z.natAbs
  simp only [Problem.bits] at *
  omega

end Spec

/-- **Corollary 3** (Buzzega, Conte, Kobayashi, Kurita, Punzi, PODS 2025): MCS Assessment is
NP-hard, even restricted to instances with `z = O(n)` (here `z ≤ n`, as in `Problem.IsYes`), where
`n` is the maximum length of an input string. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
