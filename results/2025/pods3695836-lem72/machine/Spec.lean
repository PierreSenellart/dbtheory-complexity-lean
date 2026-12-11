import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the instances of the problem of Lemma 7.2 as bit strings

An instance `I : Problem.Instance` is encoded as the tuple `(I.R, I.S1, I.S2, I.target)` with the
library's framed pair encoding `Turing.MultiTapeTM.encPair`:
* a natural number is written in binary, least significant bit first (`encNat`, i.e. `Nat.bits`;
  `0` is the empty word);
* a tuple of natural numbers is a right-nested `encPair` of these binary words;
* a finite set of tuples is the list of the codes of its elements, in increasing lexicographic
  order of these codes (`List Bool` ordered with `false < true`), each element framed
  (`encFinset`);
* the target multiset is the list `I.target` of its `(numerator, denominator)` pairs, in the given
  order, encoded by `encList`.

See `Spec.NOTES.md`.
-/

open Turing.MultiTapeTM

namespace Spec

/-- A finite set encoded as the concatenation of the framed codes of its elements, listed in
increasing lexicographic order of their codes. -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h1 : (s.map e).sort (· ≤ ·) = (t.map e).sort (· ≤ ·) := (encList encBits).injective h
    have h2 : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), h1, Finset.sort_toFinset]
    exact Finset.map_injective e h2⟩

/-- A pair of natural numbers: the framed binary code of the first component followed by the
binary code of the second one. Used for the facts of `S₁` and `S₂` and for the elements of the
target multiset. -/
def encPairNat : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- A fact `R(a, b, n/d)`, given as the quadruple `(a, b, n, d)`: the framed binary codes of
`a`, `b` and `n` followed by the binary code of `d`. -/
def encQuad : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))

/-- The fields of an instance, as a tuple. -/
def toTuple :
    Problem.Instance ↪ Finset (ℕ × ℕ × ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × List (ℕ × ℕ) :=
  ⟨fun I => (I.R, I.S1, I.S2, I.target), fun I J h => by
    cases I; cases J; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl⟩

/-- The encoding of the fields `(R, S1, S2, target)` of an instance. -/
def encTuple :
    Finset (ℕ × ℕ × ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encFinset encQuad) (encPair (encFinset encPairNat)
    (encPair (encFinset encPairNat) (encList encPairNat)))

/-- The encoding of instances: the tuple `(R, S1, S2, target)` of the fields encoded by
`encTuple`. -/
def enc : Problem.Instance ↪ List Bool := toTuple.trans encTuple

/-! ### Length of the encoding -/

lemma length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ a ∈ s, (2 * (e a).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList]
  have h : (((s.map e).sort (· ≤ ·)).map fun w => 2 * (encBits w).length + 1).sum =
      ((((s.map e).sort (· ≤ ·) : List (List Bool)) : Multiset (List Bool)).map
        fun w => 2 * (encBits w).length + 1).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [h, Finset.sort_eq, ← Finset.sum_eq_multiset_sum, Finset.sum_map]
  rfl

lemma length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

lemma size_le_bits (n : ℕ) : n.size ≤ Problem.bits n := le_max_right _ _

lemma bits_le_size (n : ℕ) : Problem.bits n ≤ n.size + 1 := by
  unfold Problem.bits; omega

lemma length_encQuad (f : ℕ × ℕ × ℕ × ℕ) :
    (encQuad f).length =
      2 * f.1.size + 1 + (2 * f.2.1.size + 1 + (2 * f.2.2.1.size + 1 + f.2.2.2.size)) := by
  simp only [encQuad, length_encPair, length_encNat]

lemma length_encPairNat (f : ℕ × ℕ) :
    (encPairNat f).length = 2 * f.1.size + 1 + f.2.size := by
  simp only [encPairNat, length_encPair, length_encNat]

lemma length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ f ∈ I.R, (2 * (encQuad f).length + 1)) + 1 +
      (2 * (∑ f ∈ I.S1, (2 * (encPairNat f).length + 1)) + 1 +
      (2 * (∑ f ∈ I.S2, (2 * (encPairNat f).length + 1)) + 1 +
      (I.target.map fun f => 2 * (encPairNat f).length + 1).sum)) := by
  simp only [enc, encTuple, Function.Embedding.trans_apply, length_encPair, length_encFinset,
    length_encList]
  rfl

lemma list_sum_le_mul {β : Type} (l : List β) (g h : β → ℕ) (k : ℕ) (hgh : ∀ b, g b ≤ k * h b) :
    (l.map g).sum ≤ k * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; have := hgh b; omega

lemma finset_sum_le_mul {β : Type} (s : Finset β) (g h : β → ℕ) (k : ℕ)
    (hgh : ∀ b, g b ≤ k * h b) : ∑ b ∈ s, g b ≤ k * ∑ b ∈ s, h b := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => hgh b

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun I => ?_⟩
  have hR := finset_sum_le_mul I.R (fun f => 2 * (encQuad f).length + 1)
    (fun f => 1 + Problem.bits f.1 + Problem.bits f.2.1 + Problem.bits f.2.2.1 +
      Problem.bits f.2.2.2) 7 fun f => by
    simp only [length_encQuad]
    have := size_le_bits f.1; have := size_le_bits f.2.1
    have := size_le_bits f.2.2.1; have := size_le_bits f.2.2.2
    omega
  have hP : ∀ f : ℕ × ℕ, 2 * (encPairNat f).length + 1 ≤
      4 * (1 + Problem.bits f.1 + Problem.bits f.2) := fun f => by
    simp only [length_encPairNat]
    have := size_le_bits f.1; have := size_le_bits f.2
    omega
  have h1 := finset_sum_le_mul I.S1 _ _ 4 hP
  have h2 := finset_sum_le_mul I.S2 _ _ 4 hP
  have hT := list_sum_le_mul I.target _ _ 4 hP
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨5, 1, fun I => ?_⟩
  have hR := finset_sum_le_mul I.R
    (fun f => 1 + Problem.bits f.1 + Problem.bits f.2.1 + Problem.bits f.2.2.1 +
      Problem.bits f.2.2.2) (fun f => 2 * (encQuad f).length + 1) 5 fun f => by
    simp only [length_encQuad]
    have := bits_le_size f.1; have := bits_le_size f.2.1
    have := bits_le_size f.2.2.1; have := bits_le_size f.2.2.2
    omega
  have hP : ∀ f : ℕ × ℕ, 1 + Problem.bits f.1 + Problem.bits f.2 ≤
      3 * (2 * (encPairNat f).length + 1) := fun f => by
    simp only [length_encPairNat]
    have := bits_le_size f.1; have := bits_le_size f.2
    omega
  have h1 := finset_sum_le_mul I.S1 _ _ 3 hP
  have h2 := finset_sum_le_mul I.S2 _ _ 3 hP
  have hT := list_sum_le_mul I.target _ _ 3 hP
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

end Spec

/-- **Lemma 7.2** (Amezian El Khalfioui and Wijsen, PODS 2024): for every aggregate operator
`F_AGG` with a descending chain, the problem of deciding, given a database instance `db` over
`R(x̲, y, r)`, `S₁(y̲, x)`, `S₂(y̲, x)` and a finite multiset `X` of numbers, whether
`GLB-CQA(g())` returns `F_AGG(X)` on `db`, for `g() := AGG(r) ← R(x, y, r), S₁(y, x), S₂(y, x)`,
is `NL`-hard under logspace many-one reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.LogSpaceHard @Cslib.Complexity.NL Spec.enc {i | Problem.IsYes q i}
