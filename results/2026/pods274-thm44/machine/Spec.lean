import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 4.4: Bag-Set Maximization Decision is NP-complete

An encoding `Spec.enc` of the instances `(D, Dr, θ, τ)` of Bag-Set Maximization Decision as
bit strings, built from the library's standard encodings (`encNat` for binary numbers,
`encPair` for pairs, `encList` for lists), with finite sets written as the lexicographically
sorted list of the encodings of their elements. The encoding length and `Problem.size` are
polynomially related (`Spec.enc_length_le`, `Spec.size_le_enc`).

`MainStatement` states Theorem 4.4 of "A Unifying Algorithm for Hierarchical Queries": for
every non-hierarchical self-join-free Boolean conjunctive query `Q`, the set of yes-instances
of Bag-Set Maximization Decision for `Q` is NP-complete with respect to `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A finite set of elements of `α` encoded through an encoding `e` of its elements: the
words `e x`, for `x` in the set, sorted in lexicographic order (`false < true`, a proper
prefix first), each framed and concatenated (`encList encBits`). -/
def encFinsetBy {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h₁ : (s.map e).sort (· ≤ ·) = (t.map e).sort (· ≤ ·) := (encList encBits).injective h
    have h₂ : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), ← Finset.sort_toFinset (t.map e) (· ≤ ·),
        h₁]
    exact (Finset.map_inj).1 h₂⟩

/-- A (variable, value) pair of a tuple: both numbers in binary (`encNat`), the first framed. -/
abbrev encEntry : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- The graph of a tuple, a finite set of (variable, value) pairs, as the sorted list of the
encodings of its pairs. -/
def encTuple : Finset (ℕ × ℕ) ↪ List Bool := encFinsetBy encEntry

/-- A fact `R_i(x)`: the relation symbol `i` in binary (framed), followed by the tuple. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat encTuple

/-- A database, a finite set of facts, as the sorted list of the encodings of its facts. -/
def encDatabase : Problem.Database ↪ List Bool := encFinsetBy encFact

/-- The four fields `(D, Dr, θ, τ)` of an instance as a right-nested tuple: the two
databases (framed), then `θ` (framed) and `τ` in binary. -/
abbrev encFields : Problem.Database × Problem.Database × ℕ × ℕ ↪ List Bool :=
  encPair encDatabase (encPair encDatabase (encPair encNat encNat))

/-- The encoding of an instance `(D, Dr, θ, τ)` of Bag-Set Maximization Decision: the
encoding `encFields` of the tuple of its fields. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encFields (i.D, i.Dr, i.θ, i.τ), fun i j h => by
    have h' := encFields.injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h'
    cases i; cases j
    simp_all⟩

/-! ### Length of the encoding -/

lemma length_encNat (n : ℕ) : (encNat n).length = (Nat.digits 2 n).length := by
  simp [Nat.digits_two_eq_bits]

lemma length_encNat_le_numBits (n : ℕ) : (encNat n).length ≤ Problem.numBits n := by
  rw [length_encNat, Problem.numBits]; exact le_max_right _ _

lemma numBits_le_length_encNat (n : ℕ) : Problem.numBits n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.numBits]; omega

lemma one_le_numBits (n : ℕ) : 1 ≤ Problem.numBits n := le_max_left _ _

lemma length_encFinsetBy {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinsetBy e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList, ← Finset.sum_map s e (fun w => 2 * w.length + 1),
    Finset.sum_eq_multiset_sum, ← Finset.sort_eq (s.map e) (· ≤ ·), Multiset.map_coe,
    Multiset.sum_coe]
  rfl

lemma length_encTuple (t : Finset (ℕ × ℕ)) :
    (encTuple t).length =
      ∑ p ∈ t, (2 * (2 * (encNat p.1).length + 1 + (encNat p.2).length) + 1) := by
  simp only [encTuple, length_encFinsetBy, length_encPair]

lemma length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * (encNat f.1).length + 1 + (encTuple f.2).length := by
  simp only [encFact, length_encPair]

lemma length_encDatabase (D : Problem.Database) :
    (encDatabase D).length = ∑ f ∈ D, (2 * (encFact f).length + 1) := by
  simp only [encDatabase, length_encFinsetBy]

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encDatabase i.D).length + 1 +
      (2 * (encDatabase i.Dr).length + 1 + (2 * (encNat i.θ).length + 1 + (encNat i.τ).length)) := by
  change (encFields (i.D, i.Dr, i.θ, i.τ)).length = _
  simp only [encFields, length_encPair]

lemma length_encTuple_le (t : Finset (ℕ × ℕ)) :
    (encTuple t).length ≤ 7 * ∑ p ∈ t, (Problem.numBits p.1 + Problem.numBits p.2) := by
  rw [length_encTuple, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := length_encNat_le_numBits p.1
  have := length_encNat_le_numBits p.2
  have := one_le_numBits p.1
  have := one_le_numBits p.2
  omega

lemma length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 7 * Problem.factSize f := by
  rw [length_encFact, Problem.factSize]
  have := length_encTuple_le f.2
  have := length_encNat_le_numBits f.1
  have := one_le_numBits f.1
  omega

lemma one_le_factSize (f : Problem.Fact) : 1 ≤ Problem.factSize f := by
  have := one_le_numBits f.1
  rw [Problem.factSize]; omega

lemma length_encDatabase_le (D : Problem.Database) :
    (encDatabase D).length ≤ 15 * Problem.databaseSize D := by
  rw [length_encDatabase, Problem.databaseSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have := length_encFact_le f
  have := one_le_factSize f
  omega

lemma factSize_le_length_encFact (f : Problem.Fact) : Problem.factSize f ≤ (encFact f).length := by
  rw [length_encFact, Problem.factSize, length_encTuple]
  have := numBits_le_length_encNat f.1
  have : ∑ p ∈ f.2, (Problem.numBits p.1 + Problem.numBits p.2) ≤
      ∑ p ∈ f.2, (2 * (2 * (encNat p.1).length + 1 + (encNat p.2).length) + 1) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have := numBits_le_length_encNat p.1
    have := numBits_le_length_encNat p.2
    omega
  omega

lemma databaseSize_le_length_encDatabase (D : Problem.Database) :
    Problem.databaseSize D ≤ (encDatabase D).length := by
  rw [length_encDatabase, Problem.databaseSize]
  refine Finset.sum_le_sum fun f _ => ?_
  have := factSize_le_length_encFact f
  omega

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := length_encDatabase_le i.D
  have := length_encDatabase_le i.Dr
  have := length_encNat_le_numBits i.θ
  have := length_encNat_le_numBits i.τ
  omega

/-- The size of an instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := databaseSize_le_length_encDatabase i.D
  have := databaseSize_le_length_encDatabase i.Dr
  have := numBits_le_length_encNat i.θ
  have := numBits_le_length_encNat i.τ
  omega

end Spec

/-- **Theorem 4.4.** For every non-hierarchical self-join-free Boolean conjunctive query `Q`,
Bag-Set Maximization Decision for `Q` is NP-complete, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
