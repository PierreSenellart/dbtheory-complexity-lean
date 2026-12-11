import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 3.6(2): `WhyMultiplicity_NR[Dat]` is PSPACE-complete in data complexity

An instance of `WhyMultiplicity_NR[Q]` (a database, a tuple and a bag given as a set of pairs) is
encoded as a bit string with the library's encodings: natural numbers in binary (`encNat`),
pairs as a framed first component followed by the second (`encPair`), lists as the
concatenation of their framed elements (`encList`). A finite set is encoded as the list of the
encodings of its elements, sorted in lexicographic order (`encFinset`), so that the encoding of a
set does not depend on any enumeration of it.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A fact `P(c₁, …, cₙ)` as the pair of its predicate name, in binary, and the list of its
constants, each in binary. -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun f => encPair encNat (encList encNat) (f.pred, f.args), fun f g h => by
    have := (encPair encNat (encList encNat)).injective h
    cases f; cases g; simp_all⟩

/-- A finite set as the list of the encodings of its elements, sorted lexicographically and
written with `encList encBits` (each element word framed). -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h1 := congrArg List.toFinset ((encList encBits).injective h)
    simp only [Finset.sort_toFinset] at h1
    exact Finset.map_injective e h1⟩

/-- A pair `(α, k)` of the bag: the fact `α` and its multiplicity `k` in binary. -/
def encBagPair : Problem.Fact × ℕ ↪ List Bool := encPair encFact encNat

/-- The fields of an instance: database, tuple and bag. -/
def encFields : Finset Problem.Fact × List ℕ × Finset (Problem.Fact × ℕ) ↪ List Bool :=
  encPair (encFinset encFact) (encPair (encList encNat) (encFinset encBagPair))

/-- The encoding of an instance `(D, t̄, (D', μ))`: the triple of the encoded database `D`
(a set of facts), the tuple `t̄` (a list of constants in binary), and the bag (a set of pairs
`(α, k)`). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encFields (i.db, i.tuple, i.bag), fun i j h => by
    have := encFields.injective h
    cases i; cases j; simp_all⟩

/-! ## Length of the encoding -/

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

lemma length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList, ((Finset.sort_perm_toList _ _).map _).sum_eq, Finset.sum_map_toList,
    Finset.sum_map]
  rfl

lemma length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * Nat.size f.pred + 1 + (f.args.map fun a => 2 * Nat.size a + 1).sum := by
  change (encPair encNat (encList encNat) (f.pred, f.args)).length = _
  rw [length_encPair, length_encList, length_encNat]
  simp [Nat.size_eq_bits_len]

lemma size_le_numSize (n : ℕ) : Nat.size n ≤ Problem.numSize n := le_max_right _ _

lemma one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := le_max_left _ _

lemma numSize_le (n : ℕ) : Problem.numSize n ≤ 2 * Nat.size n + 1 := by
  unfold Problem.numSize; omega

lemma length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * f.size := by
  rw [length_encFact]
  unfold Problem.Fact.size
  have h1 : (f.args.map fun a => 2 * Nat.size a + 1).sum ≤
      (f.args.map fun a => 3 * Problem.numSize a).sum := by
    apply List.sum_le_sum
    intro a _
    have := size_le_numSize a; have := one_le_numSize a; omega
  have h2 : (f.args.map fun a => 3 * Problem.numSize a).sum =
      3 * (f.args.map Problem.numSize).sum := by
    rw [← List.sum_map_mul_left]
  have := size_le_numSize f.pred
  omega

lemma size_le_length_encFact (f : Problem.Fact) : f.size ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.Fact.size
  have h1 : (f.args.map Problem.numSize).sum ≤
      (f.args.map fun a => 2 * Nat.size a + 1).sum :=
    List.sum_le_sum fun a _ => numSize_le a
  have := numSize_le f.pred
  omega

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encFinset encFact i.db).length + 1 +
      (2 * (encList encNat i.tuple).length + 1 + (encFinset encBagPair i.bag).length) := by
  change (encFields (i.db, i.tuple, i.bag)).length = _
  simp only [encFields, length_encPair]

lemma length_encBagPair (p : Problem.Fact × ℕ) :
    (encBagPair p).length = 2 * (encFact p.1).length + 1 + Nat.size p.2 := by
  simp only [encBagPair, length_encPair, length_encNat]

/-- The encoding is polynomially (in fact linearly) bounded in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 1, fun i => ?_⟩
  rw [length_enc, length_encFinset, length_encFinset, length_encList, pow_one]
  unfold Problem.size
  have hdb : ∑ x ∈ i.db, (2 * (encFact x).length + 1) ≤ ∑ x ∈ i.db, 7 * x.size := by
    apply Finset.sum_le_sum
    intro f _
    have := length_encFact_le f
    have : 1 ≤ f.size := by unfold Problem.Fact.size; omega
    omega
  have htu : (i.tuple.map fun a => 2 * (encNat a).length + 1).sum ≤
      (i.tuple.map fun a => 3 * Problem.numSize a).sum := by
    apply List.sum_le_sum
    intro a _
    have := size_le_numSize a; have := one_le_numSize a
    rw [length_encNat]; omega
  have hbag : ∑ p ∈ i.bag, (2 * (encBagPair p).length + 1) ≤
      ∑ p ∈ i.bag, 15 * (p.1.size + Problem.numSize p.2) := by
    apply Finset.sum_le_sum
    intro p _
    rw [length_encBagPair]
    have := length_encFact_le p.1
    have := size_le_numSize p.2; have := one_le_numSize p.2
    omega
  rw [← Finset.mul_sum] at hdb hbag
  rw [List.sum_map_mul_left] at htu
  omega

/-- The size of an instance is polynomially (in fact linearly) bounded in the length of its
encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, length_encFinset, length_encFinset, length_encList, pow_one, one_mul]
  unfold Problem.size
  have hdb : ∑ x ∈ i.db, x.size ≤ ∑ x ∈ i.db, (2 * (encFact x).length + 1) := by
    apply Finset.sum_le_sum
    intro f _
    have := size_le_length_encFact f
    omega
  have htu : (i.tuple.map Problem.numSize).sum ≤
      (i.tuple.map fun a => 2 * (encNat a).length + 1).sum := by
    apply List.sum_le_sum
    intro a _
    rw [length_encNat]; exact numSize_le a
  have hbag : ∑ p ∈ i.bag, (p.1.size + Problem.numSize p.2) ≤
      ∑ p ∈ i.bag, (2 * (encBagPair p).length + 1) := by
    apply Finset.sum_le_sum
    intro p _
    rw [length_encBagPair]
    have := size_le_length_encFact p.1
    have := numSize_le p.2
    omega
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 3.6(2): for every Datalog query `Q`, `WhyMultiplicity_NR[Q]` is in PSPACE, and for
some Datalog query `Q`, `WhyMultiplicity_NR[Q]` is PSPACE-hard (under polynomial-time
reductions), with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ PSPACE Spec.enc) ∧
  (∃ q, PSPACEHard Spec.enc {i | Problem.IsYes q i})
