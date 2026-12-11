import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Proposition 4.11 (NP-hardness of `RES_set(L)` for a reduced `L` with a gadget)

An instance `(D, k)` of `RES_set(L)` is encoded as a bit string as follows.

* A fact `(v, a, v')` is the word `encFact (v, a, v')`, the framed tuple of the little-endian
  binary representations (`encNat`) of `v`, `a`, `v'`
  (`encPair encNat (encPair encNat encNat)`).
* The database `D` is the list of the words of its facts, sorted in the lexicographic order of
  `List Bool`, each word framed (`encList encBits`).
* The instance is the framed database word followed by the binary representation of `k`
  (`encPair (encList encBits) encNat`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of a fact `(tail, label, head)`: the framed tuple of the binary representations of
its three components. -/
def encFact : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- The words of the facts of an instance, in increasing lexicographic order. -/
def factWords (I : Problem.Instance) : List (List Bool) :=
  (I.facts.map encFact).sort (· ≤ ·)

/-- The raw encoding of an instance: the list of the words of its facts (sorted, each framed),
framed, followed by the binary representation of `k`. -/
def encRaw (I : Problem.Instance) : List Bool :=
  encPair (encList encBits) encNat (factWords I, I.k)

lemma factWords_nodup (I : Problem.Instance) : (factWords I).Nodup :=
  Finset.sort_nodup _ _

lemma factWords_toFinset (I : Problem.Instance) :
    (factWords I).toFinset = I.facts.map encFact :=
  Finset.sort_toFinset _ _

lemma encRaw_injective : Function.Injective encRaw := by
  intro I J h
  have h' := (encPair (encList encBits) encNat).injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hw, hk⟩ := h'
  have hf : I.facts.map encFact = J.facts.map encFact := by
    rw [← factWords_toFinset, ← factWords_toFinset, hw]
  have hf' := Finset.map_injective encFact hf
  cases I; cases J
  simp_all

/-- The encoding of the instances of `RES_set(L)` as bit strings. -/
def enc : Problem.Instance ↪ List Bool := ⟨encRaw, encRaw_injective⟩

lemma length_encNat (m : ℕ) : (encNat m).length = Nat.size m := by
  rw [encNat_apply, Nat.size_eq_bits_len]

lemma size_le_bitLength (m : ℕ) : Nat.size m ≤ Problem.bitLength m := le_max_left _ _

lemma bitLength_le_size (m : ℕ) : Problem.bitLength m ≤ Nat.size m + 1 := by
  unfold Problem.bitLength; omega

lemma length_encFact (f : ℕ × ℕ × ℕ) :
    (encFact f).length = 2 * Nat.size f.1 + 1 + (2 * Nat.size f.2.1 + 1 + Nat.size f.2.2) := by
  simp only [encFact, length_encPair, length_encNat]

/-- The cost of a fact in `Problem.size`. -/
def factSize (f : ℕ × ℕ × ℕ) : ℕ :=
  Problem.bitLength f.1 + Problem.bitLength f.2.1 + Problem.bitLength f.2.2

lemma length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ f ∈ I.facts, (2 * (encFact f).length + 1)) + 1 + Nat.size I.k := by
  change (encRaw I).length = _
  rw [encRaw, length_encPair, length_encList, length_encNat]
  congr 3
  rw [← List.sum_toFinset _ (factWords_nodup I), factWords_toFinset, Finset.sum_map]
  rfl

lemma size_eq (I : Problem.Instance) :
    Problem.size I = (∑ f ∈ I.facts, factSize f) + Problem.bitLength I.k := rfl

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun I => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have hsum : ∑ f ∈ I.facts, (2 * (encFact f).length + 1) ≤ ∑ f ∈ I.facts, 7 * factSize f := by
    refine Finset.sum_le_sum fun f _ => ?_
    rw [length_encFact]
    have := size_le_bitLength f.1
    have := size_le_bitLength f.2.1
    have := size_le_bitLength f.2.2
    have : 1 ≤ Problem.bitLength f.1 := le_max_right _ _
    have : 1 ≤ Problem.bitLength f.2.1 := le_max_right _ _
    have : 1 ≤ Problem.bitLength f.2.2 := le_max_right _ _
    unfold factSize
    omega
  rw [← Finset.mul_sum] at hsum
  have := size_le_bitLength I.k
  nlinarith

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, size_eq, pow_one, one_mul]
  have hsum : ∑ f ∈ I.facts, factSize f ≤ ∑ f ∈ I.facts, (2 * (encFact f).length + 1) := by
    refine Finset.sum_le_sum fun f _ => ?_
    rw [length_encFact]
    have := bitLength_le_size f.1
    have := bitLength_le_size f.2.1
    have := bitLength_le_size f.2.2
    unfold factSize
    omega
  have := bitLength_le_size I.k
  omega

end Spec

/-- Proposition 4.11: for every reduced language `L` (over a finite alphabet) that admits a
gadget, `RES_set(L)` is NP-hard under polynomial-time many-one reductions, with instances
encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
