import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Encoding of DiversityComputation[δ_W] instances as bit strings

An instance `I` (a finite set `I.S` of 5-tuples of natural numbers and a threshold `I.th`) is
encoded with the library's framed encodings (`Turing.MultiTapeTM.encPair`,
`Turing.MultiTapeTM.encList`, `Turing.MultiTapeTM.encNat`) as the pair

  `(list of the tuples of I.S, I.th)`,

where each tuple is the list of its five components in index order, each component and the
threshold are written in little-endian binary (`Nat.bits`), and the tuples are listed in
increasing lexicographic order (so that the list is determined by the set).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A 5-tuple as the list of its components, in index order `0, …, 4`. -/
def tupleToList (t : Problem.Tuple) : List ℕ := List.ofFn t

theorem tupleToList_injective : Function.Injective tupleToList := List.ofFn_injective

/-- `tupleToList` as an embedding. -/
def tupleToListEmb : Problem.Tuple ↪ List ℕ := ⟨tupleToList, tupleToList_injective⟩

/-- The tuples of a finite set, each as the list of its components, listed in increasing
lexicographic order (Mathlib's lexicographic linear order on `List ℕ`). -/
def sortedTuples (S : Finset Problem.Tuple) : List (List ℕ) :=
  (S.map tupleToListEmb).sort (· ≤ ·)

theorem sortedTuples_injective : Function.Injective sortedTuples := by
  intro S T h
  have h' := congrArg List.toFinset h
  simp only [sortedTuples, Finset.sort_toFinset] at h'
  exact Finset.map_injective _ h'

/-- The underlying encoding of (sorted list of tuples, threshold): the framed list of the
tuples, each tuple being the framed list of its binary-encoded components, followed by the
binary encoding of the threshold. -/
def encRaw : List (List ℕ) × ℕ ↪ List Bool := encPair (encList (encList encNat)) encNat

/-- The encoding of an instance: `encRaw (sortedTuples I.S, I.th)`. -/
def enc : Problem.Instance ↪ List Bool where
  toFun I := encRaw (sortedTuples I.S, I.th)
  inj' := by
    rintro ⟨S, th⟩ ⟨S', th'⟩ h
    have h' := encRaw.injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hS, hth⟩ := h'
    rw [sortedTuples_injective hS, hth]

theorem enc_apply (I : Problem.Instance) :
    enc I = encRaw (sortedTuples I.S, I.th) := rfl

/-! ### Length computations -/

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

/-- Encoded length of one tuple. -/
theorem length_encTuple (t : Problem.Tuple) :
    (encList encNat (tupleToList t)).length = ∑ i : Fin 5, (2 * (t i).size + 1) := by
  rw [length_encList]
  simp [tupleToList, Fin.sum_univ_five, Nat.size_eq_bits_len]
  omega

theorem sum_sortedTuples (S : Finset Problem.Tuple) (f : List ℕ → ℕ) :
    ((sortedTuples S).map f).sum = ∑ t ∈ S, f (tupleToList t) := by
  have : ((sortedTuples S).map f).sum = ∑ l ∈ S.map tupleToListEmb, f l := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (S.map tupleToListEmb) (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
    rfl
  rw [this, Finset.sum_map]
  rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ t ∈ I.S, (2 * ∑ i : Fin 5, (2 * (t i).size + 1) + 1)) + 1 + I.th.size := by
  rw [enc_apply, encRaw, length_encPair, length_encList, sum_sortedTuples, length_encNat]
  simp only [length_encTuple]

theorem bitLength_le (n : ℕ) : Problem.bitLength n ≤ n.size + 1 := by
  unfold Problem.bitLength; omega

theorem size_le_bitLength (n : ℕ) : n.size ≤ Problem.bitLength n := by
  unfold Problem.bitLength; omega

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := by
  unfold Problem.bitLength; omega

/-! ### Polynomial bounds between the encoding length and `Problem.size` -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨15, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have htup : ∀ t : Problem.Tuple,
      2 * ∑ i : Fin 5, (2 * (t i).size + 1) + 1 ≤ 7 * ∑ i : Fin 5, Problem.bitLength (t i) := by
    intro t
    have h1 : ∑ i : Fin 5, (2 * (t i).size + 1) ≤ ∑ i : Fin 5, 3 * Problem.bitLength (t i) :=
      Finset.sum_le_sum fun i _ => by
        have := size_le_bitLength (t i); have := one_le_bitLength (t i); omega
    have h2 : 1 ≤ ∑ i : Fin 5, Problem.bitLength (t i) := by
      simp only [Fin.sum_univ_five]; have := one_le_bitLength (t 0); omega
    rw [← Finset.mul_sum] at h1
    omega
  have hS : ∑ t ∈ I.S, (2 * ∑ i : Fin 5, (2 * (t i).size + 1) + 1) ≤
      7 * ∑ t ∈ I.S, ∑ i : Fin 5, Problem.bitLength (t i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => htup t
  have := size_le_bitLength I.th
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have htup : ∀ t : Problem.Tuple,
      ∑ i : Fin 5, Problem.bitLength (t i) ≤ 2 * ∑ i : Fin 5, (2 * (t i).size + 1) + 1 := by
    intro t
    have : ∑ i : Fin 5, Problem.bitLength (t i) ≤ ∑ i : Fin 5, (2 * (t i).size + 1) :=
      Finset.sum_le_sum fun i _ => by have := bitLength_le (t i); omega
    omega
  have hS : ∑ t ∈ I.S, ∑ i : Fin 5, Problem.bitLength (t i) ≤
      ∑ t ∈ I.S, (2 * ∑ i : Fin 5, (2 * (t i).size + 1) + 1) :=
    Finset.sum_le_sum fun t _ => htup t
  have := bitLength_le I.th
  omega

end Spec

/-- Theorem 3.2 (decision variant): deciding, for a finite set `S` of 5-tuples and a threshold
`th`, whether `S` is non-empty and its Weitzman diversity under the Hamming distance is at least
`th`, is NP-hard under polynomial-time many-one reductions, with instances encoded by
`Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
