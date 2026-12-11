import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the instances of `k-Check Sufficient Reason({0,1}, D_H)` as bit strings

An instance `(S⁺, S⁻, x̄, X)` is encoded as the framed tuple

  `encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))`

of the four lists `sort S⁺`, `sort S⁻`, `x̄`, `sort X`, where:

* each vector of `{0,1}ⁿ` (a `List Bool`) is written as itself (`encBits`);
* each set of vectors is written as the list of its elements in increasing lexicographic order
  (`false < true`), each element framed (`encList`);
* each index of `X` is written in binary, least significant bit first (`encNat`), and `X` is the
  list of its elements in increasing order, each framed (`encList`);
* the components are combined with the framed pair encoding `encPair` of the library.

Sorting gives every finite set a unique list, so the encoding is injective. Its length is linear
in `Problem.size` and conversely (`enc_length_le`, `size_le_enc`).
-/

open Turing.MultiTapeTM

namespace Spec

/-- The canonical list of a finite set of bit vectors: its elements in increasing
lexicographic order. -/
def vecList (s : Finset (List Bool)) : List (List Bool) := s.sort (· ≤ ·)

/-- The canonical list of a finite set of indices: its elements in increasing order. -/
def idxList (s : Finset ℕ) : List ℕ := s.sort (· ≤ ·)

/-- The tuple of canonical lists representing an instance. -/
def toTuple (I : Problem.Instance) :
    List (List Bool) × List (List Bool) × List Bool × List ℕ :=
  (vecList I.pos, vecList I.neg, I.x, idxList I.X)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨p, n, x, X⟩ ⟨p', n', x', X'⟩ h
  simp only [toTuple, vecList, idxList, Prod.mk.injEq] at h
  obtain ⟨hp, hn, hx, hX⟩ := h
  have hp' : p = p' := by
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) p, hp, Finset.sort_toFinset]
  have hn' : n = n' := by
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) n, hn, Finset.sort_toFinset]
  have hX' : X = X' := by
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) X, hX, Finset.sort_toFinset]
  subst hp' hn' hx hX'
  rfl

/-- The encoding of the tuple of canonical lists: framed pairs of the list of positive
examples, the list of negative examples, the vector `x̄` and the list of indices of `X`. -/
def encTuple : (List (List Bool) × List (List Bool) × List Bool × List ℕ) ↪ List Bool :=
  encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))

/-- The encoding of instances as bit strings: `encTuple` applied to the canonical lists. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨toTuple, toTuple_injective⟩ : Problem.Instance ↪ _).trans encTuple

theorem sum_map_sort {α : Type*} [LinearOrder α] (s : Finset α) (g : α → ℕ) :
    ((s.sort (· ≤ ·)).map g).sum = s.sum g := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (r := (· ≤ ·)) s, Multiset.map_coe,
    Multiset.sum_coe]

/-- The exact length of the encoding of an instance. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (I.pos.sum fun v => 2 * v.length + 1) + 1
        + (2 * (I.neg.sum fun v => 2 * v.length + 1) + 1)
        + (2 * I.x.length + 1) + (I.X.sum fun i => 2 * Nat.size i + 1) := by
  simp only [enc, encTuple, toTuple, vecList, idxList, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk, length_encPair, length_encList, encBits_apply, encNat_apply,
    Nat.size_eq_bits_len, sum_map_sort]
  omega

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 : (I.pos.sum fun v => 2 * v.length + 1) ≤ 2 * (I.pos.sum fun v => v.length + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  have h2 : (I.neg.sum fun v => 2 * v.length + 1) ≤ 2 * (I.neg.sum fun v => v.length + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  have h3 : (I.X.sum fun i => 2 * Nat.size i + 1) ≤ 2 * (I.X.sum fun i => Nat.size i + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  have h1 : (I.pos.sum fun v => v.length + 1) ≤ (I.pos.sum fun v => 2 * v.length + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  have h2 : (I.neg.sum fun v => v.length + 1) ≤ (I.neg.sum fun v => 2 * v.length + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  have h3 : (I.X.sum fun i => Nat.size i + 1) ≤ (I.X.sum fun i => 2 * Nat.size i + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  omega

end Spec

/-- Theorem 7.4 (coNP-hardness of `k-Check Sufficient Reason({0,1}, D_H)`): for every odd
`k ≥ 3`, the set of yes-instances is coNP-hard under polynomial-time many-one reductions, with
respect to the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.coNPHard Spec.enc {i | Problem.IsYes q i}
