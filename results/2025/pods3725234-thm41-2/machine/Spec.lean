import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 4.1 (2): `k`-Minimum Sufficient Reason({0,1}, D_H) is NP-hard

Instances of `Problem.Instance` are encoded as bit strings by `Spec.enc`, and `MainStatement`
says that, for every fixed odd `k`, the set of yes-instances is NP-hard with respect to that
encoding (`Cslib.Complexity.NPHard`, hardness under polynomial-time many-one reductions).

## The encoding

An instance `(n, S⁺, S⁻, x, ℓ)` is first sent (`Spec.toRaw`) to the tuple
`(n, L⁺, L⁻, bits x, ℓ)` where `bits v = [v 0, …, v (n-1)]` lists the components of a vector, and
`L⁺` (resp. `L⁻`) is the list of the vectors of `S⁺` (resp. `S⁻`), each written as its bit list,
without repetitions, in strictly increasing lexicographic order (`false < true`). The tuple is
then encoded by the library encodings
`encPair encNat (encPair (encList encBits) (encPair (encList encBits) (encPair encBits encNat)))`:
`n` and `ℓ` in binary (least significant bit first), each vector as its bits, lists as the
concatenation of their framed elements, and every component of the tuple but the last framed.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The components `[v 0, v 1, …, v (n-1)]` of a vector of `{0,1}^n`. -/
def bits {n : ℕ} (v : Fin n → Bool) : List Bool := List.ofFn v

/-- A set of vectors as the list of their bit lists, in strictly increasing lexicographic
order (`false < true`). -/
def sortedVecs {n : ℕ} (s : Finset (Fin n → Bool)) : List (List Bool) :=
  (s.image bits).sort (· ≤ ·)

/-- The non-dependent tuple `(n, L⁺, L⁻, bits x, ℓ)` that is encoded. -/
abbrev Raw : Type := ℕ × List (List Bool) × List (List Bool) × List Bool × ℕ

/-- The encoding of the tuple `(n, L⁺, L⁻, bits x, ℓ)`: `n` and `ℓ` in binary, vectors as
their bits, lists of vectors as the concatenation of their framed elements, and the components
paired with `encPair` (every component but the last framed). -/
def encRaw : Raw ↪ List Bool :=
  encPair encNat (encPair (encList encBits) (encPair (encList encBits) (encPair encBits encNat)))

/-- An instance as the tuple `(n, L⁺, L⁻, bits x, ℓ)`. -/
def toRaw (I : Problem.Instance) : Raw :=
  (I.n, sortedVecs I.pos, sortedVecs I.neg, bits I.x, I.ℓ)

theorem bits_injective {n : ℕ} : Function.Injective (bits (n := n)) :=
  List.ofFn_injective

theorem sortedVecs_injective {n : ℕ} : Function.Injective (sortedVecs (n := n)) := by
  intro s t h
  have h' : s.image bits = t.image bits := by
    ext a
    have := congrArg (a ∈ ·) h
    simpa [sortedVecs, Finset.mem_sort] using this
  exact Finset.image_injective bits_injective h'

theorem toRaw_injective : Function.Injective toRaw := by
  rintro ⟨n, p, m, x, l⟩ ⟨n', p', m', x', l'⟩ h
  simp only [toRaw, Prod.mk.injEq] at h
  obtain ⟨rfl, hp, hm, hx, rfl⟩ := h
  rw [sortedVecs_injective hp, sortedVecs_injective hm, bits_injective hx]

/-- The encoding of instances: `encRaw` applied to `toRaw`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encRaw (toRaw I), fun _ _ h => toRaw_injective (encRaw.injective h)⟩

theorem length_bits {n : ℕ} (v : Fin n → Bool) : (bits v).length = n := List.length_ofFn

theorem length_encList_sortedVecs {n : ℕ} (s : Finset (Fin n → Bool)) :
    (encList encBits (sortedVecs s)).length = s.card * (2 * n + 1) := by
  rw [length_encList]
  have hmem : ∀ a ∈ sortedVecs s, 2 * (encBits a).length + 1 = 2 * n + 1 := by
    intro a ha
    simp only [sortedVecs, Finset.mem_sort, Finset.mem_image] at ha
    obtain ⟨v, -, rfl⟩ := ha
    simp [length_bits]
  rw [List.map_congr_left hmem, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [sortedVecs, Finset.length_sort]
  rw [Finset.card_image_of_injective _ bits_injective]

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * Nat.size I.n + 1 + (2 * (I.pos.card * (2 * I.n + 1)) + 1 +
      (2 * (I.neg.card * (2 * I.n + 1)) + 1 + (2 * I.n + 1 + Nat.size I.ℓ))) := by
  simp only [enc, encRaw, toRaw, Function.Embedding.coeFn_mk, length_encPair, encNat_apply,
    ← Nat.size_eq_bits_len, length_encList_sortedVecs, encBits_apply, length_bits]

theorem card_le_mul_add_one {n : ℕ} (s : Finset (Fin n → Bool)) : s.card ≤ s.card * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : s.card ≤ 1 := by
      calc s.card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ s
        _ = 1 := by simp
    omega
  · nlinarith

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨12, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := card_le_mul_add_one I.pos
  have h2 := card_le_mul_add_one I.neg
  simp only [Problem.size]
  nlinarith

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  simp only [Problem.size]
  nlinarith

end Spec

/-- Theorem 4.1 (2): for every fixed odd `k ≥ 1`, `k`-Minimum Sufficient Reason({0,1}, D_H)
is NP-hard, for instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
