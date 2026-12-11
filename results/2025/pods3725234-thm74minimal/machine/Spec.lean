import Problem
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Encoding of `k-Minimal Sufficient Reason({0,1}, D_H)` instances and the statement of Theorem 7.4

An instance `(S⁺, S⁻, x̄, X)` is encoded as a bit string with the framed-pair and framed-list
encodings of the library (`Turing.MultiTapeTM.encPair`, `Turing.MultiTapeTM.encList`):

* the sets `S⁺` and `S⁻` are listed in increasing lexicographic order, each vector encoded as
  itself (`Turing.MultiTapeTM.encBits`);
* the vector `x̄` is encoded as itself;
* the set `X` is listed in increasing order, each index in little-endian binary
  (`Turing.MultiTapeTM.encNat`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The canonical tuple of an instance: its two sets of vectors as sorted lists, its vector,
and its set of components as a sorted list. -/
def toTuple (I : Problem.Instance) :
    List (List Bool) × List (List Bool) × List Bool × List ℕ :=
  (I.pos.sort, I.neg.sort, I.x, I.X.sort)

lemma toTuple_injective : Function.Injective toTuple := by
  rintro ⟨p, n, x, X⟩ ⟨p', n', x', X'⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : p = p' := by rw [← Finset.sort_toFinset p (· ≤ ·), h1, Finset.sort_toFinset]
  have e2 : n = n' := by rw [← Finset.sort_toFinset n (· ≤ ·), h2, Finset.sort_toFinset]
  have e4 : X = X' := by rw [← Finset.sort_toFinset X (· ≤ ·), h4, Finset.sort_toFinset]
  subst e1 e2 h3 e4
  rfl

/-- The bit-string encoding of the canonical tuples. -/
def encTuple : List (List Bool) × List (List Bool) × List Bool × List ℕ ↪ List Bool :=
  encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))

/-- The encoding of instances: the bit-string encoding of their canonical tuple. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encTuple (toTuple I), encTuple.injective.comp toTuple_injective⟩

lemma length_frame' (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  simp [frame, List.length_flatMap]
  induction w <;> simp_all; ring

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma sum_sort {α : Type} [LinearOrder α] (s : Finset α) (f : α → ℕ) :
    ((s.sort).map f).sum = ∑ a ∈ s, f a := by
  conv_rhs => rw [← Finset.sort_toFinset s (· ≤ ·)]
  rw [List.sum_toFinset _ (Finset.sort_nodup s _)]

lemma length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ v ∈ I.pos, (2 * v.length + 1)) + 1 + (2 * (∑ v ∈ I.neg, (2 * v.length + 1)) + 1 +
        (2 * I.x.length + 1 + ∑ i ∈ I.X, (2 * Nat.size i + 1))) := by
  simp only [enc, encTuple, toTuple, Function.Embedding.coeFn_mk, encPair_apply,
    List.length_append, length_frame', length_encList, encBits_apply, encNat_apply,
    ← Nat.size_eq_bits_len, sum_sort]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 : ∑ v ∈ I.pos, (2 * v.length + 1) ≤ 2 * ∑ v ∈ I.pos, (v.length + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  have h2 : ∑ v ∈ I.neg, (2 * v.length + 1) ≤ 2 * ∑ v ∈ I.neg, (v.length + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  have h4 : ∑ i ∈ I.X, (2 * Nat.size i + 1) ≤ 2 * ∑ i ∈ I.X, (Nat.size i + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
  unfold Problem.size
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 : ∑ v ∈ I.pos, (v.length + 1) ≤ ∑ v ∈ I.pos, (2 * v.length + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  have h2 : ∑ v ∈ I.neg, (v.length + 1) ≤ ∑ v ∈ I.neg, (2 * v.length + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  have h4 : ∑ i ∈ I.X, (Nat.size i + 1) ≤ ∑ i ∈ I.X, (2 * Nat.size i + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  unfold Problem.size
  omega

end Spec

/-- Theorem 7.4 (for `k-Minimal Sufficient Reason`): for every odd integer `k ≥ 3`, the problem
`k-Minimal Sufficient Reason({0,1}, D_H)` is NP-hard under polynomial-time many-one reductions,
with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
