import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Statement of Theorem 5.5: `RES_set(L)` is NP-hard for every four-legged `L`

An instance `(D, k)` of `Problem.Instance` is encoded as a bit string by listing the facts of `D`
in lexicographic order, encoding each fact `(v, a, v')` as the library's triple encoding
`Turing.MultiTapeTM.encNat3` (three little-endian binary numbers, the first two framed), framing
each encoded fact and concatenating them (`Turing.MultiTapeTM.encList`), and finally pairing this
list with the little-endian binary encoding of `k` (`Turing.MultiTapeTM.encPair`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The lexicographic key of a fact `(v, a, v')`: compare `v`, then `a`, then `v'`. -/
def factKey (f : Problem.Fact) : Lex (ℕ × Lex (ℕ × ℕ)) := toLex (f.1, toLex f.2)

lemma factKey_injective : Function.Injective factKey := by
  intro f g h
  simp only [factKey, toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- The lexicographic order on facts, used to list the facts of a database canonically. -/
def FactLE (f g : Problem.Fact) : Prop := factKey f ≤ factKey g

instance : DecidableRel FactLE := fun f g => inferInstanceAs (Decidable (factKey f ≤ factKey g))

instance : IsTrans Problem.Fact FactLE := ⟨fun _ _ _ h₁ h₂ => le_trans (α := Lex (ℕ × Lex (ℕ × ℕ))) h₁ h₂⟩

instance : Std.Antisymm FactLE :=
  ⟨fun _ _ h₁ h₂ => factKey_injective (le_antisymm (α := Lex (ℕ × Lex (ℕ × ℕ))) h₁ h₂)⟩

instance : Std.Total FactLE := ⟨fun f g => le_total (α := Lex (ℕ × Lex (ℕ × ℕ))) (factKey f) (factKey g)⟩

/-- The facts of a database, listed in increasing lexicographic order (without repetition). -/
def sortedFacts (D : Finset Problem.Fact) : List Problem.Fact := D.sort FactLE

/-- The encoding of the raw data `(list of facts, k)`: the framed list of facts, each fact a
triple of binary natural numbers, followed by the binary encoding of `k`. -/
abbrev encData : List Problem.Fact × ℕ ↪ List Bool := encPair (encList encNat3) encNat

/-- The encoding of an instance `(D, k)`: `encData` applied to the lexicographically sorted list of
the facts of `D` and to `k`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encData (sortedFacts I.facts, I.k), fun I J h => by
    have h' := encData.injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hf, hk⟩ := h'
    have : I.facts = J.facts := by
      rw [← Finset.sort_toFinset I.facts FactLE, ← Finset.sort_toFinset J.facts FactLE]
      exact congrArg List.toFinset hf
    cases I; cases J
    simp_all⟩

lemma enc_apply (I : Problem.Instance) :
    enc I = encData (sortedFacts I.facts, I.k) := rfl

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

/-- The length of an encoded fact. -/
lemma length_encNat3 (f : Problem.Fact) :
    (encNat3 f).length = 2 * f.1.size + 1 + (2 * f.2.1.size + 1 + f.2.2.size) := by
  simp [encNat3, length_frame, Nat.size_eq_bits_len]

/-- The length of an encoding, as a sum over the facts. -/
lemma length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (I.facts.sum fun f => 2 * (encNat3 f).length + 1) + 1 + I.k.size := by
  rw [enc_apply, encData, length_encPair, length_encList, encNat_apply, Nat.size_eq_bits_len]
  congr 3
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq I.facts FactLE, Multiset.map_coe,
    Multiset.sum_coe]
  rfl

lemma size_le_binLength (n : ℕ) : n.size ≤ Problem.binLength n := le_max_right _ _

lemma one_le_binLength (n : ℕ) : 1 ≤ Problem.binLength n := le_max_left _ _

lemma binLength_le (n : ℕ) : Problem.binLength n ≤ n.size + 1 := by
  unfold Problem.binLength; omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨18, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hfacts : (I.facts.sum fun f => 2 * (encNat3 f).length + 1) ≤
      I.facts.sum fun f => 9 * (Problem.binLength f.1 + Problem.binLength f.2.1 +
        Problem.binLength f.2.2) := by
    apply Finset.sum_le_sum
    intro f _
    rw [length_encNat3]
    have := size_le_binLength f.1
    have := size_le_binLength f.2.1
    have := size_le_binLength f.2.2
    have := one_le_binLength f.1
    have := one_le_binLength f.2.1
    have := one_le_binLength f.2.2
    omega
  rw [← Finset.mul_sum] at hfacts
  have := size_le_binLength I.k
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have hfacts : (I.facts.sum fun f => Problem.binLength f.1 + Problem.binLength f.2.1 +
        Problem.binLength f.2.2) ≤
      I.facts.sum fun f => 2 * (encNat3 f).length + 1 := by
    apply Finset.sum_le_sum
    intro f _
    rw [length_encNat3]
    have := binLength_le f.1
    have := binLength_le f.2.1
    have := binLength_le f.2.2
    omega
  have := binLength_le I.k
  omega

end Spec

/-- **Theorem 5.5.** For every four-legged language `L`, the problem `RES_set(L)` (given a graph
database `D` on the alphabet of `L` and `k ∈ ℕ`, decide whether `RES_set(Q_L, D) ≤ k`) is NP-hard
under polynomial-time many-one reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
