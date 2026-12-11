import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the instances of the decision problem behind Theorem 7.9

An instance (a database over `S₁/2`, `S₂/2`, `T/3` and an integer bound) is encoded as a bit
string built from the library's standard encodings:

* natural numbers in binary (`encNat`, least significant bit first);
* integers in sign-magnitude binary (`encIntBin`);
* tuples with `encPair` (every component but the last is framed);
* finite sets of facts as the list (`encList`) of the codes of their facts, sorted in the
  lexicographic order of these codes, which makes the code of a finite set canonical.

The instance is the tuple `(S₁, (S₂, (T, bound)))`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A finite set encoded as the list of the codes of its elements, sorted in the lexicographic
order of `List Bool`, each code framed (`encList encBits`). -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h1 := (encList encBits).injective h
    have h2 : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), ← Finset.sort_toFinset (t.map e) (· ≤ ·), h1]
    exact Finset.map_injective e h2⟩

/-- Facts `S₁(a, b)` / `S₂(a, b)`: the pair of the binary codes of `a` and `b`. -/
def encSFact : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- Facts `T(a, b, v)`: the triple of the binary codes of `a`, `b` and the integer `v`. -/
def encTFact : ℕ × ℕ × ℤ ↪ List Bool := encPair encNat (encPair encNat encIntBin)

/-- The components of an instance, as a tuple `(S₁, (S₂, (T, bound)))`. -/
def toTuple (I : Problem.Instance) :
    Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ × ℤ) × ℤ :=
  (I.db.s₁, I.db.s₂, I.db.t, I.bound)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨⟨a₁, a₂, a₃⟩, a₄⟩ ⟨⟨b₁, b₂, b₃⟩, b₄⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Encoding of the tuple of components of an instance. -/
def encTuple : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ × ℤ) × ℤ ↪ List Bool :=
  encPair (encFinset encSFact) (encPair (encFinset encSFact) (encPair (encFinset encTFact)
    encIntBin))

/-- The encoding of instances: `encTuple` applied to `(S₁, (S₂, (T, bound)))`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encTuple (toTuple I), fun _ _ h => toTuple_injective (encTuple.injective h)⟩

/-! ### Length computations -/

theorem length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList]
  have hnd := (s.map e).sort_nodup (· ≤ ·)
  rw [← List.sum_toFinset _ hnd, Finset.sort_toFinset, Finset.sum_map]
  rfl

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encSFact (f : ℕ × ℕ) :
    (encSFact f).length = 2 * f.1.size + 1 + f.2.size := by
  simp only [encSFact, length_encPair, length_encNat]

theorem length_encTFact (f : ℕ × ℕ × ℤ) :
    (encTFact f).length = 2 * f.1.size + 1 + (2 * f.2.1.size + 1 + (f.2.2.natAbs.size + 1)) := by
  simp only [encTFact, length_encPair, length_encNat, length_encIntBin]

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ x ∈ I.db.s₁, (2 * (encSFact x).length + 1)) + 1 +
      (2 * (∑ x ∈ I.db.s₂, (2 * (encSFact x).length + 1)) + 1 +
      (2 * (∑ x ∈ I.db.t, (2 * (encTFact x).length + 1)) + 1 +
      (I.bound.natAbs.size + 1))) := by
  change (encTuple (toTuple I)).length = _
  simp only [encTuple, toTuple, length_encPair, length_encFinset, length_encIntBin]

theorem size_le_natBits (n : ℕ) : n.size ≤ Problem.natBits n := le_max_right _ _

theorem natBits_le_size (n : ℕ) : Problem.natBits n ≤ n.size + 1 := by
  unfold Problem.natBits; omega

theorem one_le_natBits (n : ℕ) : 1 ≤ Problem.natBits n := le_max_left _ _

theorem sum_le_mul_sum {α : Type} (s : Finset α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ s, f x ≤ c * g x) : ∑ x ∈ s, f x ≤ c * ∑ x ∈ s, g x := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum h

theorem enc_length_le_size (I : Problem.Instance) : (enc I).length ≤ 50 * (Problem.size I + 1) := by
  rw [length_enc]
  have h1 := sum_le_mul_sum I.db.s₁ (fun x => 2 * (encSFact x).length + 1)
    (fun f => Problem.natBits f.1 + Problem.natBits f.2) 7 (fun f _ => by
      have := size_le_natBits f.1; have := size_le_natBits f.2
      have := one_le_natBits f.1; have := one_le_natBits f.2
      simp only [length_encSFact]; omega)
  have h2 := sum_le_mul_sum I.db.s₂ (fun x => 2 * (encSFact x).length + 1)
    (fun f => Problem.natBits f.1 + Problem.natBits f.2) 7 (fun f _ => by
      have := size_le_natBits f.1; have := size_le_natBits f.2
      have := one_le_natBits f.1; have := one_le_natBits f.2
      simp only [length_encSFact]; omega)
  have h3 := sum_le_mul_sum I.db.t (fun x => 2 * (encTFact x).length + 1)
    (fun f => Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.intBits f.2.2) 7
    (fun f _ => by
      have := size_le_natBits f.1; have := size_le_natBits f.2.1
      have := size_le_natBits f.2.2.natAbs
      have := one_le_natBits f.1; have := one_le_natBits f.2.1
      simp only [length_encTFact, Problem.intBits]; omega)
  have hb := size_le_natBits I.bound.natAbs
  simp only [Problem.size, Problem.intBits] at *
  omega

theorem size_le_enc_length (I : Problem.Instance) : Problem.size I ≤ 2 * ((enc I).length + 1) := by
  rw [length_enc]
  have h1 := sum_le_mul_sum I.db.s₁ (fun f => Problem.natBits f.1 + Problem.natBits f.2)
    (fun x => 2 * (encSFact x).length + 1) 1 (fun f _ => by
      have := natBits_le_size f.1; have := natBits_le_size f.2
      simp only [length_encSFact]; omega)
  have h2 := sum_le_mul_sum I.db.s₂ (fun f => Problem.natBits f.1 + Problem.natBits f.2)
    (fun x => 2 * (encSFact x).length + 1) 1 (fun f _ => by
      have := natBits_le_size f.1; have := natBits_le_size f.2
      simp only [length_encSFact]; omega)
  have h3 := sum_le_mul_sum I.db.t
    (fun f => Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.intBits f.2.2)
    (fun x => 2 * (encTFact x).length + 1) 1
    (fun f _ => by
      have := natBits_le_size f.1; have := natBits_le_size f.2.1
      have := natBits_le_size f.2.2.natAbs
      simp only [length_encTFact, Problem.intBits]; omega)
  have hb := natBits_le_size I.bound.natAbs
  simp only [Problem.size, Problem.intBits] at *
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨50, 1, fun i => by simpa using enc_length_le_size i⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨2, 1, fun i => by simpa using size_le_enc_length i⟩

end Spec

/-- Theorem 7.9: for all constants `c₁`, `c₂`, the decision version of GLB-CQA(g()) for
`g() := SUM(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)` (numeric column of `T` in `ℕ ∪ {−1}`)
is NP-hard under polynomial-time many-one reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
