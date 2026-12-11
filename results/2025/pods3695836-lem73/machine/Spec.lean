import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the inputs of the decision problem of Lemma 7.3, and the statement

An input `I : Problem.Instance` is encoded with the binary encodings of the library
(`Turing.MultiTapeTM.encNat`, `encRat`, `encPair`, `encList`, `encBits`) as the framed tuple

  `(S₁-facts, S₂-facts, T-facts, X)`.

* A fact `S₁(a, b)` or `S₂(a, b)` has the code word `encPair encNat encNat (a, b)`.
* A fact `T(a, b, q)` has the code word `encPair encNat (encPair encNat encRat) (a, b, q)`.
* A relation, a finite set of facts, is the list of the code words of its facts, sorted
  increasingly in the lexicographic order of `List Bool` (`false < true`), and encoded with
  `encList encBits`: each code word is framed.
* The multiset `X` is the list `I.bound`, in its given order, encoded with `encList encRat`.

See `Spec.NOTES.md`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Code word of an `S₁`- or `S₂`-fact `(a, b)`: the binary codes of `a` and `b`. -/
def encFact₂ : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- Code word of a `T`-fact `(a, b, q)`: the binary codes of `a`, `b`, and of the rational `q`
as its numerator and denominator. -/
def encFact₃ : ℕ × ℕ × ℚ ↪ List Bool := encPair encNat (encPair encNat encRat)

/-- The canonical list of the code words of the elements of a finite set: the code words,
sorted increasingly in the lexicographic order of `List Bool`. -/
def sortedCodes {α : Type*} (e : α ↪ List Bool) (s : Finset α) : List (List Bool) :=
  (s.map e).sort

theorem sortedCodes_injective {α : Type*} (e : α ↪ List Bool) :
    Function.Injective (sortedCodes e) := by
  intro s s' h
  apply Finset.map_injective e
  have := congrArg List.toFinset h
  simpa only [sortedCodes, Finset.sort_toFinset] using this

/-- Encoding of a finite set: the concatenation of its framed sorted code words. -/
def encFinset {α : Type*} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits (sortedCodes e s),
    fun _ _ h => sortedCodes_injective e ((encList encBits).injective h)⟩

/-- Encoding of the tuple of the fields of an input. -/
def encFields :
    Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ × ℚ) × List ℚ ↪ List Bool :=
  encPair (encFinset encFact₂) (encPair (encFinset encFact₂)
    (encPair (encFinset encFact₃) (encList encRat)))

/-- The tuple of the fields of an input. -/
def fields (I : Problem.Instance) :
    Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ × ℚ) × List ℚ :=
  (I.s₁, I.s₂, I.t, I.bound)

theorem fields_injective : Function.Injective fields := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the inputs: the encoding of the tuple of their fields. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encFields (fields I), fun _ _ h => fields_injective (encFields.injective h)⟩

/-! ## Length bounds -/

theorem length_encFinset {α : Type*} [DecidableEq α] (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits (sortedCodes e s)).length = _
  rw [length_encList, sortedCodes, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset, Finset.sum_map]
  rfl

theorem size_le_natBits (n : ℕ) : n.size ≤ Problem.natBits n :=
  Nat.size_le.mpr Nat.lt_log2_self

theorem natBits_le_size (n : ℕ) : Problem.natBits n ≤ n.size + 1 := by
  unfold Problem.natBits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : n.log2 < n.size := Nat.lt_size.mpr (Nat.log2_self_le hn.ne')
    omega

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encFact₂ (f : ℕ × ℕ) :
    (encFact₂ f).length = 2 * f.1.size + 1 + f.2.size := by
  rw [encFact₂, length_encPair, length_encNat, length_encNat]

theorem length_encFact₃ (f : ℕ × ℕ × ℚ) :
    (encFact₃ f).length =
      2 * f.1.size + 1 + (2 * f.2.1.size + 1 + (encRat f.2.2).length) := by
  rw [encFact₃, length_encPair, length_encPair, length_encNat, length_encNat]

theorem encRat_le (q : ℚ) : 2 * (encRat q).length + 1 ≤ 10 * Problem.ratBits q := by
  rw [length_encRat]
  have h1 := size_le_natBits q.num.natAbs
  have h2 := size_le_natBits q.den
  unfold Problem.ratBits
  omega

theorem le_encRat (q : ℚ) : Problem.ratBits q ≤ 2 * (encRat q).length + 1 := by
  rw [length_encRat]
  have h1 := natBits_le_size q.num.natAbs
  have h2 := natBits_le_size q.den
  unfold Problem.ratBits
  omega

theorem fact₂_le (f : ℕ × ℕ) :
    2 * (encFact₂ f).length + 1 ≤ 10 * (Problem.natBits f.1 + Problem.natBits f.2) := by
  rw [length_encFact₂]
  have h1 := size_le_natBits f.1
  have h2 := size_le_natBits f.2
  have h3 : 1 ≤ Problem.natBits f.1 := Nat.le_add_left 1 _
  omega

theorem le_fact₂ (f : ℕ × ℕ) :
    Problem.natBits f.1 + Problem.natBits f.2 ≤ 2 * (encFact₂ f).length + 1 := by
  rw [length_encFact₂]
  have h1 := natBits_le_size f.1
  have h2 := natBits_le_size f.2
  omega

theorem fact₃_le (f : ℕ × ℕ × ℚ) :
    2 * (encFact₃ f).length + 1 ≤
      10 * (Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.ratBits f.2.2) := by
  rw [length_encFact₃]
  have h1 := size_le_natBits f.1
  have h2 := size_le_natBits f.2.1
  have h3 := encRat_le f.2.2
  have h4 : 1 ≤ Problem.natBits f.1 := Nat.le_add_left 1 _
  have h5 : 1 ≤ Problem.natBits f.2.1 := Nat.le_add_left 1 _
  omega

theorem le_fact₃ (f : ℕ × ℕ × ℚ) :
    Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.ratBits f.2.2 ≤
      2 * (encFact₃ f).length + 1 := by
  rw [length_encFact₃]
  have h1 := natBits_le_size f.1
  have h2 := natBits_le_size f.2.1
  have h3 := le_encRat f.2.2
  omega

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ f ∈ I.s₁, (2 * (encFact₂ f).length + 1)) + 1 +
      (2 * (∑ f ∈ I.s₂, (2 * (encFact₂ f).length + 1)) + 1 +
      (2 * (∑ f ∈ I.t, (2 * (encFact₃ f).length + 1)) + 1 +
      (I.bound.map fun q => 2 * (encRat q).length + 1).sum)) := by
  change (encFields (fields I)).length = _
  rw [encFields, length_encPair, length_encPair, length_encPair, length_encFinset,
    length_encFinset, length_encFinset, length_encList]
  rfl

theorem list_sum_le {l : List ℚ} {f g : ℚ → ℕ} (h : ∀ q, f q ≤ g q) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨20, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have h1 : ∑ f ∈ I.s₁, (2 * (encFact₂ f).length + 1) ≤
      10 * ∑ f ∈ I.s₁, (Problem.natBits f.1 + Problem.natBits f.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ => fact₂_le f
  have h2 : ∑ f ∈ I.s₂, (2 * (encFact₂ f).length + 1) ≤
      10 * ∑ f ∈ I.s₂, (Problem.natBits f.1 + Problem.natBits f.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ => fact₂_le f
  have h3 : ∑ f ∈ I.t, (2 * (encFact₃ f).length + 1) ≤
      10 * ∑ f ∈ I.t, (Problem.natBits f.1 + Problem.natBits f.2.1 +
        Problem.ratBits f.2.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ => fact₃_le f
  have h4 : (I.bound.map fun q => 2 * (encRat q).length + 1).sum ≤
      (I.bound.map fun q => 10 * Problem.ratBits q).sum := list_sum_le encRat_le
  have h5 : (I.bound.map fun q => 10 * Problem.ratBits q).sum =
      10 * (I.bound.map Problem.ratBits).sum := by
    rw [List.sum_map_mul_left]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have h1 : ∑ f ∈ I.s₁, (Problem.natBits f.1 + Problem.natBits f.2) ≤
      ∑ f ∈ I.s₁, (2 * (encFact₂ f).length + 1) :=
    Finset.sum_le_sum fun f _ => le_fact₂ f
  have h2 : ∑ f ∈ I.s₂, (Problem.natBits f.1 + Problem.natBits f.2) ≤
      ∑ f ∈ I.s₂, (2 * (encFact₂ f).length + 1) :=
    Finset.sum_le_sum fun f _ => le_fact₂ f
  have h3 : ∑ f ∈ I.t, (Problem.natBits f.1 + Problem.natBits f.2.1 +
        Problem.ratBits f.2.2) ≤
      ∑ f ∈ I.t, (2 * (encFact₃ f).length + 1) :=
    Finset.sum_le_sum fun f _ => le_fact₃ f
  have h4 : (I.bound.map Problem.ratBits).sum ≤
      (I.bound.map fun q => 2 * (encRat q).length + 1).sum := list_sum_le le_encRat
  omega

end Spec

/-- Lemma 7.3: for every aggregate operator with a bounded descending chain and all constants
`c₁`, `c₂`, the problem of deciding whether `⟦GLB-CQA(g())⟧_db` is a number at most
`F_AGG(X)`, for `g() := AGG(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`, is NP-hard. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
