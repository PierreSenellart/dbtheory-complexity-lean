import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 6.1 (NP-hardness of `CQEval[Σ, V, Q]`)

An instance `(D, k, th)` is encoded as a bit string by `Spec.enc`:

* a natural number is written in binary, least significant bit first (`encNat`);
* a tuple `R(a₁, …, a_k)` is the framed binary code of `R` followed by the list of the framed
  binary codes of `a₁, …, a_k` (`Spec.encTuple`);
* the database `D` is the list of the framed codes of its tuples, sorted in increasing
  lexicographic order of the codes (`Spec.encDb`);
* `k` is in binary and `th` is the pair of its numerator (sign and binary magnitude) and its
  denominator (binary), in lowest terms (`encRat`);
* the instance is the framed triple of the three codes (`Spec.enc`).

`Spec.enc_length_le` and `Spec.size_le_enc` show that the code length and `Problem.size` are
within constant factors of each other.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Code of a tuple `R(a₁, …, a_k)`: the framed binary code of `R`, followed by the
concatenation of the framed binary codes of `a₁, …, a_k`. -/
def encTuple : Problem.Tuple ↪ List Bool := encPair encNat (encList encNat)

/-- The codes of the tuples of a database, in increasing lexicographic order. -/
def dbWords (D : Problem.Database) : List (List Bool) :=
  (D.image encTuple).sort (· ≤ ·)

theorem dbWords_injective : Function.Injective dbWords := by
  intro D D' h
  have h' : D.image encTuple = D'.image encTuple := by
    have := congrArg List.toFinset h
    simpa [dbWords, Finset.sort_toFinset] using this
  exact Finset.image_injective encTuple.injective h'

/-- Code of a database: the concatenation of the framed codes of its tuples, in increasing
lexicographic order of the codes. -/
def encDb : Problem.Database ↪ List Bool :=
  ⟨fun D => encList encBits (dbWords D), fun _ _ h =>
    dbWords_injective ((encList encBits).injective h)⟩

/-- Code of the triple `(D, k, th)`: framed database code, framed binary code of `k`, and the
code `encRat th` of the threshold. -/
def encFields : Problem.Database × ℕ × ℚ ↪ List Bool := encPair encDb (encPair encNat encRat)

/-- The encoding of the instances of `CQEval[Σ, V, Q]` as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encFields (i.db, i.k, i.th), fun a b h => by
    have h' := encFields.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    subst h1 h2 h3
    rfl⟩

/-! ## Length bounds -/

theorem length_digits_two (n : ℕ) : (Nat.digits 2 n).length = n.size := by
  apply le_antisymm
  · rw [Nat.digits_length_le_iff (by norm_num)]
    exact Nat.lt_size_self n
  · rw [Nat.size_le]
    exact Nat.lt_base_pow_length_digits (by norm_num)

theorem bitLen_eq (n : ℕ) : Problem.bitLen n = max 1 n.size := by
  simp [Problem.bitLen, length_digits_two]

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encTuple (t : Problem.Tuple) :
    (encTuple t).length = 2 * t.1.size + 1 + (t.2.map fun a => 2 * a.size + 1).sum := by
  simp only [encTuple, length_encPair, length_encList, length_encNat]

theorem sum_le_three_mul (l : List ℕ) :
    (l.map fun a => 2 * a.size + 1).sum ≤ 3 * (l.map Problem.bitLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, bitLen_eq]
    have : a.size ≤ max 1 a.size := le_max_right _ _
    have : 1 ≤ max 1 a.size := le_max_left _ _
    omega

theorem sum_bitLen_le (l : List ℕ) :
    (l.map Problem.bitLen).sum ≤ (l.map fun a => 2 * a.size + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, bitLen_eq]
    have : max 1 a.size ≤ a.size + 1 := max_le (by omega) (by omega)
    omega

theorem length_encTuple_le (t : Problem.Tuple) :
    (encTuple t).length ≤ 3 * Problem.tupleSize t := by
  rw [length_encTuple, Problem.tupleSize, bitLen_eq]
  have := sum_le_three_mul t.2
  have : t.1.size ≤ max 1 t.1.size := le_max_right _ _
  omega

theorem tupleSize_le (t : Problem.Tuple) :
    Problem.tupleSize t ≤ (encTuple t).length + 1 := by
  rw [length_encTuple, Problem.tupleSize, bitLen_eq]
  have := sum_bitLen_le t.2
  have : max 1 t.1.size ≤ t.1.size + 1 := max_le (by omega) (by omega)
  omega

theorem length_encDb (D : Problem.Database) :
    (encDb D).length = ∑ t ∈ D, (2 * (encTuple t).length + 1) := by
  change (encList encBits (dbWords D)).length = _
  rw [length_encList]
  simp only [encBits_apply]
  have hnd : (dbWords D).Nodup := Finset.sort_nodup _ _
  rw [← List.sum_toFinset _ hnd]
  simp only [dbWords, Finset.sort_toFinset]
  rw [Finset.sum_image fun x _ y _ h => encTuple.injective h]

theorem length_encDb_le (D : Problem.Database) :
    (encDb D).length ≤ 7 * ∑ t ∈ D, Problem.tupleSize t := by
  rw [length_encDb, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have := length_encTuple_le t
  have : 1 ≤ Problem.tupleSize t := by simp [Problem.tupleSize]
  omega

theorem sum_tupleSize_le (D : Problem.Database) :
    ∑ t ∈ D, Problem.tupleSize t ≤ (encDb D).length := by
  rw [length_encDb]
  apply Finset.sum_le_sum
  intro t _
  have := tupleSize_le t
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (encDb i.db).length + 1 + (2 * i.k.size + 1 + (encRat i.th).length) := by
  change (encFields (i.db, i.k, i.th)).length = _
  simp only [encFields, length_encPair, length_encNat]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun i => ?_⟩
  rw [pow_one, length_enc, length_encRat, Problem.size, bitLen_eq, bitLen_eq, bitLen_eq]
  have := length_encDb_le i.db
  have : i.k.size ≤ max 1 i.k.size := le_max_right _ _
  have : i.th.num.natAbs.size ≤ max 1 i.th.num.natAbs.size := le_max_right _ _
  have : i.th.den.size ≤ max 1 i.th.den.size := le_max_right _ _
  have : 1 ≤ max 1 i.th.den.size := le_max_left _ _
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [pow_one, length_enc, length_encRat, Problem.size, bitLen_eq, bitLen_eq, bitLen_eq]
  have := sum_tupleSize_le i.db
  have : max 1 i.k.size ≤ i.k.size + 1 := max_le (by omega) (by omega)
  have : max 1 i.th.num.natAbs.size ≤ i.th.num.natAbs.size + 1 := max_le (by omega) (by omega)
  have : max 1 i.th.den.size ≤ i.th.den.size + 1 := max_le (by omega) (by omega)
  omega

end Spec

/-- Theorem 6.1: for each of the five kinds of volume assignment, some schema `Σ`, volume
assignment `V` of that kind and CQ `Q` over `Σ` make the decision variant of
`CQEval[Σ, V, Q]` NP-hard under polynomial-time many-one reductions, with instances encoded
by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
