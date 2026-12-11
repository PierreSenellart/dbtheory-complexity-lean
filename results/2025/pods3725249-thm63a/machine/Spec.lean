import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric

/-!
# Statement of Theorem 6.3 (first sentence) of Bienvenu, Figueira, Lafourcade (PODS 2025)

"`eval-#ms_ACQ` is #P-hard under polynomial-time 1-Turing reductions, even in the absence of
constants", for the problem `Problem.count` (query part of the input, constant-free queries).

The instances are encoded as bit strings by `Spec.enc`, built from the library's encodings:
* a natural number by its binary digits, least significant first (`encNat`);
* a list by the concatenation of its framed elements (`encList`);
* a pair by its framed first component followed by its second component (`encPair`);
* an atom `R(t)` as the pair `(R, t)`;
* a database (a finite set of facts) as the list, sorted lexicographically, of the bit strings
  encoding its facts;
* an instance as the triple `(schema, query, database)`.

A 1-Turing reduction (one oracle call, with polynomial-time pre- and post-processing) is the
library's metric reduction `Cslib.Complexity.MetricReducible`; #P-hardness under such reductions
is `Cslib.Complexity.SharpPMetricHard`, with the counts encoded in binary by `encNat`.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- An atom / fact `R(t₁, …, tₖ)`: the framed binary encoding of `R` followed by the list of
the framed binary encodings of the `tᵢ`. -/
def encAtom : Problem.Atom ↪ List Bool := encPair encNat (encList encNat)

/-- A schema (list of arities): the list of the framed binary encodings of the arities. -/
def encSchema : Problem.Schema ↪ List Bool := encList encNat

/-- A query (list of atoms): the list of the framed encodings of its atoms, in order. -/
def encQuery : Problem.Query ↪ List Bool := encList encAtom

/-- The canonical list of a database: the encodings of its facts, sorted lexicographically
(with `false < true`) and without repetitions. -/
def dbWords (D : Problem.Database) : List (List Bool) :=
  (D.map encAtom).sort (· ≤ ·)

theorem dbWords_injective : Function.Injective dbWords := by
  intro D D' h
  have h' : (dbWords D).toFinset = (dbWords D').toFinset := by rw [h]
  simp only [dbWords, Finset.sort_toFinset] at h'
  exact Finset.map_injective encAtom h'

/-- A database: the list of the framed encodings of its facts, in lexicographic order of
their encodings. -/
def encDb : Problem.Database ↪ List Bool :=
  ⟨fun D => encList encBits (dbWords D), fun _ _ h =>
    dbWords_injective ((encList encBits).injective h)⟩

/-- An instance as a bit string: the triple `(schema, query, database)`, encoded as
`encPair encSchema (encPair encQuery encDb)`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair encSchema (encPair encQuery encDb) (I.schema, I.query, I.db),
    fun I I' h => by
      have h' := (encPair encSchema (encPair encQuery encDb)).injective h
      cases I; cases I'
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      subst h1 h2 h3; rfl⟩

/-! ## Length of the encoding and size of the instance -/

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.bitLength n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, Problem.bitLength]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bitLength_le (n : ℕ) : Problem.bitLength n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Problem.bitLength]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) hn.ne').2 (Nat.lt_size_self n)
    omega

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := by
  simp [Problem.bitLength]

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * (encNat a.1).length + 1 +
      (a.2.map fun n => 2 * (encNat n).length + 1).sum := by
  simp only [encAtom, length_encPair, length_encList]

theorem length_encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 3 * Problem.atomSize a := by
  rw [length_encAtom, Problem.atomSize]
  have h1 := length_encNat_le a.1
  have h2 : (a.2.map fun n => 2 * (encNat n).length + 1).sum ≤
      (a.2.map fun n => 3 * Problem.bitLength n).sum := by
    apply List.sum_le_sum
    intro n _
    have := length_encNat_le n
    have := one_le_bitLength n
    omega
  have h3 : (a.2.map fun n => 3 * Problem.bitLength n).sum =
      3 * (a.2.map Problem.bitLength).sum := by
    rw [← List.sum_map_mul_left]
  omega

theorem atomSize_le (a : Problem.Atom) : Problem.atomSize a ≤ 2 * (encAtom a).length := by
  rw [length_encAtom, Problem.atomSize]
  have h1 := bitLength_le a.1
  have h2 : (a.2.map Problem.bitLength).sum ≤
      (a.2.map fun n => 2 * (encNat n).length + 1).sum := by
    apply List.sum_le_sum
    intro n _
    have := bitLength_le n
    omega
  omega

theorem one_le_atomSize (a : Problem.Atom) : 1 ≤ Problem.atomSize a := by
  rw [Problem.atomSize]; omega

theorem length_encSchema (σ : Problem.Schema) :
    (encSchema σ).length = (σ.map fun n => 2 * (encNat n).length + 1).sum :=
  length_encList _ _

theorem length_encQuery (q : Problem.Query) :
    (encQuery q).length = (q.map fun a => 2 * (encAtom a).length + 1).sum :=
  length_encList _ _

theorem length_encDb (D : Problem.Database) :
    (encDb D).length = D.sum fun a => 2 * (encAtom a).length + 1 := by
  change (encList encBits (dbWords D)).length = _
  rw [length_encList, dbWords, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq,
    ← Finset.sum_eq_multiset_sum, Finset.sum_map]
  rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encSchema I.schema).length + 1 +
      (2 * (encQuery I.query).length + 1 + (encDb I.db).length) := by
  change (encPair encSchema (encPair encQuery encDb) (I.schema, I.query, I.db)).length = _
  simp only [length_encPair]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun I => ?_⟩
  rw [length_enc, length_encSchema, length_encQuery, length_encDb, pow_one, Problem.size]
  have hs : (I.schema.map fun n => 2 * (encNat n).length + 1).sum ≤
      3 * (I.schema.map Problem.bitLength).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro n _
    have := length_encNat_le n
    have := one_le_bitLength n
    omega
  have hq : (I.query.map fun a => 2 * (encAtom a).length + 1).sum ≤
      7 * (I.query.map Problem.atomSize).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro a _
    have := length_encAtom_le a
    have := one_le_atomSize a
    omega
  have hd : (I.db.sum fun a => 2 * (encAtom a).length + 1) ≤
      7 * I.db.sum Problem.atomSize := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have := length_encAtom_le a
    have := one_le_atomSize a
    omega
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun I => ?_⟩
  rw [length_enc, length_encSchema, length_encQuery, length_encDb, pow_one, Problem.size]
  have hs : (I.schema.map Problem.bitLength).sum ≤
      (I.schema.map fun n => 2 * (encNat n).length + 1).sum := by
    apply List.sum_le_sum
    intro n _
    have := bitLength_le n
    omega
  have hq : (I.query.map Problem.atomSize).sum ≤
      (I.query.map fun a => 2 * (encAtom a).length + 1).sum := by
    apply List.sum_le_sum
    intro a _
    have := atomSize_le a
    omega
  have hd : I.db.sum Problem.atomSize ≤ I.db.sum fun a => 2 * (encAtom a).length + 1 := by
    apply Finset.sum_le_sum
    intro a _
    have := atomSize_le a
    omega
  omega

end Spec

/-- **Theorem 6.3** (first sentence) of Bienvenu, Figueira, Lafourcade (PODS 2025):
`eval-#ms_ACQ`, with the query part of the input and constant-free queries, is #P-hard under
polynomial-time 1-Turing (one-query, metric) reductions; instances are encoded by `Spec.enc`
and counts in binary by `encNat`. -/
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
