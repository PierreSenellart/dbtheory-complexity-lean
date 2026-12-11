import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith

/-!
# Encoding of ⪯^edit-dist-specialization-existence instances as bit strings

Every number (relation symbol, variable, value) is written in binary (`encNat`, little-endian,
`0` as the empty word). Lists are concatenations of framed elements (`encList`), and pairs and
records are tuples of framed components (`encPair`, `enc_structure`):

* an atom or fact `(R, [u₁, …, uₙ])` is the pair `encPair encNat (encList encNat)`;
* a CQ is the record `(head, body)`;
* a data example is the record `(facts, tuple)`;
* an instance is the record `(query, pos, neg)`.

The encoding length and `Problem.size` are within constant factors of each other
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-- Atoms and facts: the binary relation symbol, then the list of binary arguments. -/
def encAtom : Atom ↪ List Bool := encPair encNat (encList encNat)

/-- CQs: the list of answer variables, then the list of body atoms. -/
enc_structure encCQ : CQ where head : (encList encNat), body : (encList encAtom)

/-- Data examples: the list of facts, then the tuple of values. -/
enc_structure encDataExample : DataExample where
  facts : (encList encAtom), tuple : (encList encNat)

/-- Instances `(q, E⁺, E⁻)`: the query, the positive examples, then the negative examples. -/
enc_structure encInstance : Instance where
  query : encCQ, pos : (encList encDataExample), neg : (encList encDataExample)

/-- The encoding of instances of ⪯^edit-dist-specialization-existence as bit strings. -/
def enc : Instance ↪ List Bool := encInstance

/-! ## Length bounds -/

theorem len_encNat_le_bits (n : ℕ) : (encNat n).length ≤ bits n := by
  rw [length_encNat_eq_size, bits]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.size_eq_log_two_add_one hn.ne']

theorem bits_le_len_encNat (n : ℕ) : bits n ≤ (encNat n).length + 1 := by
  rw [length_encNat_eq_size, bits]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.size_eq_log_two_add_one hn.ne']
    omega

theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by simp [bits]

theorem len_encList_nat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * (l.map bits).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := len_encNat_le_bits a
    have := one_le_bits a
    omega

theorem sum_bits_le_len_encList (l : List ℕ) :
    (l.map bits).sum ≤ (encList encNat l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := bits_le_len_encNat a
    omega

theorem len_encAtom_le (f : Atom) : (encAtom f).length ≤ 3 * atomSize f := by
  simp only [encAtom, length_encPair, atomSize]
  have := len_encNat_le_bits f.1
  have := len_encList_nat_le f.2
  omega

theorem atomSize_le_len_encAtom (f : Atom) : atomSize f ≤ (encAtom f).length + 1 := by
  simp only [encAtom, length_encPair, atomSize]
  have := bits_le_len_encNat f.1
  have := sum_bits_le_len_encList f.2
  omega

theorem one_le_atomSize (f : Atom) : 1 ≤ atomSize f := by simp [atomSize]; omega

theorem len_encList_atom_le (l : List Atom) :
    (encList encAtom l).length ≤ 7 * atomsSize l := by
  rw [length_encList, atomsSize]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := len_encAtom_le a
    have := one_le_atomSize a
    omega

theorem atomsSize_le_len_encList (l : List Atom) :
    atomsSize l ≤ (encList encAtom l).length := by
  rw [length_encList, atomsSize]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := atomSize_le_len_encAtom a
    omega

theorem len_encCQ_le (q : CQ) : (encCQ q).length ≤ 7 * q.size := by
  simp only [encCQ_apply, encCQFields, length_encPair, CQ.size]
  have := len_encList_nat_le q.head
  have := len_encList_atom_le q.body
  omega

theorem cqSize_le_len_encCQ (q : CQ) : q.size ≤ (encCQ q).length := by
  simp only [encCQ_apply, encCQFields, length_encPair, CQ.size]
  have := sum_bits_le_len_encList q.head
  have := atomsSize_le_len_encList q.body
  omega

theorem len_encDataExample_le (e : DataExample) :
    (encDataExample e).length ≤ 14 * e.size := by
  simp only [encDataExample_apply, encDataExampleFields, length_encPair, DataExample.size]
  have := len_encList_nat_le e.tuple
  have := len_encList_atom_le e.facts
  omega

theorem size_le_len_encDataExample (e : DataExample) :
    e.size ≤ (encDataExample e).length := by
  simp only [encDataExample_apply, encDataExampleFields, length_encPair, DataExample.size]
  have := sum_bits_le_len_encList e.tuple
  have := atomsSize_le_len_encList e.facts
  omega

theorem len_encList_dataExample_le (l : List DataExample) :
    (encList encDataExample l).length ≤ 29 * (l.map DataExample.size).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := len_encDataExample_le a
    have : 1 ≤ a.size := by simp only [DataExample.size]; omega
    omega

theorem sum_size_le_len_encList_dataExample (l : List DataExample) :
    (l.map DataExample.size).sum ≤ (encList encDataExample l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := size_le_len_encDataExample a
    omega

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨58, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, Problem.size, pow_one]
  have := len_encCQ_le i.query
  have := len_encList_dataExample_le i.pos
  have := len_encList_dataExample_le i.neg
  omega

/-- The size of an instance is at most the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, Problem.size, pow_one]
  have := cqSize_le_len_encCQ i.query
  have := sum_size_le_len_encList_dataExample i.pos
  have := sum_size_le_len_encList_dataExample i.neg
  omega

end Spec

/-- Theorem 5.15 (item 2, first sentence, with the closing sentence) of ten Cate, Kolaitis,
Lutz, *Query Repairs* (ICDT 2025), for ⪯^edit-dist-specialization-existence: the problem is
coNExpTime-complete under polynomial-time many-one reductions, with instances encoded by
`Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc}) Spec.enc {i | Problem.IsYes i}
