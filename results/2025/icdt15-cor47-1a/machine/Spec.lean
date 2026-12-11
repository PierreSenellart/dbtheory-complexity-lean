import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Corollary 4.7(1), first sentence

`⪯^cod`-generalization-existence is coNExpTime-complete, under polynomial-time many-one
reductions, with instances encoded as bit strings by `Spec.enc`.

The encoding is built from the library's standard embeddings: binary numbers (`encNat`, little
endian, `0` being the empty word), framed pairs (`encPair`) and framed lists (`encList`).

* an atom / fact `(R, [a₁, …, aₙ])` : `encPair encNat (encList encNat)`;
* a CQ: the right-nested framed tuple of its head (`encList encNat`) and its body
  (`encList encAtom`);
* a data example: the tuple of its facts (`encList encAtom`) and its tuple (`encList encNat`);
* an instance: the tuple of its query (`encCQ`), its positive examples and its negative
  examples (both `encList encExample`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Atoms and facts `(R, [a₁, …, aₙ])`: the framed binary relation symbol followed by the list
of the binary arguments. -/
def encAtom : Problem.Atom ↪ List Bool := encPair encNat (encList encNat)

/-- Conjunctive queries, as the framed tuple of their head and body. -/
enc_structure encCQ : Problem.CQ where head : (encList encNat), body : (encList encAtom)

/-- Data examples, as the framed tuple of their facts and tuple. -/
enc_structure encExample : Problem.DataExample where
  facts : (encList encAtom), tuple : (encList encNat)

/-- Instances `(q, E⁺, E⁻)`, as the framed tuple of the query, the positive examples and the
negative examples. -/
enc_structure encInstance : Problem.Instance where
  query : encCQ, pos : (encList encExample), neg : (encList encExample)

/-- The encoding of instances of `⪯^cod`-generalization-existence as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Length bounds -/

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.numSize n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Problem.numSize]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : n.size ≤ Nat.log 2 n + 1 := by
      rw [Nat.size_le]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    exact this

theorem numSize_le (n : ℕ) : Problem.numSize n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Problem.numSize]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log 2 n < n.size :=
      Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self n)
    omega

theorem length_encNats_le (l : List ℕ) :
    (encList encNat l).length ≤ 2 * Problem.listSize l := by
  induction l with
  | nil => simp [Problem.listSize]
  | cons a l ih =>
    have := length_encNat_le a
    simp only [Problem.listSize, encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem listSize_le (l : List ℕ) :
    Problem.listSize l ≤ 2 * (encList encNat l).length + 1 := by
  induction l with
  | nil => simp [Problem.listSize]
  | cons a l ih =>
    have := numSize_le a
    simp only [Problem.listSize, encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem length_encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 2 * Problem.atomSize a := by
  have h1 := length_encNat_le a.1
  have h2 := length_encNats_le a.2
  simp only [encAtom, Problem.atomSize, length_encPair]
  omega

theorem atomSize_le (a : Problem.Atom) : Problem.atomSize a ≤ 2 * (encAtom a).length + 1 := by
  have h1 := numSize_le a.1
  have h2 := listSize_le a.2
  simp only [encAtom, Problem.atomSize, length_encPair]
  omega

theorem atomSize_pos (a : Problem.Atom) : 1 ≤ Problem.atomSize a := by
  simp only [Problem.atomSize]; omega

theorem length_encAtoms_le (l : List Problem.Atom) :
    (encList encAtom l).length ≤ 5 * Problem.atomsSize l := by
  induction l with
  | nil => simp [Problem.atomsSize]
  | cons a l ih =>
    have := length_encAtom_le a
    have := atomSize_pos a
    simp only [Problem.atomsSize, encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem atomsSize_le (l : List Problem.Atom) :
    Problem.atomsSize l ≤ (encList encAtom l).length + 1 := by
  induction l with
  | nil => simp [Problem.atomsSize]
  | cons a l ih =>
    have := atomSize_le a
    simp only [Problem.atomsSize, encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem listSize_pos (l : List ℕ) : 1 ≤ Problem.listSize l := by
  simp only [Problem.listSize]; omega

theorem atomsSize_pos (l : List Problem.Atom) : 1 ≤ Problem.atomsSize l := by
  simp only [Problem.atomsSize]; omega

theorem length_encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 5 * Problem.cqSize q := by
  have h1 := length_encNats_le q.head
  have h2 := length_encAtoms_le q.body
  have h3 := listSize_pos q.head
  simp only [encCQ_apply, encCQFields, Problem.cqSize, length_encPair] at *
  omega

theorem cqSize_le (q : Problem.CQ) : Problem.cqSize q ≤ (encCQ q).length + 1 := by
  have h1 := listSize_le q.head
  have h2 := atomsSize_le q.body
  simp only [encCQ_apply, encCQFields, Problem.cqSize, length_encPair] at *
  omega

theorem length_encExample_le (e : Problem.DataExample) :
    (encExample e).length ≤ 11 * Problem.exampleSize e := by
  have h1 := length_encAtoms_le e.facts
  have h2 := length_encNats_le e.tuple
  have h3 := atomsSize_pos e.facts
  simp only [encExample_apply, encExampleFields, Problem.exampleSize, length_encPair] at *
  omega

theorem exampleSize_le (e : Problem.DataExample) :
    Problem.exampleSize e ≤ 2 * (encExample e).length := by
  have h1 := atomsSize_le e.facts
  have h2 := listSize_le e.tuple
  simp only [encExample_apply, encExampleFields, Problem.exampleSize, length_encPair] at *
  omega

theorem exampleSize_pos (e : Problem.DataExample) : 1 ≤ Problem.exampleSize e := by
  have := atomsSize_pos e.facts
  simp only [Problem.exampleSize]; omega

theorem length_encExamples_le (l : List Problem.DataExample) :
    (encList encExample l).length ≤ 23 * ((l.map Problem.exampleSize).sum + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := length_encExample_le a
    have := exampleSize_pos a
    simp only [encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem examplesSize_le (l : List Problem.DataExample) :
    (l.map Problem.exampleSize).sum + 1 ≤ (encList encExample l).length + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := exampleSize_le a
    simp only [encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem length_enc_le' (i : Problem.Instance) : (enc i).length ≤ 50 * Problem.size i := by
  have h1 := length_encCQ_le i.query
  have h2 := length_encExamples_le i.pos
  have h3 := length_encExamples_le i.neg
  simp only [enc, encInstance_apply, encInstanceFields, Problem.size, length_encPair] at *
  omega

theorem size_le_enc' (i : Problem.Instance) : Problem.size i ≤ (enc i).length + 1 := by
  have h1 := cqSize_le i.query
  have h2 := examplesSize_le i.pos
  have h3 := examplesSize_le i.neg
  simp only [enc, encInstance_apply, encInstanceFields, Problem.size, length_encPair] at *
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨50, 1, fun i => by have := length_enc_le' i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := size_le_enc' i; rw [pow_one]; omega⟩

end Spec

/-- Corollary 4.7(1), first sentence: `⪯^cod`-generalization-existence is coNExpTime-complete
under polynomial-time many-one reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc}) Spec.enc {i | Problem.IsYes i}
