import Problem
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Bit-string encoding of edit-dist-bounded-fitting-existence

`Spec.enc` encodes a `Problem.Instance` with the library's standard framed encodings
(`Turing.MultiTapeTM.encNat`, `encUnary`, `encList`, `encPair`, `enc_structure`):

* a number (arity, relation symbol, variable, value) is written in binary (`encNat`);
* an atom `R(a₁, …, aₙ)` is the pair of `R` and the list `[a₁, …, aₙ]` (`encPair`);
* a CQ is the tuple (answer variables, body atoms), a data example the tuple (facts, tuple);
* an instance is the tuple (schema, query, positive examples, negative examples, bound), where
  the distance bound is written in **unary** (`encUnary`).

Every list is the concatenation of its framed elements (`encList`), and every field of a tuple
except the last is framed. The encoded length and `Problem.size` are linearly related
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom `R(a₁, …, aₙ)`: the framed binary relation symbol `R`, followed by the list of its
binary arguments. -/
abbrev encAtom : Problem.Atom ↪ List Bool := encPair encNat (encList encNat)

/-- A CQ: the framed list of its binary answer variables, followed by the list of its body
atoms. -/
enc_structure encCQ : Problem.CQ where
  answer : (encList encNat),
  body : (encList encAtom)

/-- A data example: the framed list of its facts, followed by the list of the binary values of
its tuple. -/
enc_structure encDataExample : Problem.DataExample where
  facts : (encList encAtom),
  tuple : (encList encNat)

/-- An instance: the framed schema (list of binary arities), the framed CQ, the framed lists of
positive and of negative examples, and finally the distance bound in unary. -/
enc_structure encInstance : Problem.Instance where
  schema : (encList encNat),
  query : encCQ,
  pos : (encList encDataExample),
  neg : (encList encDataExample),
  bound : encUnary

/-- The encoding of instances of edit-dist-bounded-fitting-existence as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Encoded lengths and their relation to `Problem.size` -/

open Problem

/-- A number in binary has `Nat.size` digits. -/
theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- Encoded length of an atom. -/
theorem length_encAtom (f : Atom) :
    (encAtom f).length = 2 * f.1.size + 1 + (encList encNat f.2).length := by
  simp only [encAtom, encPair_apply, List.length_append, length_frame, length_encNat]

/-- Encoded length of a CQ. -/
theorem length_encCQ (q : CQ) :
    (encCQ q).length = 2 * (encList encNat q.answer).length + 1 + (encList encAtom q.body).length := by
  simp only [encCQ_apply, encCQFields, encPair_apply, List.length_append, length_frame]

/-- Encoded length of a data example. -/
theorem length_encDataExample (e : DataExample) :
    (encDataExample e).length =
      2 * (encList encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp only [encDataExample_apply, encDataExampleFields, encPair_apply, List.length_append,
    length_frame]

/-- Encoded length of an instance. -/
theorem length_enc (x : Instance) :
    (enc x).length = 2 * (encList encNat x.schema).length + 1 + (2 * (encCQ x.query).length + 1 +
      (2 * (encList encDataExample x.pos).length + 1 +
      (2 * (encList encDataExample x.neg).length + 1 + x.bound))) := by
  simp only [enc, encInstance_apply, encInstanceFields, encPair_apply, List.length_append,
    length_frame, encUnary_apply, List.length_replicate]

/-- `Problem.bits n` is `Nat.size n`, or `1` for `n = 0`. -/
theorem size_le_bits (n : ℕ) : n.size ≤ bits n := le_max_left _ _
theorem bits_le (n : ℕ) : bits n ≤ n.size + 1 := max_le (by omega) (by omega)
theorem one_le_bits (n : ℕ) : 1 ≤ bits n := le_max_right _ _

/-- Upper bound for a list encoding from a per-element bound. -/
theorem length_encList_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, 2 * (e a).length + 1 ≤ k * s a) (l : List α) :
    (encList e l).length ≤ k * (l.map s).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add]; have := h a; omega

/-- Lower bound for a list encoding from a per-element bound. -/
theorem sum_le_length_encList {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, s a ≤ k * (2 * (e a).length + 1)) (l : List α) :
    (l.map s).sum ≤ k * (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    have := h a; omega

/-- Encoded length of a list of numbers versus `Problem.listSize`. -/
theorem listNat_upper (l : List ℕ) : (encList encNat l).length + 1 ≤ 2 * listSize l := by
  have := length_encList_le encNat (fun n => bits n + 1) 2
    (fun n => by rw [length_encNat]; have := size_le_bits n; omega) l
  unfold listSize; omega

theorem listNat_lower (l : List ℕ) : listSize l ≤ 2 * (encList encNat l).length + 1 := by
  have := sum_le_length_encList encNat (fun n => bits n + 1) 2
    (fun n => by rw [length_encNat]; have := bits_le n; omega) l
  unfold listSize; omega

/-- Encoded length of an atom versus `Problem.atomSize`. -/
theorem atom_upper (f : Atom) : 2 * (encAtom f).length + 1 ≤ 7 * atomSize f := by
  have h1 := listNat_upper f.2
  have h2 := size_le_bits f.1
  have h3 := one_le_bits f.1
  rw [length_encAtom]; unfold atomSize; omega

theorem atom_lower (f : Atom) : atomSize f ≤ 1 * (2 * (encAtom f).length + 1) := by
  have h1 := listNat_lower f.2
  have h2 := bits_le f.1
  rw [length_encAtom]; unfold atomSize; omega

/-- Encoded length of a CQ versus `Problem.cqSize`. -/
theorem cq_upper (q : CQ) : 2 * (encCQ q).length + 1 ≤ 14 * cqSize q := by
  have h1 := listNat_upper q.answer
  have h2 := length_encList_le encAtom atomSize 7 atom_upper q.body
  rw [length_encCQ]; unfold cqSize; omega

theorem cq_lower (q : CQ) : cqSize q ≤ (encCQ q).length + 1 := by
  have h1 := listNat_lower q.answer
  have h2 := sum_le_length_encList encAtom atomSize 1 atom_lower q.body
  rw [length_encCQ]; unfold cqSize; omega

/-- Encoded length of a data example versus `Problem.exampleSize`. -/
theorem ex_upper (e : DataExample) : 2 * (encDataExample e).length + 1 ≤ 28 * exampleSize e := by
  have h1 := listNat_upper e.tuple
  have h2 := length_encList_le encAtom atomSize 7 atom_upper e.facts
  rw [length_encDataExample]; unfold exampleSize; omega

theorem ex_lower (e : DataExample) : exampleSize e ≤ 1 * (2 * (encDataExample e).length + 1) := by
  have h1 := listNat_lower e.tuple
  have h2 := sum_le_length_encList encAtom atomSize 1 atom_lower e.facts
  rw [length_encDataExample]; unfold exampleSize; omega

/-- The encoded length of an instance is at most `56` times its size. -/
theorem enc_upper (x : Instance) : (enc x).length ≤ 56 * size x := by
  have h1 := listNat_upper x.schema
  have h2 := cq_upper x.query
  have h3 := length_encList_le encDataExample exampleSize 28 ex_upper x.pos
  have h4 := length_encList_le encDataExample exampleSize 28 ex_upper x.neg
  rw [length_enc]; unfold size; omega

/-- The size of an instance is at most its encoded length. -/
theorem enc_lower (x : Instance) : size x ≤ (enc x).length := by
  have h1 := listNat_lower x.schema
  have h2 := cq_lower x.query
  have h3 := sum_le_length_encList encDataExample exampleSize 1 ex_lower x.pos
  have h4 := sum_le_length_encList encDataExample exampleSize 1 ex_lower x.neg
  rw [length_enc]; unfold size; omega

/-- The encoding is polynomially (indeed linearly) bounded by `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨56, 1, fun i => by have := enc_upper i; rw [pow_one]; omega⟩

/-- `Problem.size` is polynomially (indeed linearly) bounded by the encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := enc_lower i; rw [pow_one]; omega⟩

end Spec

/-- Theorem 5.15(1) of ten Cate–Kolaitis–Lutz, "Query Repairs" (ICDT 2025):
edit-dist-bounded-fitting-existence, with the distance bound given in unary, is
`Σᵖ₂`-complete under polynomial-time many-one reductions. -/
def MainStatement : Prop := Cslib.Complexity.SigmaPComplete 2 Spec.enc {i | Problem.IsYes i}
