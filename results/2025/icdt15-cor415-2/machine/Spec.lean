import Problem
import CslibFrontier.Computability.Complexity.Classes.DP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Corollary 4.15, item 2 (DP-hardness for a bounded number of examples)

The instances of `Problem` are encoded as bit strings field by field, with the library's
framed encodings: natural numbers in binary (`encNat`), lists as the concatenation of their
framed elements (`encList`), and structures as the framed tuple of their fields
(`enc_structure`, built on `encPair`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom or fact: its relation name in binary, then its list of arguments in binary. -/
enc_structure encAtom : Problem.Atom where
  rel : encNat, args : (encList encNat)

/-- A CQ: its answer tuple, then its list of body atoms. -/
enc_structure encCQ : Problem.CQ where
  answer : (encList encNat), body : (encList encAtom)

/-- A data example: its list of facts, then its tuple. -/
enc_structure encExample : Problem.DataExample where
  facts : (encList encAtom), tuple : (encList encNat)

/-- An instance: the query `q`, the positive examples, the negative examples, and the
candidate `q'`. -/
enc_structure encInstance : Problem.Instance where
  query : encCQ, pos : (encList encExample), neg : (encList encExample),
  candidate : encCQ

/-- The encoding of the instances of ⪯^cod-specialization-verification. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length bounds -/

section Bounds

open Problem

private lemma encNat_length (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

private lemma one_le_numSize (n : ℕ) : 1 ≤ numSize n := le_max_left _ _

private lemma size_le_numSize (n : ℕ) : n.size ≤ numSize n := le_max_right _ _

private lemma numSize_le (n : ℕ) : numSize n ≤ (encNat n).length + 1 := by
  rw [encNat_length]; unfold numSize; omega

/-- Generic: an upper bound on a framed list from an elementwise upper bound. -/
private lemma encList_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, (e a).length ≤ k * s a) (h1 : ∀ a, 1 ≤ s a) (l : List α) :
    (encList e l).length ≤ (2 * k + 1) * (l.map s).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a; have := h1 a
    nlinarith

/-- Generic: a lower bound on a framed list from an elementwise lower bound. -/
private lemma le_encList {α : Type} (e : α ↪ List Bool) (s : α → ℕ)
    (h : ∀ a, s a ≤ (e a).length + 1) (l : List α) :
    (l.map s).sum ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a
    omega

private lemma one_le_atomSize (a : Atom) : 1 ≤ atomSize a := by
  unfold atomSize; omega

private lemma one_le_exampleSize (e : DataExample) : 1 ≤ exampleSize e := by
  unfold exampleSize; omega

private lemma encNat_le (n : ℕ) : (encNat n).length ≤ 1 * numSize n := by
  rw [encNat_length, one_mul]; exact size_le_numSize n

private lemma encAtom_le (a : Atom) : (encAtom a).length ≤ 3 * atomSize a := by
  have h1 := encList_le encNat numSize 1 encNat_le one_le_numSize a.args
  have h2 := encNat_le a.rel
  simp only [encAtom_apply, encAtomFields, length_encPair]
  unfold atomSize
  omega

private lemma encCQ_le (q : CQ) : (encCQ q).length ≤ 7 * cqSize q := by
  have h1 := encList_le encNat numSize 1 encNat_le one_le_numSize q.answer
  have h2 := encList_le encAtom atomSize 3 encAtom_le one_le_atomSize q.body
  simp only [encCQ_apply, encCQFields, length_encPair]
  unfold cqSize
  omega

private lemma encExample_le (e : DataExample) : (encExample e).length ≤ 15 * exampleSize e := by
  have h1 := encList_le encNat numSize 1 encNat_le one_le_numSize e.tuple
  have h2 := encList_le encAtom atomSize 3 encAtom_le one_le_atomSize e.facts
  simp only [encExample_apply, encExampleFields, length_encPair]
  unfold exampleSize
  omega

private lemma enc_le (i : Instance) : (enc i).length ≤ 64 * (size i + 1) := by
  have h1 := encCQ_le i.query
  have h2 := encCQ_le i.candidate
  have h3 := encList_le encExample exampleSize 15 encExample_le one_le_exampleSize i.pos
  have h4 := encList_le encExample exampleSize 15 encExample_le one_le_exampleSize i.neg
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair]
  unfold size
  omega

private lemma atomSize_le (a : Atom) : atomSize a ≤ (encAtom a).length + 1 := by
  have h1 := le_encList encNat numSize numSize_le a.args
  have h2 := numSize_le a.rel
  simp only [encAtom_apply, encAtomFields, length_encPair]
  unfold atomSize
  omega

private lemma cqSize_le (q : CQ) : cqSize q ≤ (encCQ q).length + 1 := by
  have h1 := le_encList encNat numSize numSize_le q.answer
  have h2 := le_encList encAtom atomSize atomSize_le q.body
  simp only [encCQ_apply, encCQFields, length_encPair]
  unfold cqSize
  omega

private lemma exampleSize_le (e : DataExample) : exampleSize e ≤ (encExample e).length + 1 := by
  have h1 := le_encList encNat numSize numSize_le e.tuple
  have h2 := le_encList encAtom atomSize atomSize_le e.facts
  simp only [encExample_apply, encExampleFields, length_encPair]
  unfold exampleSize
  omega

private lemma size_le (i : Instance) : size i ≤ (enc i).length + 1 := by
  have h1 := cqSize_le i.query
  have h2 := cqSize_le i.candidate
  have h3 := le_encList encExample exampleSize exampleSize_le i.pos
  have h4 := le_encList encExample exampleSize exampleSize_le i.neg
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair]
  unfold size
  omega

end Bounds

/-- The encoding is polynomially bounded by the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨64, 1, fun i => by simpa using enc_le i⟩

/-- The size of the instance is polynomially bounded by the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by simpa using size_le i⟩

end Spec

/-- Corollary 4.15, item 2: for some bound `N` on the number of input examples,
⪯^cod-specialization-verification restricted to inputs with at most `N` examples is DP-hard
under polynomial-time many-one reductions, with the instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.DPHard Spec.enc {i | Problem.IsYes q i}
