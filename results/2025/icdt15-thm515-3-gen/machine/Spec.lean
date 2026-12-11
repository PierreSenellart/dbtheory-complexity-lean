import Problem
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 5.15(3) for `⪯^edit-dist`-generalization-verification

Encoding of the instances of `Problem` as bit strings, with the library's standard encodings:
natural numbers in binary (`encNat`), lists as concatenations of framed elements (`encList`),
pairs as a framed first component followed by the second (`encPair`), and structures as the
right-nested tuple of their fields (`enc_structure`). The encoding length and `Problem.size`
are polynomially (in fact linearly) related, in both directions.
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom `(R, [t₁, …, tₙ])`: the relation symbol in binary (framed), then the list of its
arguments, each in binary and framed. -/
def encAtom : Problem.Atom ↪ List Bool := encPair encNat (encList encNat)

/-- A CQ: its answer variables (a list of binary numbers), framed, then its body atoms
(a list of atoms). -/
enc_structure encCQ : Problem.CQ where answer : (encList encNat), body : (encList encAtom)

/-- A data example: its facts (a list of atoms), framed, then its tuple (a list of binary
numbers). -/
enc_structure encExample : Problem.DataExample where
  facts : (encList encAtom), tuple : (encList encNat)

/-- An instance: the query `q`, the positive examples, the negative examples (each framed),
then the candidate `q'`. -/
enc_structure encInstance : Problem.Instance where
  query : encCQ, pos : (encList encExample), neg : (encList encExample), candidate : encCQ

/-- The encoding of the instances of `⪯^edit-dist`-generalization-verification as bit
strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length bounds -/

private theorem sum_le_mul_sum {α : Type*} (l : List α) (f g : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ l, f a ≤ k * g a) : (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at h ⊢
    have h1 := h a (Or.inl rfl)
    have h2 := ih fun b hb => h b (Or.inr hb)
    rw [Nat.mul_add]; omega

private theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

private theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.numSize n := by
  rw [length_encNat]; exact le_max_left _ _

private theorem numSize_le (n : ℕ) : Problem.numSize n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat, Problem.numSize]; omega

private theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := le_max_right _ _

private theorem length_encList_le (enc' : α ↪ List Bool) (l : List α) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, (enc' a).length ≤ k * s a) (h1 : ∀ a, 1 ≤ s a) :
    (encList enc' l).length ≤ (2 * k + 1) * (l.map s).sum := by
  rw [length_encList]
  refine sum_le_mul_sum _ _ _ _ fun a _ => ?_
  have := h a; have := h1 a
  nlinarith

private theorem le_length_encList (enc' : α ↪ List Bool) (l : List α) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, s a ≤ k * (2 * (enc' a).length + 1)) :
    (l.map s).sum ≤ k * (encList enc' l).length := by
  rw [length_encList]
  exact sum_le_mul_sum _ _ _ _ fun a _ => h a

private theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * Problem.listSize l := by
  have := length_encList_le encNat l Problem.numSize 1 (fun a => by simpa using length_encNat_le a)
    one_le_numSize
  rw [Problem.listSize]; omega

private theorem listSize_le (l : List ℕ) :
    Problem.listSize l ≤ (encList encNat l).length + 1 := by
  have := le_length_encList encNat l Problem.numSize 1 (fun a => by simpa using numSize_le a)
  rw [Problem.listSize]; omega

private theorem length_encAtom_le (α : Problem.Atom) :
    (encAtom α).length ≤ 3 * Problem.atomSize α := by
  have h1 := length_encNat_le α.1
  have h2 := length_encList_encNat_le α.2
  simp only [encAtom, length_encPair, Problem.atomSize]
  omega

private theorem atomSize_le (α : Problem.Atom) :
    Problem.atomSize α ≤ 2 * (2 * (encAtom α).length + 1) := by
  have h1 := numSize_le α.1
  have h2 := listSize_le α.2
  simp only [encAtom, length_encPair, Problem.atomSize]
  omega

private theorem one_le_atomSize (α : Problem.Atom) : 1 ≤ Problem.atomSize α := by
  simp only [Problem.atomSize]; omega

private theorem length_encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 7 * Problem.cqSize q := by
  have h1 := length_encList_encNat_le q.answer
  have h2 := length_encList_le encAtom q.body Problem.atomSize 3 length_encAtom_le
    one_le_atomSize
  simp only [encCQ_apply, encCQFields, length_encPair, Problem.cqSize]
  omega

private theorem cqSize_le (q : Problem.CQ) : Problem.cqSize q ≤ 2 * (encCQ q).length + 2 := by
  have h1 := listSize_le q.answer
  have h2 := le_length_encList encAtom q.body Problem.atomSize 2 atomSize_le
  simp only [encCQ_apply, encCQFields, length_encPair, Problem.cqSize]
  omega

private theorem length_encExample_le (e : Problem.DataExample) :
    (encExample e).length ≤ 15 * Problem.exampleSize e := by
  have h1 := length_encList_encNat_le e.tuple
  have h2 := length_encList_le encAtom e.facts Problem.atomSize 3 length_encAtom_le
    one_le_atomSize
  simp only [encExample_apply, encExampleFields, length_encPair, Problem.exampleSize]
  omega

private theorem exampleSize_le (e : Problem.DataExample) :
    Problem.exampleSize e ≤ 2 * (2 * (encExample e).length + 1) := by
  have h1 := listSize_le e.tuple
  have h2 := le_length_encList encAtom e.facts Problem.atomSize 2 atomSize_le
  simp only [encExample_apply, encExampleFields, length_encPair, Problem.exampleSize]
  omega

private theorem one_le_exampleSize (e : Problem.DataExample) : 1 ≤ Problem.exampleSize e := by
  simp only [Problem.exampleSize]; omega

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨64, 1, fun i => ?_⟩
  have h1 := length_encCQ_le i.query
  have h2 := length_encList_le encExample i.pos Problem.exampleSize 15 length_encExample_le
    one_le_exampleSize
  have h3 := length_encList_le encExample i.neg Problem.exampleSize 15 length_encExample_le
    one_le_exampleSize
  have h4 := length_encCQ_le i.candidate
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, Problem.size, pow_one]
  omega

/-- The size of an instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  have h1 := cqSize_le i.query
  have h2 := le_length_encList encExample i.pos Problem.exampleSize 2 exampleSize_le
  have h3 := le_length_encList encExample i.neg Problem.exampleSize 2 exampleSize_le
  have h4 := cqSize_le i.candidate
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, Problem.size, pow_one]
  omega

end Spec

/-! Theorem 5.15(3) of ten Cate, Kolaitis and Lutz, "Query Repairs", for generalizations:
`⪯^edit-dist`-generalization-verification, with instances encoded by `Spec.enc`, is in `Σ^p_3`
and is `Π^p_2`-hard under polynomial-time many-one reductions. -/

open Cslib.Complexity in
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ SigmaP 3 Spec.enc) ∧ PiPHard 2 Spec.enc {i | Problem.IsYes i}
