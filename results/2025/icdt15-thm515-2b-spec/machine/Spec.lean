import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement: ⪯^edit-dist-specialization-existence with a bounded number of examples is
# coNP-complete

Ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025), Theorem 5.15, item 2, second sentence,
carried over to specializations by the closing sentence of the theorem.

The instances of `Problem` are encoded as bit strings with the library's standard combinators:
natural numbers in binary (`encNat`, least significant bit first), lists as the concatenation
of their framed elements (`encList`), pairs as the framed first component followed by the
second (`encPair`). Every structure of `Problem` is encoded as the tuple of its fields.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- A fact `R(a₁, …, aₙ)` is encoded as the pair `(R, [a₁, …, aₙ])`. -/
def encFact : Problem.Fact ↪ List Bool :=
  (⟨fun f => (f.rel, f.args), by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ : Problem.Fact ↪ ℕ × List ℕ).trans
    (encPair encNat (encList encNat))

/-- A data example `(I, a)` is encoded as the pair (list of facts of `I`, tuple `a`). -/
def encDataExample : Problem.DataExample ↪ List Bool :=
  (⟨fun e => (e.facts, e.tuple), by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ : Problem.DataExample ↪ List Problem.Fact × List ℕ).trans
    (encPair (encList encFact) (encList encNat))

/-- A CQ is encoded as the pair (answer variables, body atoms). -/
def encCQ : Problem.CQ ↪ List Bool :=
  (⟨fun q => (q.head, q.body), by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ : Problem.CQ ↪ List ℕ × List Problem.Fact).trans
    (encPair (encList encNat) (encList encFact))

/-- A collection of labeled examples is encoded as the pair (positive examples, negative
examples). -/
def encExamples : Problem.Examples ↪ List Bool :=
  (⟨fun E => (E.pos, E.neg), by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ : Problem.Examples ↪ List Problem.DataExample × List Problem.DataExample).trans
    (encPair (encList encDataExample) (encList encDataExample))

/-- The encoding of instances: an annotated CQ `(q, E)` is encoded as the pair `(q, E)`. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨fun x => (x.query, x.examples), by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ : Problem.Instance ↪ Problem.CQ × Problem.Examples).trans
    (encPair encCQ encExamples)

/-! ## Length of the encoding versus `Problem.size` -/

section Length

variable {α : Type}

private lemma length_encList_cons (e : α ↪ List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  simp [length_frame]

private lemma listSize_cons (s : α → ℕ) (a : α) (l : List α) :
    Problem.listSize s (a :: l) = 1 + s a + Problem.listSize s l := by
  simp only [Problem.listSize, List.length_cons, List.map_cons, List.sum_cons]
  omega

private lemma listSize_nil (s : α → ℕ) : Problem.listSize s [] = 0 := by
  simp [Problem.listSize]

private lemma encList_le {e : α ↪ List Bool} {s : α → ℕ} {c : ℕ}
    (h : ∀ a, (e a).length ≤ c * s a) (l : List α) :
    (encList e l).length ≤ (2 * c + 1) * Problem.listSize s l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [length_encList_cons, listSize_cons]
    have ha := h a
    nlinarith

private lemma le_encList {e : α ↪ List Bool} {s : α → ℕ} {c : ℕ}
    (h : ∀ a, s a ≤ c * ((e a).length + 1)) (l : List α) :
    Problem.listSize s l ≤ (c + 1) * (encList e l).length := by
  induction l with
  | nil => simp [listSize_nil]
  | cons a l ih =>
    rw [length_encList_cons, listSize_cons]
    have ha := h a
    nlinarith

private lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private lemma encNat_le (n : ℕ) : (encNat n).length ≤ 1 * Problem.natSize n := by
  rw [length_encNat, Problem.natSize]; omega

private lemma le_encNat (n : ℕ) : Problem.natSize n ≤ 1 * ((encNat n).length + 1) := by
  rw [length_encNat, Problem.natSize]; omega

private lemma length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * (encNat f.rel).length + 1 + (encList encNat f.args).length := by
  simp [encFact, length_frame]
  rfl

private lemma encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * f.size := by
  have h1 := encNat_le f.rel
  have h2 := encList_le encNat_le f.args
  rw [length_encFact, Problem.Fact.size]
  omega

private lemma le_encFact (f : Problem.Fact) : f.size ≤ 2 * ((encFact f).length + 1) := by
  have h1 := le_encNat f.rel
  have h2 := le_encList le_encNat f.args
  rw [length_encFact, Problem.Fact.size]
  omega

private lemma length_encDataExample (e : Problem.DataExample) :
    (encDataExample e).length =
      2 * (encList encFact e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp [encDataExample, -encList_cons, length_frame]
  rfl

private lemma encDataExample_le (e : Problem.DataExample) :
    (encDataExample e).length ≤ 14 * e.size := by
  have h1 := encList_le encFact_le e.facts
  have h2 := encList_le encNat_le e.tuple
  rw [length_encDataExample, Problem.DataExample.size]
  omega

private lemma le_encDataExample (e : Problem.DataExample) :
    e.size ≤ 3 * ((encDataExample e).length + 1) := by
  have h1 := le_encList le_encFact e.facts
  have h2 := le_encList le_encNat e.tuple
  rw [length_encDataExample, Problem.DataExample.size]
  omega

private lemma length_encCQ (q : Problem.CQ) :
    (encCQ q).length =
      2 * (encList encNat q.head).length + 1 + (encList encFact q.body).length := by
  simp [encCQ, -encList_cons, length_frame]
  rfl

private lemma encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 7 * q.size := by
  have h1 := encList_le encNat_le q.head
  have h2 := encList_le encFact_le q.body
  rw [length_encCQ, Problem.CQ.size]
  omega

private lemma le_encCQ (q : Problem.CQ) : q.size ≤ 3 * (encCQ q).length := by
  have h1 := le_encList le_encNat q.head
  have h2 := le_encList le_encFact q.body
  rw [length_encCQ, Problem.CQ.size]
  omega

private lemma length_enc (x : Problem.Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encList encDataExample x.examples.pos).length + 1 +
        (encList encDataExample x.examples.neg).length) := by
  simp [enc, encExamples, -encList_cons, length_frame]
  rfl

end Length

/-- The encoding is at most polynomially (here: linearly) longer than the size of the
instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨60, 1, fun x => ?_⟩
  have h0 := encCQ_le x.query
  have h1 := encList_le encDataExample_le x.examples.pos
  have h2 := encList_le encDataExample_le x.examples.neg
  rw [length_enc, Problem.size, pow_one]
  omega

/-- The size of an instance is at most polynomially (here: linearly) larger than the length
of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨4, 1, fun x => ?_⟩
  have h0 := le_encCQ x.query
  have h1 := le_encList le_encDataExample x.examples.pos
  have h2 := le_encList le_encDataExample x.examples.neg
  rw [length_enc, Problem.size, pow_one]
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 5.15, item 2, second sentence, for ⪯^edit-dist-specialization-existence (by the
closing sentence of the theorem): for every query arity and every bound on the number of
examples the problem is in coNP, and for some value of the fixed part it is coNP-hard. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ coNP Spec.enc) ∧
  (∃ q, coNPHard Spec.enc {i | Problem.IsYes q i})
