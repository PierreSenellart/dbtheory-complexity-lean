import Problem
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Encoding of the instances of ⪯^edit-dist-specialization-verification as bit strings

The encoding is assembled from the library's standard encodings:

* a natural number (relation name, variable or value) is `encNat`, its binary digits, least
  significant first;
* a list is `encList`, the concatenation of its framed elements (`frame`: every bit `b` becomes
  `[true, b]`, followed by `[false]`);
* a pair is `encPair`, its framed first component followed by its second component.

An atom is the pair (relation name, argument list); a CQ is the pair (head, body); a data example
is the pair (facts, tuple); an instance is the tuple (query, positive examples, negative
examples, candidate), nested to the right.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ### The encoding -/

/-- An atom `R(u₁, …, uₙ)` as the pair of its relation name and its argument list. -/
def encAtom : Atom ↪ List Bool :=
  (⟨fun f => (f.rel, f.args), fun f g h => by
      cases f; cases g; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩ :
      Atom ↪ ℕ × List ℕ).trans (encPair encNat (encList encNat))

/-- A CQ as the pair of its list of answer variables and its list of body atoms. -/
def encCQ : CQ ↪ List Bool :=
  (⟨fun q => (q.head, q.body), fun q r h => by
      cases q; cases r; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩ :
      CQ ↪ List ℕ × List Atom).trans (encPair (encList encNat) (encList encAtom))

/-- A data example as the pair of its list of facts and its tuple of values. -/
def encDataExample : DataExample ↪ List Bool :=
  (⟨fun e => (e.facts, e.tuple), fun e e' h => by
      cases e; cases e'; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩ :
      DataExample ↪ List Atom × List ℕ).trans (encPair (encList encAtom) (encList encNat))

/-- An instance as the tuple (query, positive examples, negative examples, candidate). -/
def enc : Instance ↪ List Bool :=
  (⟨fun x => (x.query, x.pos, x.neg, x.candidate), fun x y h => by
      cases x; cases y; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl⟩ :
      Instance ↪ CQ × List DataExample × List DataExample × CQ).trans
    (encPair encCQ (encPair (encList encDataExample)
      (encPair (encList encDataExample) encCQ)))

/-! ### Length of the encoding versus `Problem.size` -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma length_encList_le {α : Type} (e : α ↪ List Bool) (g : α → ℕ) (c : ℕ) (l : List α)
    (h : ∀ a ∈ l, 2 * (e a).length + 1 ≤ c * g a) :
    (encList e l).length ≤ c * (l.map g).sum := by
  rw [length_encList, ← List.sum_map_mul_left]
  exact List.sum_le_sum h

lemma sum_le_length_encList {α : Type} (e : α ↪ List Bool) (g : α → ℕ) (c : ℕ) (l : List α)
    (h : ∀ a ∈ l, g a ≤ c * (2 * (e a).length + 1)) :
    (l.map g).sum ≤ c * (encList e l).length := by
  rw [length_encList, ← List.sum_map_mul_left]
  exact List.sum_le_sum h

lemma length_bits_le_bitLen (n : ℕ) : n.bits.length ≤ bitLen n := by
  rw [Nat.size_eq_bits_len, Nat.size_le, bitLen]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

lemma bitLen_le_length_bits (n : ℕ) : bitLen n ≤ n.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, bitLen]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.log_lt_of_lt_pow hn.ne' (Nat.lt_size_self n)
    omega

lemma nums_le (l : List ℕ) : (encList encNat l).length ≤ 2 * numsSize l := by
  apply length_encList_le
  intro a _
  have := length_bits_le_bitLen a
  simp only [encNat_apply]
  omega

lemma nums_ge (l : List ℕ) : numsSize l ≤ 2 * (encList encNat l).length := by
  apply sum_le_length_encList
  intro a _
  have := bitLen_le_length_bits a
  simp only [encNat_apply]
  omega

lemma length_encAtom (f : Atom) :
    (encAtom f).length = 2 * f.rel.bits.length + 1 + (encList encNat f.args).length := by
  simp [encAtom]; rfl

lemma atom_le (f : Atom) : (encAtom f).length ≤ 2 * f.size := by
  have := length_bits_le_bitLen f.rel
  have := nums_le f.args
  rw [length_encAtom, Atom.size]
  omega

lemma atom_ge (f : Atom) : f.size ≤ 2 * (encAtom f).length := by
  have := bitLen_le_length_bits f.rel
  have := nums_ge f.args
  rw [length_encAtom, Atom.size]
  omega

lemma atoms_le (l : List Atom) : (encList encAtom l).length ≤ 5 * atomsSize l := by
  apply length_encList_le
  intro a _
  have := atom_le a
  have : 1 ≤ a.size := by simp only [Atom.size]; omega
  omega

lemma atoms_ge (l : List Atom) : atomsSize l ≤ 2 * (encList encAtom l).length := by
  apply sum_le_length_encList
  intro a _
  have := atom_ge a
  omega

lemma length_encCQ (q : CQ) :
    (encCQ q).length = 2 * (encList encNat q.head).length + 1 +
      (encList encAtom q.body).length := by
  simp [encCQ]; rfl

lemma cq_le (q : CQ) : (encCQ q).length ≤ 5 * q.size + 1 := by
  have := nums_le q.head
  have := atoms_le q.body
  rw [length_encCQ, CQ.size]
  omega

lemma cq_ge (q : CQ) : q.size ≤ 2 * (encCQ q).length := by
  have := nums_ge q.head
  have := atoms_ge q.body
  rw [length_encCQ, CQ.size]
  omega

lemma length_encDataExample (e : DataExample) :
    (encDataExample e).length = 2 * (encList encAtom e.facts).length + 1 +
      (encList encNat e.tuple).length := by
  simp [encDataExample]; rfl

lemma example_le (e : DataExample) : (encDataExample e).length ≤ 10 * e.size := by
  have := atoms_le e.facts
  have := nums_le e.tuple
  rw [length_encDataExample, DataExample.size]
  omega

lemma example_ge (e : DataExample) : e.size ≤ 2 * (encDataExample e).length := by
  have := atoms_ge e.facts
  have := nums_ge e.tuple
  rw [length_encDataExample, DataExample.size]
  omega

lemma examples_le (l : List DataExample) :
    (encList encDataExample l).length ≤ 21 * (l.map DataExample.size).sum := by
  apply length_encList_le
  intro a _
  have := example_le a
  have : 1 ≤ a.size := by simp only [DataExample.size]; omega
  omega

lemma examples_ge (l : List DataExample) :
    (l.map DataExample.size).sum ≤ 2 * (encList encDataExample l).length := by
  apply sum_le_length_encList
  intro a _
  have := example_ge a
  omega

lemma length_enc (x : Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encList encDataExample x.pos).length + 1 +
        (2 * (encList encDataExample x.neg).length + 1 + (encCQ x.candidate).length)) := by
  simp [enc]; rfl

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨50, 1, fun x => ?_⟩
  have := cq_le x.query
  have := cq_le x.candidate
  have := examples_le x.pos
  have := examples_le x.neg
  rw [length_enc, pow_one, Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun x => ?_⟩
  have := cq_ge x.query
  have := cq_ge x.candidate
  have := examples_ge x.pos
  have := examples_ge x.neg
  rw [length_enc, pow_one, Problem.size]
  omega

end Spec

-- Theorem 5.15(3) with the closing sentence of the theorem, for
-- ⪯^edit-dist-specialization-verification: the problem is in `Σᵖ₃` and is `Πᵖ₂`-hard, with
-- respect to the encoding `Spec.enc` of its instances.
open Cslib.Complexity in
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ SigmaP 3 Spec.enc) ∧ PiPHard 2 Spec.enc {i | Problem.IsYes i}
