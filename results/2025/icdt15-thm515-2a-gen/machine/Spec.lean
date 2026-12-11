import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# The statement of Theorem 5.15 (item 2) for ⪯^edit-dist-generalization-existence

Instances `Problem.Instance` are encoded as bit strings with the library's standard
self-delimiting encodings:

* natural numbers (relation symbols, variables, values) by `Turing.MultiTapeTM.encNat`,
  their little-endian binary digits;
* lists by `Turing.MultiTapeTM.encList`, the concatenation of the framed encodings of the
  elements;
* pairs by `Turing.MultiTapeTM.encPair`, the framed first component followed by the second.

An atom is the pair `(rel, args)`, a CQ the pair `(head, body)`, a data example the pair
`(facts, tuple)`, and an instance the nested pair `(query, (pos, neg))`.

`MainStatement` says that the set of yes-instances is complete for coNEXP (the class of
problems whose complement is in `NEXP`) under polynomial-time many-one reductions, with
respect to the encoding `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-- Atoms `R(a₁, …, aₙ)` encoded as the pair `(R, [a₁, …, aₙ])`. -/
def encAtom : Atom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encNat) (a.rel, a.args), fun a b h => by
    have := (encPair encNat (encList encNat)).injective h
    cases a; cases b; simp_all⟩

/-- CQs encoded as the pair `(head, body)`. -/
def encCQ : CQ ↪ List Bool :=
  ⟨fun q => encPair (encList encNat) (encList encAtom) (q.head, q.body), fun a b h => by
    have := (encPair (encList encNat) (encList encAtom)).injective h
    cases a; cases b; simp_all⟩

/-- Data examples encoded as the pair `(facts, tuple)`. -/
def encExample : DataExample ↪ List Bool :=
  ⟨fun e => encPair (encList encAtom) (encList encNat) (e.facts, e.tuple), fun a b h => by
    have := (encPair (encList encAtom) (encList encNat)).injective h
    cases a; cases b; simp_all⟩

/-- Instances `(q, E⁺, E⁻)` encoded as the nested pair `(q, (E⁺, E⁻))`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun x => encPair encCQ (encPair (encList encExample) (encList encExample))
      (x.query, (x.pos, x.neg)), fun a b h => by
    have := (encPair encCQ (encPair (encList encExample) (encList encExample))).injective h
    cases a; cases b; simp_all⟩

/-! ### Length bounds -/

private lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

private lemma encList_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (c : ℕ) (l : List α)
    (h : ∀ x, (e x).length ≤ c * s x) (h1 : ∀ x, 1 ≤ s x) :
    (encList e l).length ≤ (2 * c + 1) * (l.map s).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a; have := h1 a
    nlinarith

private lemma le_encList {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (l : List α)
    (h : ∀ x, s x ≤ (e x).length + 1) :
    (l.map s).sum ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a
    omega

private lemma encNat_le (n : ℕ) : (encNat n).length ≤ 1 * bitLen n := by
  rw [encNat_apply, Nat.size_eq_bits_len, one_mul, Nat.size_le, bitLen]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

private lemma le_encNat (n : ℕ) : bitLen n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, bitLen]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have h2 : n < 2 ^ n.size := Nat.lt_size_self n
    have : Nat.log 2 n < n.size :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 h2)
    omega

private lemma length_encAtom (a : Atom) :
    (encAtom a).length = 2 * (encNat a.rel).length + 1 + (encList encNat a.args).length :=
  length_encPair (enc₁ := encNat) (enc₂ := encList encNat) (a.rel, a.args)

private lemma length_encCQ (q : CQ) :
    (encCQ q).length = 2 * (encList encNat q.head).length + 1 +
      (encList encAtom q.body).length :=
  length_encPair (enc₁ := encList encNat) (enc₂ := encList encAtom) (q.head, q.body)

private lemma length_encExample (e : DataExample) :
    (encExample e).length = 2 * (encList encAtom e.facts).length + 1 +
      (encList encNat e.tuple).length :=
  length_encPair (enc₁ := encList encAtom) (enc₂ := encList encNat) (e.facts, e.tuple)

private lemma one_le_bitLen (n : ℕ) : 1 ≤ bitLen n := by simp [bitLen]

private lemma encAtom_le (a : Atom) : (encAtom a).length ≤ 3 * a.size := by
  have h1 := encList_le encNat bitLen 1 a.args encNat_le one_le_bitLen
  have h2 := encNat_le a.rel
  rw [length_encAtom]; simp only [Atom.size] at *
  omega

private lemma le_encAtom (a : Atom) : a.size ≤ (encAtom a).length + 1 := by
  have h1 := le_encList encNat bitLen a.args le_encNat
  have h2 := le_encNat a.rel
  rw [length_encAtom]; simp only [Atom.size] at *
  omega

private lemma one_le_atomSize (a : Atom) : 1 ≤ a.size := by simp [Atom.size]; omega

private lemma encCQ_le (q : CQ) : (encCQ q).length ≤ 7 * q.size := by
  have h1 := encList_le encNat bitLen 1 q.head encNat_le one_le_bitLen
  have h2 := encList_le encAtom Atom.size 3 q.body encAtom_le one_le_atomSize
  rw [length_encCQ]; simp only [CQ.size] at *
  omega

private lemma le_encCQ (q : CQ) : q.size ≤ (encCQ q).length + 1 := by
  have h1 := le_encList encNat bitLen q.head le_encNat
  have h2 := le_encList encAtom Atom.size q.body le_encAtom
  rw [length_encCQ]; simp only [CQ.size] at *
  omega

private lemma encExample_le (e : DataExample) : (encExample e).length ≤ 15 * e.size := by
  have h1 := encList_le encNat bitLen 1 e.tuple encNat_le one_le_bitLen
  have h2 := encList_le encAtom Atom.size 3 e.facts encAtom_le one_le_atomSize
  rw [length_encExample]; simp only [DataExample.size] at *
  omega

private lemma le_encExample (e : DataExample) : e.size ≤ (encExample e).length + 1 := by
  have h1 := le_encList encNat bitLen e.tuple le_encNat
  have h2 := le_encList encAtom Atom.size e.facts le_encAtom
  rw [length_encExample]; simp only [DataExample.size] at *
  omega

private lemma one_le_exampleSize (e : DataExample) : 1 ≤ e.size := by
  simp [DataExample.size]; omega

private lemma length_enc (x : Problem.Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encList encExample x.pos).length + 1 + (encList encExample x.neg).length) := by
  show (encPair encCQ (encPair (encList encExample) (encList encExample))
    (x.query, (x.pos, x.neg))).length = _
  rw [length_encPair, length_encPair]

/-- The encoding is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨100, 1, fun x => ?_⟩
  have h0 := encCQ_le x.query
  have h1 := encList_le encExample DataExample.size 15 x.pos encExample_le one_le_exampleSize
  have h2 := encList_le encExample DataExample.size 15 x.neg encExample_le one_le_exampleSize
  rw [length_enc, Problem.size, pow_one]
  omega

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun x => ?_⟩
  have h0 := le_encCQ x.query
  have h1 := le_encList encExample DataExample.size x.pos le_encExample
  have h2 := le_encList encExample DataExample.size x.neg le_encExample
  rw [length_enc, Problem.size, pow_one]
  omega

end Spec

/-- Theorem 5.15 (item 2, with "repair" replaced by "generalization"): the problem
⪯^edit-dist-generalization-existence is coNExpTime-complete under polynomial-time many-one
reductions, for the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop := Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc}) Spec.enc {i | Problem.IsYes i}
