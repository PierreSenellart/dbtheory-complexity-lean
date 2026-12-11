import Problem
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Theorem 5.15(3) of ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025)

`⪯^edit-dist`-Repair-Verification is `Π^p_2`-hard and in `Σ^p_3`.

Instances (`Problem.Instance`) are encoded as bit strings by `Spec.enc`, built from the
library's encodings: natural numbers in little-endian binary (`encNat`), lists as the
concatenation of their framed elements (`encList`), and pairs as the framed first component
followed by the second (`encPair`). See `Spec.NOTES.md`.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ### The encoding -/

/-- An atom `R(t₁, …, tₙ)` as the pair `(R, [t₁, …, tₙ])`. -/
def atomToPair : Problem.Atom ↪ ℕ × List ℕ :=
  ⟨fun a => (a.rel, a.args), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩

/-- A CQ as the pair (answer variables, body atoms). -/
def cqToPair : Problem.CQ ↪ List ℕ × List Problem.Atom :=
  ⟨fun q => (q.head, q.body), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩

/-- A data example as the pair (facts, tuple). -/
def exToPair : Problem.DataExample ↪ List Problem.Atom × List ℕ :=
  ⟨fun e => (e.facts, e.tuple), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩

/-- An instance as the tuple `(q, (E⁺, (E⁻, q')))`. -/
def instToTuple : Problem.Instance ↪
    Problem.CQ × List Problem.DataExample × List Problem.DataExample × Problem.CQ :=
  ⟨fun x => (x.query, x.pos, x.neg, x.candidate), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl⟩

/-- Encoding of atoms: the relation name in binary, framed, followed by the list of the
arguments, each in binary and framed. -/
def encAtom : Problem.Atom ↪ List Bool :=
  atomToPair.trans (encPair encNat (encList encNat))

/-- Encoding of CQs: the framed encoding of the list of answer variables, followed by the
list of framed atom encodings of the body. -/
def encCQ : Problem.CQ ↪ List Bool :=
  cqToPair.trans (encPair (encList encNat) (encList encAtom))

/-- Encoding of data examples: the framed encoding of the list of facts, followed by the
list of the tuple's values, each in binary and framed. -/
def encEx : Problem.DataExample ↪ List Bool :=
  exToPair.trans (encPair (encList encAtom) (encList encNat))

/-- Encoding of instances `(q, E⁺, E⁻, q')`: framed `q`, framed list of positive examples,
framed list of negative examples, then `q'`. -/
def enc : Problem.Instance ↪ List Bool :=
  instToTuple.trans
    (encPair encCQ (encPair (encList encEx) (encPair (encList encEx) encCQ)))

/-! ### Length computations -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma encList_length_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (K : ℕ)
    (h : ∀ a, (e a).length + 1 ≤ K * s a) (l : List α) :
    (encList e l).length ≤ 2 * K * (l.map s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    nlinarith

lemma sum_le_encList_length {α : Type} (e : α ↪ List Bool) (s : α → ℕ)
    (h : ∀ a, s a ≤ (e a).length + 1) (l : List α) :
    (l.map s).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    omega

lemma encNat_length (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

lemma size_le_bitLen (n : ℕ) : n.size ≤ Problem.bitLen n :=
  Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n)

lemma bitLen_le_size (n : ℕ) : Problem.bitLen n ≤ n.size + 1 := by
  unfold Problem.bitLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log 2 n < n.size := Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self n)
    omega

lemma encNat_upper (n : ℕ) : (encNat n).length + 1 ≤ 2 * Problem.bitLen n := by
  rw [encNat_length]; have := size_le_bitLen n; unfold Problem.bitLen at *; omega

lemma encNat_lower (n : ℕ) : Problem.bitLen n ≤ (encNat n).length + 1 := by
  rw [encNat_length]; exact bitLen_le_size n

lemma encAtom_length (a : Problem.Atom) :
    (encAtom a).length = 2 * (encNat a.rel).length + 1 + (encList encNat a.args).length := by
  simp [encAtom]
  rfl

lemma encCQ_length (q : Problem.CQ) :
    (encCQ q).length =
      2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
  simp [encCQ]
  rfl

lemma encEx_length (e : Problem.DataExample) :
    (encEx e).length =
      2 * (encList encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp [encEx]
  rfl

lemma enc_length (x : Problem.Instance) :
    (enc x).length =
      2 * (encCQ x.query).length + 1 +
        (2 * (encList encEx x.pos).length + 1 +
          (2 * (encList encEx x.neg).length + 1 + (encCQ x.candidate).length)) := by
  simp [enc]
  rfl

lemma encAtom_upper (a : Problem.Atom) : (encAtom a).length + 1 ≤ 4 * Problem.atomSize a := by
  rw [encAtom_length]
  have h1 := encNat_upper a.rel
  have h2 := encList_length_le encNat Problem.bitLen 2 encNat_upper a.args
  unfold Problem.atomSize
  omega

lemma encAtom_lower (a : Problem.Atom) : Problem.atomSize a ≤ (encAtom a).length + 1 := by
  rw [encAtom_length]
  have h1 := encNat_lower a.rel
  have h2 := sum_le_encList_length encNat Problem.bitLen encNat_lower a.args
  unfold Problem.atomSize
  omega

lemma encCQ_upper (q : Problem.CQ) : (encCQ q).length + 1 ≤ 16 * Problem.cqSize q := by
  rw [encCQ_length]
  have h1 := encList_length_le encNat Problem.bitLen 2 encNat_upper q.head
  have h2 := encList_length_le encAtom Problem.atomSize 4 encAtom_upper q.body
  unfold Problem.cqSize
  omega

lemma encCQ_lower (q : Problem.CQ) : Problem.cqSize q ≤ (encCQ q).length + 1 := by
  rw [encCQ_length]
  have h1 := sum_le_encList_length encNat Problem.bitLen encNat_lower q.head
  have h2 := sum_le_encList_length encAtom Problem.atomSize encAtom_lower q.body
  unfold Problem.cqSize
  omega

lemma encEx_upper (e : Problem.DataExample) :
    (encEx e).length + 1 ≤ 16 * Problem.exampleSize e := by
  rw [encEx_length]
  have h1 := encList_length_le encAtom Problem.atomSize 4 encAtom_upper e.facts
  have h2 := encList_length_le encNat Problem.bitLen 2 encNat_upper e.tuple
  unfold Problem.exampleSize
  omega

lemma encEx_lower (e : Problem.DataExample) :
    Problem.exampleSize e ≤ (encEx e).length + 1 := by
  rw [encEx_length]
  have h1 := sum_le_encList_length encAtom Problem.atomSize encAtom_lower e.facts
  have h2 := sum_le_encList_length encNat Problem.bitLen encNat_lower e.tuple
  unfold Problem.exampleSize
  omega

/-! ### Polynomial bounds between the encoding length and `Problem.size` -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨64, 1, fun x => ?_⟩
  rw [enc_length, pow_one]
  have h1 := encCQ_upper x.query
  have h2 := encList_length_le encEx Problem.exampleSize 16 encEx_upper x.pos
  have h3 := encList_length_le encEx Problem.exampleSize 16 encEx_upper x.neg
  have h4 := encCQ_upper x.candidate
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun x => ?_⟩
  rw [enc_length, pow_one]
  have h1 := encCQ_lower x.query
  have h2 := sum_le_encList_length encEx Problem.exampleSize encEx_lower x.pos
  have h3 := sum_le_encList_length encEx Problem.exampleSize encEx_lower x.neg
  have h4 := encCQ_lower x.candidate
  unfold Problem.size
  omega

end Spec

-- Theorem 5.15(3): `⪯^edit-dist`-Repair-Verification is in `Σ^p_3` and is `Π^p_2`-hard,
-- with instances encoded by `Spec.enc`.
open Cslib.Complexity in
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ SigmaP 3 Spec.enc) ∧ PiPHard 2 Spec.enc {i | Problem.IsYes i}
