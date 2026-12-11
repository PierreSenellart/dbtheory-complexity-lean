import Problem
import CslibFrontier.Computability.Complexity.Classes.DP
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Statement of Proposition 5.7 (first sentence) of ten Cate, Kolaitis, Lutz, *Query Repairs*

Testing whether `edit-dist(q₁, q₂) ≤ n` (on input `q₁, q₂, n`) is DP-hard and in `Σᵖ₂`.

Instances `Problem.Instance` are encoded as bit strings by `Spec.enc`:

* a natural number (relation symbol, variable, bound) is written in binary, least significant
  bit first (`encNat`);
* a fact `R(a₁,…,a_m)` is the pair of `R` and the list `[a₁,…,a_m]` (`encFact`);
* a CQ is the pair of its answer-variable list and its list of body atoms (`encCQ`);
* an instance is the triple `(q₁, q₂, n)` (`enc`).

Pairs are `encPair` (the framed first component followed by the second) and lists are `encList`
(the concatenation of the framed elements), where framing doubles each bit and adds an end marker.
-/

open Turing.MultiTapeTM

namespace Spec

/-- Encoding of a fact `R(a₁,…,a_m)`: the framed binary encoding of `R` followed by the list of
the binary encodings of the arguments. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encList encNat)

/-- Encoding of a CQ: the framed list of answer variables followed by the list of body atoms. -/
enc_structure encCQ : Problem.CQ where
  answerVars : (encList encNat), body : (encList encFact)

/-- Encoding of an instance `(q₁, q₂, n)`: the framed encodings of `q₁` and `q₂` followed by the
binary encoding of `n`. -/
enc_structure enc : Problem.Instance where
  q1 : encCQ, q2 : encCQ, bound : encNat

/-! ## Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem size_le_numSize (n : ℕ) : Nat.size n ≤ Problem.numSize n := by
  have := length_encNat_le_log2 (le_refl n)
  rw [length_encNat] at this
  exact this

theorem numSize_le_size (n : ℕ) : Problem.numSize n ≤ Nat.size n + 1 := by
  unfold Problem.numSize
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log2 n < Nat.size n :=
      (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hn)).mpr (Nat.lt_size_self n)
    omega

theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := by
  unfold Problem.numSize; omega

/-- Length of the encoding of a list of natural numbers. -/
theorem length_encList_encNat (l : List ℕ) :
    (encList encNat l).length = (l.map fun a => 2 * Nat.size a + 1).sum := by
  rw [length_encList]
  simp only [length_encNat]

theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * (l.map Problem.numSize).sum := by
  rw [length_encList_encNat]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := size_le_numSize a
    have := one_le_numSize a
    omega

theorem sum_numSize_le_length_encList (l : List ℕ) :
    (l.map Problem.numSize).sum ≤ (encList encNat l).length := by
  rw [length_encList_encNat]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := numSize_le_size a
    omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * Nat.size f.1 + 1 + (encList encNat f.2).length := by
  simp only [encFact, length_encPair, length_encNat]

theorem length_encFact_le (f : Problem.Fact) :
    (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  have := length_encList_encNat_le f.2
  have := size_le_numSize f.1
  unfold Problem.factSize
  omega

theorem factSize_le_length_encFact (f : Problem.Fact) :
    Problem.factSize f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  have := sum_numSize_le_length_encList f.2
  have := numSize_le_size f.1
  unfold Problem.factSize
  omega

theorem length_encList_encFact_le (l : List Problem.Fact) :
    (encList encFact l).length ≤ 7 * (l.map Problem.factSize).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := length_encFact_le a
    have : 1 ≤ Problem.factSize a := by unfold Problem.factSize; omega
    omega

theorem sum_factSize_le_length_encList (l : List Problem.Fact) :
    (l.map Problem.factSize).sum ≤ (encList encFact l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := factSize_le_length_encFact a
    omega

theorem length_encCQ (q : Problem.CQ) :
    (encCQ q).length =
      2 * (encList encNat q.answerVars).length + 1 + (encList encFact q.body).length := by
  simp [encCQ_apply, encCQFields]

theorem length_encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 7 * Problem.cqSize q := by
  rw [length_encCQ]
  have := length_encList_encNat_le q.answerVars
  have := length_encList_encFact_le q.body
  unfold Problem.cqSize
  omega

theorem cqSize_le_length_encCQ (q : Problem.CQ) : Problem.cqSize q ≤ (encCQ q).length + 1 := by
  rw [length_encCQ]
  have := sum_numSize_le_length_encList q.answerVars
  have := sum_factSize_le_length_encList q.body
  unfold Problem.cqSize
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encCQ i.q1).length + 1 + (2 * (encCQ i.q2).length + 1) +
      Nat.size i.bound := by
  simp only [enc_apply, encFields, encPair_apply, List.length_append, length_frame,
    ← length_encNat]
  omega

/-- The encoding is linear in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨15, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have := length_encCQ_le i.q1
  have := length_encCQ_le i.q2
  have := size_le_numSize i.bound
  unfold Problem.size
  omega

/-- The size of an instance is linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have := cqSize_le_length_encCQ i.q1
  have := cqSize_le_length_encCQ i.q2
  have := numSize_le_size i.bound
  unfold Problem.size
  omega

end Spec

open Cslib.Complexity in
/-- Proposition 5.7, first sentence: deciding `edit-dist(q₁, q₂) ≤ n` on input `(q₁, q₂, n)` is
in `Σᵖ₂` and DP-hard, under polynomial-time many-one reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ SigmaP 2 Spec.enc) ∧ DPHard Spec.enc {i | Problem.IsYes i}
