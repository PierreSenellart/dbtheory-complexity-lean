import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Proposition 5.7 (second claim) of *Query Repairs*

Encoding of the instances of `Problem` as bit strings, built from the library's standard
encodings: binary `encNat` for numbers, framed `encList` for lists and `encPair` (through
`enc_structure`) for records. The encoding is polynomially related to `Problem.size` in both
directions (in fact linearly).

`MainStatement` states the result for the promise problem: some set of instances agreeing with
the yes-instances on the inputs satisfying `Problem.Promise` is in `NP`, and every set agreeing
with them on those inputs is `NP`-hard.
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom `R(v₁, …, vₘ)`: the relation symbol in binary, followed by the framed list of its
arguments, each in binary. -/
enc_structure encAtom : Problem.Atom where rel : encNat, args : (encList encNat)

/-- A CQ: the framed list of answer variables (binary), followed by the list of body atoms,
each framed. -/
enc_structure encCQ : Problem.CQ where head : (encList encNat), body : (encList encAtom)

/-- An instance `(q₁, q₂, n)`: framed `q₁`, framed `q₂`, then `n` in binary. -/
enc_structure encInstance : Problem.Instance where q1 : encCQ, q2 : encCQ, n : encNat

/-- The encoding of instances used in `MainStatement`. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Size bounds -/

theorem length_encNat (m : ℕ) : (encNat m).length = Nat.size m := by
  simp [Nat.size_eq_bits_len]

theorem length_encNat_le_binLen (m : ℕ) : (encNat m).length ≤ Problem.binLen m := by
  rw [length_encNat]; exact le_max_right _ _

theorem binLen_le_length_encNat (m : ℕ) : Problem.binLen m ≤ (encNat m).length + 1 := by
  rw [length_encNat]; unfold Problem.binLen; omega

theorem one_le_binLen (m : ℕ) : 1 ≤ Problem.binLen m := le_max_left _ _

/-- Upper bound on an encoded list of numbers. -/
theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * (l.map Problem.binLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := length_encNat_le_binLen a
    have := one_le_binLen a
    omega

/-- Lower bound on an encoded list of numbers. -/
theorem sum_binLen_le_length_encList_encNat (l : List ℕ) :
    (l.map Problem.binLen).sum ≤ (encList encNat l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := binLen_le_length_encNat a
    omega

theorem length_encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 3 * a.size := by
  simp only [encAtom_apply, encAtomFields, length_encPair]
  have := length_encList_encNat_le a.args
  have := length_encNat_le_binLen a.rel
  unfold Problem.Atom.size
  omega

theorem size_le_length_encAtom (a : Problem.Atom) : a.size ≤ (encAtom a).length + 1 := by
  simp only [encAtom_apply, encAtomFields, length_encPair]
  have := sum_binLen_le_length_encList_encNat a.args
  have := binLen_le_length_encNat a.rel
  unfold Problem.Atom.size
  omega

theorem one_le_atom_size (a : Problem.Atom) : 1 ≤ a.size := by
  unfold Problem.Atom.size; omega

theorem length_encList_encAtom_le (l : List Problem.Atom) :
    (encList encAtom l).length ≤ 7 * (l.map Problem.Atom.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := length_encAtom_le a
    have := one_le_atom_size a
    omega

theorem sum_size_le_length_encList_encAtom (l : List Problem.Atom) :
    (l.map Problem.Atom.size).sum ≤ (encList encAtom l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := size_le_length_encAtom a
    omega

theorem length_encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 7 * q.size := by
  simp only [encCQ_apply, encCQFields, length_encPair]
  have := length_encList_encNat_le q.head
  have := length_encList_encAtom_le q.body
  unfold Problem.CQ.size
  omega

theorem size_le_length_encCQ (q : Problem.CQ) : q.size ≤ (encCQ q).length := by
  simp only [encCQ_apply, encCQFields, length_encPair]
  have := sum_binLen_le_length_encList_encNat q.head
  have := sum_size_le_length_encList_encAtom q.body
  unfold Problem.CQ.size
  omega

theorem one_le_cq_size (q : Problem.CQ) : 1 ≤ q.size := by
  unfold Problem.CQ.size; omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, pow_one]
  have := length_encCQ_le i.q1
  have := length_encCQ_le i.q2
  have := one_le_cq_size i.q1
  have := length_encNat_le_binLen i.n
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, pow_one]
  have := size_le_length_encCQ i.q1
  have := size_le_length_encCQ i.q2
  have := binLen_le_length_encNat i.n
  unfold Problem.size
  omega

end Spec

open Cslib.Complexity in
/-- Proposition 5.7, second claim, as a promise problem: under the promise that both input
queries are cores, testing `edit-dist(q₁, q₂) ≤ n` is in `NP` and `NP`-hard. -/
def MainStatement : Prop :=
  (∃ S : Set Problem.Instance, S ∈ NP Spec.enc ∧
      ∀ i, Problem.Promise i → (i ∈ S ↔ Problem.IsYes i)) ∧
  (∀ S : Set Problem.Instance, (∀ i, Problem.Promise i → (i ∈ S ↔ Problem.IsYes i)) →
      NPHard Spec.enc S)
