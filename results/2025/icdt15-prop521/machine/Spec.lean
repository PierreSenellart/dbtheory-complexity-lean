import Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Proposition 5.21 (ten Cate, Kolaitis, Lutz, "Query Repairs", ICDT 2025)

Testing `sdi-dist(q, q') ≤ 1/k`, on input CQs `q`, `q'` and a natural number `k` in unary,
is in `Π₂ᵖ` and is NP-hard.

The instances of `Problem` are encoded as bit strings by `Spec.enc`:

* a number occurring in a query (relation symbol or variable) in binary (`encNat`,
  little-endian `Nat.bits`);
* a list by the concatenation of its framed elements (`encList`);
* an atom as the framed pair of its relation symbol and its list of arguments;
* a CQ as the framed pair of its list of answer variables and its list of atoms;
* an instance as the framed triple of the two CQs and `k` in unary (`encUnary`).

Every encoding length is linear in `Problem.size`, and conversely
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Atoms, as the pair of their relation symbol (binary) and their arguments (a list of
binary numbers). -/
enc_structure encAtom : Problem.Atom where rel : encNat, args : (encList encNat)

/-- CQs, as the pair of their answer variables (a list of binary numbers) and their body
(a list of encoded atoms). -/
enc_structure encCQ : Problem.CQ where head : (encList encNat), body : (encList encAtom)

/-- Instances, as the triple of the two CQs and the number `k` in unary. -/
enc_structure encInstance : Problem.Instance where q : encCQ, q' : encCQ, k : encUnary

/-- The encoding of the instances of the problem as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.binLen n := by
  rw [length_encNat, Problem.binLen]; omega

theorem binLen_le (n : ℕ) : Problem.binLen n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.binLen]; omega

theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 2 * Problem.listSize l := by
  rw [length_encList, Problem.listSize]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := length_encNat_le a
    omega

theorem listSize_le (l : List ℕ) :
    Problem.listSize l ≤ 2 * (encList encNat l).length + 1 := by
  rw [length_encList, Problem.listSize]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := binLen_le a
    omega

theorem length_encAtom (α : Problem.Atom) :
    (encAtom α).length = 2 * (encNat α.rel).length + 1 + (encList encNat α.args).length := by
  rw [encAtom_apply]
  simp [encAtomFields]

theorem length_encAtom_le (α : Problem.Atom) : (encAtom α).length ≤ 2 * α.size := by
  rw [length_encAtom, Problem.Atom.size]
  have := length_encNat_le α.rel
  have := length_encList_encNat_le α.args
  omega

theorem atom_size_le (α : Problem.Atom) : α.size ≤ 2 * (encAtom α).length + 1 := by
  rw [length_encAtom, Problem.Atom.size]
  have := binLen_le α.rel
  have := listSize_le α.args
  omega

theorem length_encList_encAtom_le (l : List Problem.Atom) :
    (encList encAtom l).length ≤ 5 * (l.map Problem.Atom.size).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := length_encAtom_le a
    have : 1 ≤ a.size := by rw [Problem.Atom.size]; omega
    omega

theorem sum_atom_size_le (l : List Problem.Atom) :
    (l.map Problem.Atom.size).sum ≤ (encList encAtom l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := atom_size_le a
    omega

theorem length_encCQ (q : Problem.CQ) :
    (encCQ q).length =
      2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
  rw [encCQ_apply]
  simp [encCQFields]

theorem length_encCQ_le (q : Problem.CQ) : (encCQ q).length ≤ 5 * q.size := by
  rw [length_encCQ, Problem.CQ.size]
  have := length_encList_encNat_le q.head
  have := length_encList_encAtom_le q.body
  omega

theorem cq_size_le (q : Problem.CQ) : q.size ≤ 2 * (encCQ q).length + 2 := by
  rw [length_encCQ, Problem.CQ.size]
  have := listSize_le q.head
  have := sum_atom_size_le q.body
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encCQ i.q).length + 1 + (2 * (encCQ i.q').length + 1) + i.k := by
  change (encInstance i).length = _
  rw [encInstance_apply]
  simp [encInstanceFields]
  omega

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨10, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := length_encCQ_le i.q
  have := length_encCQ_le i.q'
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨5, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := cq_size_le i.q
  have := cq_size_le i.q'
  omega

end Spec

open Cslib.Complexity in
/-- Proposition 5.21: testing `sdi-dist(q, q') ≤ 1/k` (on input CQs `q`, `q'` and a natural
number `k` in unary) is in `Π₂ᵖ` and is NP-hard, with respect to the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ PiP 2 Spec.enc) ∧ NPHard Spec.enc {i | Problem.IsYes i}
