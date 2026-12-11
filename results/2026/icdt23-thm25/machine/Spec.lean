import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Theorem 25 of Oriol (ICDT 2026), as a statement

Deciding whether a full-ded `t` is uniformly one-bounded is EXPTIME-hard: every problem in
`EXP`, under any encoding of its instances, reduces in polynomial time to the yes-instances
`Problem.IsYes`, encoded by `Spec.enc`.

## The encoding

* A term (`Spec.encTerm`) is one tag bit (`false` for a variable, `true` for a constant)
  followed by the binary digits of its index, least significant first (`encNat`).
* An atom (`Spec.encAtom`) is the framed binary digits of its predicate name followed by the
  list of its arguments, each argument framed (`encList encTerm`).
* An instance (`Spec.enc`) is the framed list of its left-hand-side atoms followed by the list
  of its right-hand-side atoms, each atom framed.

A frame doubles every bit (prefixing it with `true`) and ends with `false`.
-/

open Turing.MultiTapeTM

namespace Spec

/-- Terms: a tag bit (`false` for `var`, `true` for `const`), then the index in binary. -/
enc_inductive encTerm : Problem.Term where
  | var : encNat
  | const : encNat

/-- Atoms: the framed predicate name in binary, then the list of framed argument terms. -/
enc_structure encAtom : Problem.Atom where pred : encNat, args : (encList encTerm)

/-- Instances: the framed list of left-hand-side atoms, then the list of right-hand-side atoms
(each atom framed in both lists). -/
enc_structure encInstance : Problem.Instance where
  lhs : (encList encAtom), rhs : (encList encAtom)

/-- The encoding of the instances of the problem as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

theorem length_encTerm (t : Problem.Term) : (encTerm t).length = t.size := by
  cases t <;> simp [encTerm_apply, encTerm_toSum, Problem.Term.size, Nat.size_eq_bits_len] <;>
    omega

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * Nat.size a.pred + 1 +
      (a.args.map fun t => 2 * t.size + 1).sum := by
  simp only [encAtom_apply, length_encList, encAtomFields, length_encPair, encNat_apply,
    Nat.size_eq_bits_len, length_encTerm]

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (i.lhs.map fun a => 2 * (encAtom a).length + 1).sum + 1 +
      (i.rhs.map fun a => 2 * (encAtom a).length + 1).sum := by
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, length_encList]

theorem one_le_term_size (t : Problem.Term) : 1 ≤ t.size := by
  cases t <;> simp [Problem.Term.size]

theorem length_encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 3 * a.size := by
  rw [length_encAtom, Problem.Atom.size]
  have : (a.args.map fun t => 2 * t.size + 1).sum ≤ 3 * (a.args.map Problem.Term.size).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro t _
    have := one_le_term_size t
    omega
  omega

theorem size_le_length_encAtom (a : Problem.Atom) : a.size ≤ (encAtom a).length := by
  rw [length_encAtom, Problem.Atom.size]
  have : (a.args.map Problem.Term.size).sum ≤ (a.args.map fun t => 2 * t.size + 1).sum := by
    apply List.sum_le_sum
    intro t _
    omega
  omega

theorem sum_le_seven (l : List Problem.Atom) :
    (l.map fun a => 2 * (encAtom a).length + 1).sum ≤ 7 * (l.map Problem.Atom.size).sum := by
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a _
  have h1 := length_encAtom_le a
  have h2 : 1 ≤ a.size := by simp [Problem.Atom.size]; omega
  omega

theorem sum_size_le (l : List Problem.Atom) :
    (l.map Problem.Atom.size).sum ≤ (l.map fun a => 2 * (encAtom a).length + 1).sum := by
  apply List.sum_le_sum
  intro a _
  have := size_le_length_encAtom a
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := sum_le_seven i.lhs
  have := sum_le_seven i.rhs
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, Problem.size, pow_one]
  have := sum_size_le i.lhs
  have := sum_size_le i.rhs
  omega

end Spec

/-- Theorem 25: deciding whether a full-ded is uniformly one-bounded is EXPTIME-hard, under
polynomial-time many-one reductions. -/
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
