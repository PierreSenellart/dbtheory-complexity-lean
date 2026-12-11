import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 6.2, second sentence

There is a fixed alphabet such that deciding whether a Boolean CRPQ over it with four
variables is equivalent to a Boolean CRPQ with a single atom is `EXPSPACE`-hard under
polynomial-time many-one reductions (Figueira, Morvan, Romero, *Minimizing Conjunctive
Regular Path Queries*, Theorem 6.2).

Instances (`Problem.Instance`) are encoded as bit strings with the library's standard
combinators: every natural number (variable, state, letter) in binary (`encNat`), lists
by `encList`, triples and records by `encPair` (through `enc_structure`, which encodes a
structure as the right-nested tuple of its fields in declaration order).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A transition `(source state, letter, target state)`, as the tuple of three binary
numbers. -/
abbrev encTrans : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An NFA, as the tuple of its list of transitions, its list of initial states and its
list of final states. -/
enc_structure encNFA : Problem.NFAData where
  trans : (encList encTrans), init : (encList encNat), final : (encList encNat)

/-- An atom `x —L→ y`, as the tuple of its source variable (binary), its NFA and its target
variable (binary). -/
enc_structure encAtom : Problem.Atom where
  src : encNat, lang : encNFA, tgt : encNat

/-- A Boolean CRPQ, as the list of its atoms. -/
enc_structure encCRPQ : Problem.BoolCRPQ where
  atoms : (encList encAtom)

/-- The encoding of instances: Boolean CRPQs encoded by `encCRPQ`. -/
def enc : Problem.Instance ↪ List Bool := encCRPQ

/-! ### Length bounds -/

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

lemma length_encNat_le_bitLen (n : ℕ) : (encNat n).length ≤ Problem.bitLen n := by
  rw [length_encNat]; exact le_max_right _ _

lemma bitLen_le_length_encNat (n : ℕ) : Problem.bitLen n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.bitLen]; omega

lemma length_encList_le {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (C : ℕ) (l : List α)
    (h : ∀ x ∈ l, 2 * (e x).length + 1 ≤ C * f x) :
    (encList e l).length ≤ C * (l.map f).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

lemma sum_le_length_encList {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (C : ℕ) (l : List α)
    (h : ∀ x ∈ l, f x ≤ C * (2 * (e x).length + 1)) :
    (l.map f).sum ≤ C * (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add C (2 * (e a).length + 1)]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

lemma length_encNFA (M : Problem.NFAData) :
    (encNFA M).length = 2 * (encList encTrans M.trans).length + 1
      + (2 * (encList encNat M.init).length + 1) + (encList encNat M.final).length := by
  simp only [encNFA_apply, encNFAFields, length_encPair]
  omega

lemma length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * (encNat a.src).length + 1
      + (2 * (encNFA a.lang).length + 1) + (encNat a.tgt).length := by
  simp only [encAtom_apply, encAtomFields, length_encPair]
  omega

lemma length_enc (q : Problem.Instance) :
    (enc q).length = (encList encAtom q.atoms).length := by
  simp [enc, encCRPQ_apply, encCRPQFields]

lemma length_encNFA_le (M : Problem.NFAData) : (encNFA M).length ≤ 10 * M.size := by
  have ht := length_encList_le encTrans
    (fun t => 1 + Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) 5 M.trans
    (fun t _ => by
      have := length_encNat_le_bitLen t.1
      have := length_encNat_le_bitLen t.2.1
      have := length_encNat_le_bitLen t.2.2
      simp only [encTrans, length_encPair]
      omega)
  have hi := length_encList_le encNat (fun s => 1 + Problem.bitLen s) 2 M.init
    (fun s _ => by have := length_encNat_le_bitLen s; omega)
  have hf := length_encList_le encNat (fun s => 1 + Problem.bitLen s) 2 M.final
    (fun s _ => by have := length_encNat_le_bitLen s; omega)
  rw [length_encNFA]
  unfold Problem.NFAData.size
  omega

lemma size_le_length_encNFA (M : Problem.NFAData) : M.size ≤ 2 * (encNFA M).length := by
  have ht := sum_le_length_encList encTrans
    (fun t => 1 + Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) 1 M.trans
    (fun t _ => by
      have := bitLen_le_length_encNat t.1
      have := bitLen_le_length_encNat t.2.1
      have := bitLen_le_length_encNat t.2.2
      simp only [encTrans, length_encPair]
      omega)
  have hi := sum_le_length_encList encNat (fun s => 1 + Problem.bitLen s) 2 M.init
    (fun s _ => by have := bitLen_le_length_encNat s; omega)
  have hf := sum_le_length_encList encNat (fun s => 1 + Problem.bitLen s) 2 M.final
    (fun s _ => by have := bitLen_le_length_encNat s; omega)
  rw [length_encNFA]
  unfold Problem.NFAData.size
  omega

lemma length_encAtom_le (a : Problem.Atom) : 2 * (encAtom a).length + 1 ≤ 41 * a.size := by
  have := length_encNFA_le a.lang
  have := length_encNat_le_bitLen a.src
  have := length_encNat_le_bitLen a.tgt
  rw [length_encAtom]
  unfold Problem.Atom.size
  omega

lemma size_le_length_encAtom (a : Problem.Atom) : a.size ≤ 3 * (2 * (encAtom a).length + 1) := by
  have := size_le_length_encNFA a.lang
  have := bitLen_le_length_encNat a.src
  have := bitLen_le_length_encNat a.tgt
  rw [length_encAtom]
  unfold Problem.Atom.size
  omega

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨41, 1, fun i => ?_⟩
  have := length_encList_le encAtom Problem.Atom.size 41 i.atoms
    (fun a _ => length_encAtom_le a)
  rw [length_enc, pow_one]
  unfold Problem.size
  nlinarith

/-- The size of the instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun i => ?_⟩
  have := sum_le_length_encList encAtom Problem.Atom.size 3 i.atoms
    (fun a _ => size_le_length_encAtom a)
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

end Spec

/-- **Theorem 6.2, second sentence** (Figueira, Morvan, Romero): for some fixed alphabet
`Fin q`, the problem of deciding whether a Boolean CRPQ over `Fin q` with at most four
variables is equivalent to a Boolean CRPQ with at most one atom is `EXPSPACE`-hard under
polynomial-time many-one reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
