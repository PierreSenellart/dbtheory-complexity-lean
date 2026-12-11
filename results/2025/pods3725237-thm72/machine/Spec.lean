import Problem
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 7.2 (lower bounds) of *Minimizing Conjunctive Regular Path Queries*

`Spec.enc` encodes instances of the variable-minimization problems (`Problem.Instance`) as bit
strings, using the library's binary (`encNat`), unary (`encUnary`), pair (`encPair`) and list
(`encList`) encodings. `MainStatement` states that, for CRPQs and for UCRPQs, the problem is
`EXPSPACE`-hard under polynomial-time many-one reductions.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A transition `(p, a, q)`: the framed binary `p`, the framed binary `a`, then binary `q`. -/
def encTransition : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An NFA: its list of transitions, its list of initial states (binary) and its list of final
states (binary). -/
enc_structure encNFA : Problem.NFAData where
  transitions : (encList encTransition), initial : (encList encNat), final : (encList encNat)

/-- An atom: binary source variable, NFA, binary target variable. -/
enc_structure encAtom : Problem.Atom where src : encNat, lang : encNFA, tgt : encNat

/-- A CRPQ: list of output variables (binary) and list of atoms. -/
enc_structure encCRPQ : Problem.CRPQ where output : (encList encNat), atoms : (encList encAtom)

/-- A UCRPQ: binary arity and list of disjuncts. -/
enc_structure encUCRPQ : Problem.UCRPQ where arity : encNat, disjuncts : (encList encCRPQ)

/-- An instance: the alphabet size in unary, the query, and the bound `k` in binary. -/
enc_structure encInstance : Problem.Instance where
  alphabetSize : encUnary, query : encUCRPQ, bound : encNat

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length of the encoding against `Problem.size` -/

/-- Upper bound on an encoded list from per-element bounds. -/
theorem encList_length_add_one_le {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (A : ℕ)
    (l : List α) (h : ∀ x ∈ l, (e x).length + 1 ≤ A * f x) :
    (encList e l).length ≤ 2 * A * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_assoc] at ih ⊢; rw [Nat.mul_add]; omega

/-- Lower bound on an encoded list from per-element bounds. -/
theorem sum_le_encList_length {α : Type} (e : α ↪ List Bool) (f : α → ℕ)
    (l : List α) (h : ∀ x ∈ l, f x ≤ (e x).length + 1) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- A binary number is one bit shorter than `Problem.bitLen`. -/
theorem encNat_length (n : ℕ) : (encNat n).length + 1 = Problem.bitLen n := by
  simp [Problem.bitLen, Nat.size_eq_bits_len]

/-- The encoding of a transition against its size in `Problem.NFAData.size`. -/
theorem encTransition_length (t : ℕ × ℕ × ℕ) :
    (encTransition t).length + 1 ≤
        2 * (Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) ∧
      Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2 ≤
        (encTransition t).length + 1 := by
  have h1 := encNat_length t.1
  have h2 := encNat_length t.2.1
  have h3 := encNat_length t.2.2
  simp only [encTransition, encPair_apply, List.length_append, length_frame]
  constructor <;> omega

/-- The encoding of an NFA is linear in `Problem.NFAData.size`, and conversely. -/
theorem encNFA_length (M : Problem.NFAData) :
    (encNFA M).length + 1 ≤ 8 * M.size ∧ M.size ≤ (encNFA M).length + 1 := by
  have hT := encList_length_add_one_le encTransition
    (fun t => Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) 2 M.transitions
    (fun t _ => (encTransition_length t).1)
  have hI := encList_length_add_one_le encNat Problem.bitLen 1 M.initial
    (fun t _ => by have := encNat_length t; omega)
  have hF := encList_length_add_one_le encNat Problem.bitLen 1 M.final
    (fun t _ => by have := encNat_length t; omega)
  have hT' := sum_le_encList_length encTransition
    (fun t => Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) M.transitions
    (fun t _ => (encTransition_length t).2)
  have hI' := sum_le_encList_length encNat Problem.bitLen M.initial
    (fun t _ => by have := encNat_length t; omega)
  have hF' := sum_le_encList_length encNat Problem.bitLen M.final
    (fun t _ => by have := encNat_length t; omega)
  simp only [encNFA_apply, encNFAFields, encPair_apply, List.length_append, length_frame,
    Problem.NFAData.size]
  constructor <;> omega

/-- The encoding of an atom is linear in `Problem.Atom.size`, and conversely. -/
theorem encAtom_length (a : Problem.Atom) :
    (encAtom a).length + 1 ≤ 16 * a.size ∧ a.size ≤ (encAtom a).length + 1 := by
  have h1 := encNat_length a.src
  have h2 := encNat_length a.tgt
  have h3 := encNFA_length a.lang
  simp only [encAtom_apply, encAtomFields, encPair_apply, List.length_append, length_frame,
    Problem.Atom.size]
  constructor <;> omega

/-- The encoding of a CRPQ is linear in `Problem.CRPQ.size`, and conversely. -/
theorem encCRPQ_length (γ : Problem.CRPQ) :
    (encCRPQ γ).length + 1 ≤ 32 * γ.size ∧ γ.size ≤ (encCRPQ γ).length + 1 := by
  have hO := encList_length_add_one_le encNat Problem.bitLen 1 γ.output
    (fun t _ => by have := encNat_length t; omega)
  have hA := encList_length_add_one_le encAtom Problem.Atom.size 16 γ.atoms
    (fun t _ => (encAtom_length t).1)
  have hO' := sum_le_encList_length encNat Problem.bitLen γ.output
    (fun t _ => by have := encNat_length t; omega)
  have hA' := sum_le_encList_length encAtom Problem.Atom.size γ.atoms
    (fun t _ => (encAtom_length t).2)
  simp only [encCRPQ_apply, encCRPQFields, encPair_apply, List.length_append, length_frame,
    Problem.CRPQ.size]
  constructor <;> omega

/-- The encoding of a UCRPQ is linear in `Problem.UCRPQ.size`, and conversely. -/
theorem encUCRPQ_length (Γ : Problem.UCRPQ) :
    (encUCRPQ Γ).length + 1 ≤ 64 * Γ.size ∧ Γ.size ≤ (encUCRPQ Γ).length + 1 := by
  have h1 := encNat_length Γ.arity
  have hD := encList_length_add_one_le encCRPQ Problem.CRPQ.size 32 Γ.disjuncts
    (fun t _ => (encCRPQ_length t).1)
  have hD' := sum_le_encList_length encCRPQ Problem.CRPQ.size Γ.disjuncts
    (fun t _ => (encCRPQ_length t).2)
  simp only [encUCRPQ_apply, encUCRPQFields, encPair_apply, List.length_append, length_frame,
    Problem.UCRPQ.size]
  constructor <;> omega

/-- The encoding of an instance is linear in `Problem.size`, and conversely. -/
theorem enc_length (i : Problem.Instance) :
    (enc i).length ≤ 128 * Problem.size i ∧ Problem.size i ≤ (enc i).length + 1 := by
  have h1 := encNat_length i.bound
  have h2 := encUCRPQ_length i.query
  simp only [enc, encInstance_apply, encInstanceFields, encPair_apply, List.length_append,
    length_frame, encUnary_apply, List.length_replicate, Problem.size]
  constructor <;> omega

/-- The encoding is polynomially bounded in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨128, 1, fun i => by have := (enc_length i).1; rw [pow_one]; omega⟩

/-- `Problem.size` is polynomially bounded in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := (enc_length i).2; rw [pow_one]; omega⟩

end Spec

/-- Theorem 7.2 (lower bounds): for each class of queries (CRPQs and UCRPQs), the
variable-minimization problem is `EXPSPACE`-hard under polynomial-time many-one reductions,
with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
