import Problem
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Statement of Theorem 30 (Oriol, ICDT 2026)

An encoding `Spec.enc` of the instances of `Problem` (boolean queries with negation) as bit
strings, built from the library's encodings, with proofs that its length and `Problem.size` are
polynomially related, and the statement `MainStatement` of Theorem 30: for every bound `k`, the
problem is in `NP`, and for some bound `k` it is `NP`-hard.

## The encoding

* A natural number (a variable, constant or predicate name) is encoded by `encNat`, its binary
  digits, least significant first.
* A term is encoded by `encSum encNat encNat`: a tag bit (`false` for a variable, `true` for a
  constant) followed by the binary digits of its name.
* An atom is encoded by `encPair encNat (encList encTerm)`: the framed predicate name followed by
  the concatenation of its framed terms, in argument order.
* A finite set of atoms is encoded by `encList encBits` applied to the list of the codewords of
  its atoms, sorted in increasing lexicographic order (`false < true`, a proper prefix first).
* A query is encoded by `encPair encAtoms encAtoms`: the framed encoding of its set of positive
  atoms followed by the encoding of its set of negated atoms.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Terms as a sum: a variable `v` is `inl v`, a constant `c` is `inr c`. -/
def termToSum : Problem.Term → ℕ ⊕ ℕ
  | .var v => .inl v
  | .const c => .inr c

theorem termToSum_injective : Function.Injective termToSum := by
  rintro (a | a) (b | b) h <;> simp_all [termToSum]

/-- Encoding of a term: a tag bit (`false` for a variable, `true` for a constant) followed by the
binary digits of its name. -/
def encTerm : Problem.Term ↪ List Bool :=
  ⟨fun t => encSum encNat encNat (termToSum t),
    fun _ _ h => termToSum_injective ((encSum encNat encNat).injective h)⟩

/-- Encoding of an atom: the framed binary predicate name followed by its framed terms. -/
def encAtom : Problem.Atom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encTerm) (a.pred, a.args), by
    rintro ⟨p, l⟩ ⟨p', l'⟩ h
    have := (encPair encNat (encList encTerm)).injective h
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]⟩

/-- The codewords of the atoms of a finite set, in increasing lexicographic order. -/
def atomWords (s : Finset Problem.Atom) : List (List Bool) :=
  (s.map encAtom).sort (· ≤ ·)

theorem atomWords_injective : Function.Injective atomWords := by
  intro s t h
  have h' : (s.map encAtom) = (t.map encAtom) := by
    rw [← Finset.sort_toFinset (s.map encAtom) (· ≤ ·),
      ← Finset.sort_toFinset (t.map encAtom) (· ≤ ·)]
    exact congrArg List.toFinset h
  exact (Finset.map_inj).1 h'

/-- Encoding of a finite set of atoms: the concatenation of the framed codewords of its atoms,
in increasing lexicographic order. -/
def encAtoms : Finset Problem.Atom ↪ List Bool :=
  ⟨fun s => encList encBits (atomWords s),
    fun _ _ h => atomWords_injective ((encList encBits).injective h)⟩

/-- Encoding of a query: the framed encoding of its positive atoms followed by the encoding of
its negated atoms. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun q => encPair encAtoms encAtoms (q.pos, q.neg), by
    rintro ⟨p, n⟩ ⟨p', n'⟩ h
    have := (encPair encAtoms encAtoms).injective h
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]⟩

/-! ### Lengths -/

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, length_frame, ih]

theorem length_encTerm (t : Problem.Term) :
    (encTerm t).length = 1 + (match t with | .var v => v.size | .const c => c.size) := by
  cases t <;> simp [encTerm, termToSum, Nat.size_eq_bits_len] <;> omega

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * a.pred.size + 1 +
      (a.args.map fun t => 2 * (encTerm t).length + 1).sum := by
  simp [encAtom, encPair, length_frame, Nat.size_eq_bits_len, length_encList]

theorem length_encAtoms (s : Finset Problem.Atom) :
    (encAtoms s).length = s.sum fun a => 2 * (encAtom a).length + 1 := by
  simp only [encAtoms, Function.Embedding.coeFn_mk, length_encList, atomWords, encBits_apply]
  rw [(List.Perm.map _ (Finset.sort_perm_toList _ _)).sum_eq, Finset.sum_map_toList,
    Finset.sum_map]

theorem length_enc (q : Problem.Instance) :
    (enc q).length = 2 * (encAtoms q.pos).length + 1 + (encAtoms q.neg).length := by
  show (frame (encAtoms q.pos) ++ encAtoms q.neg).length = _
  simp [length_frame]

/-! ### Polynomial relation with `Problem.size` -/

theorem encTerm_le (t : Problem.Term) : (encTerm t).length ≤ t.size := by
  cases t <;> simp [length_encTerm, Problem.Term.size, Problem.numSize]

theorem term_size_le (t : Problem.Term) : t.size ≤ 2 * (encTerm t).length := by
  cases t <;> simp [length_encTerm, Problem.Term.size, Problem.numSize] <;> omega

theorem encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 3 * a.size := by
  rw [length_encAtom, Problem.Atom.size]
  have h1 : (a.args.map fun t => 2 * (encTerm t).length + 1).sum ≤
      3 * (a.args.map Problem.Term.size).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro t _
    have := encTerm_le t
    have : 1 ≤ t.size := by cases t <;> simp [Problem.Term.size]
    omega
  have h2 : a.pred.size ≤ Problem.numSize a.pred := le_max_right _ _
  omega

theorem atom_size_le (a : Problem.Atom) : a.size ≤ 2 * (encAtom a).length := by
  rw [length_encAtom, Problem.Atom.size]
  have h1 : (a.args.map Problem.Term.size).sum ≤
      (a.args.map fun t => 2 * (encTerm t).length + 1).sum := by
    apply List.sum_le_sum
    intro t _
    have := term_size_le t
    omega
  have h2 : Problem.numSize a.pred ≤ a.pred.size + 1 := by
    simp only [Problem.numSize]; omega
  omega

theorem encAtoms_le (s : Finset Problem.Atom) :
    (encAtoms s).length ≤ 7 * s.sum Problem.Atom.size := by
  rw [length_encAtoms, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have := encAtom_le a
  have : 1 ≤ a.size := by simp only [Problem.Atom.size]; omega
  omega

theorem atoms_size_le (s : Finset Problem.Atom) :
    s.sum Problem.Atom.size ≤ (encAtoms s).length := by
  rw [length_encAtoms]
  apply Finset.sum_le_sum
  intro a _
  have := atom_size_le a
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun q => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have := encAtoms_le q.pos
  have := encAtoms_le q.neg
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun q => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have := atoms_size_le q.pos
  have := atoms_size_le q.neg
  omega

end Spec

/- Theorem 30: for every bound `k`, deciding membership in `CQ¹¬_HT` of queries of `CQ¹¬` with at
most `k` positive atoms unifiable with the negated atoms is in `NP`, and for some bound `k` it is
`NP`-hard, with instances encoded by `Spec.enc`. -/
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∃ q, NPHard Spec.enc {i | Problem.IsYes q i})
