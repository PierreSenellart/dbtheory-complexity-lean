import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 1 of Francis, *View-Based Query Determinacy for Walk-Based Semantics*

An encoding `Spec.enc` of the instances of `Problem` as bit strings, polynomially related to
`Problem.size` in both directions, and the statement `MainStatement`: for each of the three
walk-based semantics, query determinacy for regular path queries and views given by
deterministic automata is `PSPACE`-hard under polynomial-time reductions.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## Encoding -/

/-- A finite set, encoded as the list of the encodings of its elements, sorted in the
lexicographic order of bit strings, each element framed (`encList encBits`). -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h' := (encList encBits).injective h
    have : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), ← Finset.sort_toFinset (t.map e) (· ≤ ·)]
      exact congrArg List.toFinset h'
    exact Finset.map_injective e this⟩

/-- A transition `(q, a, p)`, encoded as the triple of the binary encodings of `q`, `a`, `p`. -/
def encTriple : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An automaton, as the tuple of its fields. -/
def autToTuple : Problem.Automaton ↪ ℕ × Finset (ℕ × ℕ × ℕ) × Finset ℕ × Finset ℕ :=
  ⟨fun A => (A.numStates, A.trans, A.initial, A.final), by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl⟩

/-- An automaton: its number of states in unary, then its transitions, initial states and
final states, as finite sets of binary-encoded entries. -/
def encAut : Problem.Automaton ↪ List Bool :=
  autToTuple.trans
    (encPair encUnary (encPair (encFinset encTriple) (encPair (encFinset encNat)
      (encFinset encNat))))

/-- An instance, as the tuple of its fields. -/
def instToTuple : Problem.Instance ↪ ℕ × List Problem.Automaton × Problem.Automaton :=
  ⟨fun I => (I.numSymbols, I.view, I.query), by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩

/-- An instance: the size of its alphabet in unary, the list of its view automata, and its
query automaton. -/
def enc : Problem.Instance ↪ List Bool :=
  instToTuple.trans (encPair encUnary (encPair (encList encAut) encAut))

/-! ## Size bounds -/

lemma length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList, ((Finset.sort_perm_toList (s.map e) (· ≤ ·)).map _).sum_eq,
    Finset.sum_map_toList (s := s.map e) (f := fun a => 2 * (encBits a).length + 1),
    Finset.sum_map]
  rfl

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

lemma length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.bits n := by
  rw [length_encNat]; exact le_max_right _ _

lemma bits_le_length_encNat (n : ℕ) : Problem.bits n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.bits]; omega

lemma one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

lemma length_encTriple (t : ℕ × ℕ × ℕ) :
    (encTriple t).length =
      2 * (encNat t.1).length + 1 + (2 * (encNat t.2.1).length + 1) + (encNat t.2.2).length := by
  simp only [encTriple, length_encPair]
  omega

lemma length_encAut (A : Problem.Automaton) :
    (encAut A).length =
      2 * A.numStates + 1 + (2 * (encFinset encTriple A.trans).length + 1) +
        (2 * (encFinset encNat A.initial).length + 1) + (encFinset encNat A.final).length := by
  change (encPair encUnary (encPair (encFinset encTriple) (encPair (encFinset encNat)
      (encFinset encNat))) (A.numStates, A.trans, A.initial, A.final)).length = _
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

lemma length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * I.numSymbols + 1 + (2 * (encList encAut I.view).length + 1) + (encAut I.query).length := by
  change (encPair encUnary (encPair (encList encAut) encAut)
      (I.numSymbols, I.view, I.query)).length = _
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

lemma encFinsetNat_le (s : Finset ℕ) :
    (encFinset encNat s).length ≤ 3 * s.sum Problem.bits := by
  rw [length_encFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := length_encNat_le n
  have := one_le_bits n
  omega

lemma sum_bits_le_encFinsetNat (s : Finset ℕ) :
    s.sum Problem.bits ≤ (encFinset encNat s).length := by
  rw [length_encFinset]
  refine Finset.sum_le_sum fun n _ => ?_
  have := bits_le_length_encNat n
  omega

lemma encFinsetTriple_le (s : Finset (ℕ × ℕ × ℕ)) :
    (encFinset encTriple s).length ≤
      9 * s.sum (fun t => Problem.bits t.1 + Problem.bits t.2.1 + Problem.bits t.2.2) := by
  rw [length_encFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [length_encTriple]
  have := length_encNat_le t.1
  have := length_encNat_le t.2.1
  have := length_encNat_le t.2.2
  have := one_le_bits t.1
  omega

lemma sum_triple_le_encFinsetTriple (s : Finset (ℕ × ℕ × ℕ)) :
    s.sum (fun t => Problem.bits t.1 + Problem.bits t.2.1 + Problem.bits t.2.2) ≤
      (encFinset encTriple s).length := by
  rw [length_encFinset]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [length_encTriple]
  have := bits_le_length_encNat t.1
  have := bits_le_length_encNat t.2.1
  have := bits_le_length_encNat t.2.2
  omega

lemma encAut_le (A : Problem.Automaton) : (encAut A).length ≤ 20 * A.size := by
  rw [length_encAut, Problem.Automaton.size]
  have := encFinsetTriple_le A.trans
  have := encFinsetNat_le A.initial
  have := encFinsetNat_le A.final
  omega

lemma size_le_encAut (A : Problem.Automaton) : A.size ≤ (encAut A).length := by
  rw [length_encAut, Problem.Automaton.size]
  have := sum_triple_le_encFinsetTriple A.trans
  have := sum_bits_le_encFinsetNat A.initial
  have := sum_bits_le_encFinsetNat A.final
  omega

lemma length_encList_aut (l : List Problem.Automaton) :
    (encList encAut l).length = (l.map fun A => 2 * (encAut A).length + 1).sum :=
  length_encList encAut l

lemma encListAut_le (l : List Problem.Automaton) :
    (encList encAut l).length ≤ 41 * (l.map Problem.Automaton.size).sum := by
  rw [length_encList_aut]
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := encAut_le A
    have : 1 ≤ A.size := by unfold Problem.Automaton.size; omega
    omega

lemma sizeList_le_encListAut (l : List Problem.Automaton) :
    (l.map Problem.Automaton.size).sum ≤ (encList encAut l).length := by
  rw [length_encList_aut]
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := size_le_encAut A
    omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨100, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have := encListAut_le I.view
  have := encAut_le I.query
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have := sizeList_le_encListAut I.view
  have := size_le_encAut I.query
  omega

end Spec

/-- **Theorem 1.** For each of the all-walks, trail and shortest walk semantics, query
determinacy for regular path queries and views, with all automata deterministic, is
`PSPACE`-hard under polynomial-time reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes q i}
