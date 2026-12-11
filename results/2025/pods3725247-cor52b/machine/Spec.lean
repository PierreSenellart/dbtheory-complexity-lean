import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Corollary 5.2 (second item) as an NP-hardness statement

An N-database (`Problem.Instance`) is encoded as the framed list of its annotated facts
`(R, t, n)`, each fact being the framed binary encoding of the relation symbol `R`, followed by
the framed list of the binary encodings of the entries of `t`, followed by the binary encoding
of the annotation `n` (`Turing.MultiTapeTM.encNat`, little-endian `Nat.bits`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- An annotated fact `(R, t, n)`: the binary relation symbol `R` (framed), the list of the
binary entries of the tuple `t` (framed), and the binary annotation `n`. -/
abbrev encFact : ℕ × List ℕ × ℕ ↪ List Bool :=
  encPair encNat (encPair (encList encNat) encNat)

/-- An N-database, as the list of its annotated facts, in the order in which they are given. -/
enc_structure enc : Problem.Instance where facts : (encList encFact)

/-- The length of the binary encoding of `n` is `Nat.size n`. -/
theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

/-- The length of the encoding of an instance, fact by fact. -/
theorem length_enc (D : Problem.Instance) :
    (enc D).length = (D.facts.map fun f =>
      2 * (2 * Nat.size f.1 + 1 + (2 * (f.2.1.map fun v => 2 * Nat.size v + 1).sum + 1
        + Nat.size f.2.2)) + 1).sum := by
  rw [enc_apply]
  show (encList encFact D.facts).length = _
  rw [length_encList]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  simp only [encFact, length_encPair, length_encList, length_encNat]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨12, 1, fun D => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  suffices h : ∀ l : List (ℕ × List ℕ × ℕ),
      (l.map fun f => 2 * (2 * Nat.size f.1 + 1 + (2 * (f.2.1.map fun v => 2 * Nat.size v + 1).sum
        + 1 + Nat.size f.2.2)) + 1).sum ≤
      12 * (l.map fun f => 1 + Problem.numLen f.1 + (f.2.1.map Problem.numLen).sum
        + Problem.numLen f.2.2).sum by
    have := h D.facts; omega
  intro l
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ht : ∀ t : List ℕ, (t.map fun v => 2 * Nat.size v + 1).sum ≤
        3 * (t.map Problem.numLen).sum := by
      intro t
      induction t with
      | nil => simp
      | cons v t iht =>
        simp only [List.map_cons, List.sum_cons]
        have : Nat.size v ≤ Problem.numLen v := le_max_right _ _
        have : 1 ≤ Problem.numLen v := le_max_left _ _
        omega
    have h1 := ht f.2.1
    have : Nat.size f.1 ≤ Problem.numLen f.1 := le_max_right _ _
    have : Nat.size f.2.2 ≤ Problem.numLen f.2.2 := le_max_right _ _
    omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun D => ?_⟩
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  suffices h : ∀ l : List (ℕ × List ℕ × ℕ),
      (l.map fun f => 1 + Problem.numLen f.1 + (f.2.1.map Problem.numLen).sum
        + Problem.numLen f.2.2).sum ≤
      (l.map fun f => 2 * (2 * Nat.size f.1 + 1 + (2 * (f.2.1.map fun v => 2 * Nat.size v + 1).sum
        + 1 + Nat.size f.2.2)) + 1).sum by
    have := h D.facts; omega
  intro l
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ht : ∀ t : List ℕ, (t.map Problem.numLen).sum ≤
        (t.map fun v => 2 * Nat.size v + 1).sum := by
      intro t
      induction t with
      | nil => simp
      | cons v t iht =>
        simp only [List.map_cons, List.sum_cons]
        have : Problem.numLen v ≤ Nat.size v + 1 := max_le (by omega) (by omega)
        omega
    have h1 := ht f.2.1
    have : Problem.numLen f.1 ≤ Nat.size f.1 + 1 := max_le (by omega) (by omega)
    have : Problem.numLen f.2.2 ≤ Nat.size f.2.2 + 1 := max_le (by omega) (by omega)
    omega

end Spec

/-- Corollary 5.2, second item: for every closed self-join-free CQ `q`, key constraints `Σ`
(one per relation of `q`), `ε ≥ 1`, attack graph of `q` containing a strong cycle, and every
function returning admissible outputs of APPROX(q, Σ, ε), deciding whether that function
returns `0` on a (valid) N-database is NP-hard under polynomial-time many-one reductions, with
N-databases encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
