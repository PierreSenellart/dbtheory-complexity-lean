import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the instances of `DiversityExplicit[δ]` and the statement of Theorem 5.7

An instance `(S, k, thNum, thDen)` is encoded as the right-nested framed tuple
`encPair encS (encPair encNat (encPair encNat encNat))` of its four fields, in declaration
order, where
* the finite set `S ⊆ ℕ` is the list of its elements in increasing order, encoded with
  `encList encNat` (each element framed, in binary, least significant digit first);
* `k`, `thNum` and `thDen` are in binary (`encNat`, least significant digit first).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A finite set of natural numbers, encoded as the list of its elements in increasing order,
each element written in binary (least significant digit first) and framed (`encList encNat`). -/
def encFinsetNat : Finset ℕ ↪ List Bool :=
  ⟨fun S => encList encNat (S.sort (· ≤ ·)), fun S T h => by
    have h' := (encList encNat).injective h
    rw [← Finset.sort_toFinset S (· ≤ ·), ← Finset.sort_toFinset T (· ≤ ·)]
    rw [h']⟩

@[simp]
theorem encFinsetNat_apply (S : Finset ℕ) :
    encFinsetNat S = encList encNat (S.sort (· ≤ ·)) := rfl

/-- Instances of the decision variant of `DiversityExplicit[δ]`, encoded as the framed tuple
of their fields `S` (`encFinsetNat`), `k`, `thNum` and `thDen` (each `encNat`). -/
enc_structure enc : Problem.Instance where
  S : encFinsetNat, k : encNat, thNum : encNat, thDen : encNat

/-- The length of the encoding of a finite set of naturals. -/
theorem length_encFinsetNat (S : Finset ℕ) :
    (encFinsetNat S).length = S.sum fun e => 2 * Nat.size e + 1 := by
  rw [encFinsetNat_apply, length_encList]
  simp only [encNat_apply, Nat.size_eq_bits_len]
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq S (· ≤ ·), Multiset.map_coe,
    Multiset.sum_coe]

/-- The exact length of the encoding of an instance. -/
theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (i.S.sum fun e => 2 * Nat.size e + 1) + 1 +
      (2 * Nat.size i.k + 1) + (2 * Nat.size i.thNum + 1) + Nat.size i.thDen := by
  rw [enc_apply]
  simp only [encFields, length_encPair, length_encFinsetNat, encNat_apply,
    Nat.size_eq_bits_len]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  have h : (i.S.sum fun e => 2 * Nat.size e + 1) ≤ 2 * i.S.sum fun e => Nat.size e + 1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by omega
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h : (i.S.sum fun e => Nat.size e + 1) ≤ i.S.sum fun e => 2 * Nat.size e + 1 :=
    Finset.sum_le_sum fun e _ => by omega
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

end Spec

/-- Theorem 5.7, decision variant: for some monotone, efficiently computable diversity
function `δ` extending an ultrametric (a value `q : Problem.Param` of the fixed part), the
decision variant of `DiversityExplicit[δ]` is NP-hard under polynomial-time many-one
reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
