import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Bit-string encoding of the instances of Proposition 6.1, and the statement

`Spec.enc` encodes an instance `Problem.Instance` (an NFA for `K` and a list of NFAs for
`L_1, …, L_p`) as a bit string, with the library's binary encoding of natural numbers
(`encNat`), framed pairs (`encPair`) and framed lists (`encList`). `Spec.enc_length_le` and
`Spec.size_le_enc` show that the length of the encoding and `Problem.size` are polynomially
related (in fact linearly).

`MainStatement` states Proposition 6.1: for some fixed alphabet `Fin q`, the restricted
containment problem `{i | Problem.IsYes q i}` is `EXPSPACE`-hard under polynomial-time many-one
reductions, with respect to the encoding `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A transition `(p, a, q)`: the framed binary encoding of `p`, the framed binary encoding of
`a`, then the binary encoding of `q`. -/
def encTrans : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An NFA, as the tuple of its fields: the number of states in binary, the list of
transitions, the list of initial states in binary and the list of final states in binary.
Every field but the last is framed, and every list element is framed. -/
enc_structure encNFA : Problem.NFAData where
  numStates : encNat, transitions : (encList encTrans),
  initial : (encList encNat), final : (encList encNat)

/-- An instance, as the pair of its fields: the framed encoding of the NFA for `K`, then the list
of the encodings of the NFAs for `L_1, …, L_p`, each framed. -/
enc_structure encInstance : Problem.Instance where
  K : encNFA, Ls : (encList encNFA)

/-- The encoding of the instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encList_le {α : Type} (e : α ↪ List Bool) (g : α → ℕ) (c : ℕ)
    (l : List α) (h : ∀ a ∈ l, 2 * (e a).length + 1 ≤ c * g a) :
    (encList e l).length ≤ c * (l.map g).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem le_length_encList {α : Type} (e : α ↪ List Bool) (g : α → ℕ)
    (l : List α) (h : ∀ a ∈ l, g a ≤ 2 * (e a).length + 1) :
    (l.map g).sum ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem size_le_bitLength (n : ℕ) : Nat.size n ≤ Problem.bitLength n :=
  le_max_right _ _

theorem bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ Nat.size n + 1 := by
  unfold Problem.bitLength; omega

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n :=
  le_max_left _ _

/-- The transition weight in `Problem.NFAData.size`. -/
def transWeight (t : ℕ × ℕ × ℕ) : ℕ :=
  Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2

theorem length_encTrans (t : ℕ × ℕ × ℕ) :
    (encTrans t).length = 2 * Nat.size t.1 + 1 + (2 * Nat.size t.2.1 + 1 + Nat.size t.2.2) := by
  simp only [encTrans, length_encPair, length_encNat]

theorem encTrans_upper (t : ℕ × ℕ × ℕ) : 2 * (encTrans t).length + 1 ≤ 9 * transWeight t := by
  rw [length_encTrans]
  unfold transWeight
  have := size_le_bitLength t.1; have := size_le_bitLength t.2.1
  have := size_le_bitLength t.2.2; have := one_le_bitLength t.1
  have := one_le_bitLength t.2.1; have := one_le_bitLength t.2.2
  omega

theorem encTrans_lower (t : ℕ × ℕ × ℕ) : transWeight t ≤ 2 * (encTrans t).length + 1 := by
  rw [length_encTrans]
  unfold transWeight
  have := bitLength_le_size t.1; have := bitLength_le_size t.2.1
  have := bitLength_le_size t.2.2
  omega

theorem encNat_upper (n : ℕ) : 2 * (encNat n).length + 1 ≤ 3 * Problem.bitLength n := by
  rw [length_encNat]
  have := size_le_bitLength n; have := one_le_bitLength n
  omega

theorem encNat_lower (n : ℕ) : Problem.bitLength n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat]
  have := bitLength_le_size n
  omega

theorem length_encNFA (A : Problem.NFAData) :
    (encNFA A).length = 2 * Nat.size A.numStates + 1 +
      (2 * (encList encTrans A.transitions).length + 1 +
        (2 * (encList encNat A.initial).length + 1 + (encList encNat A.final).length)) := by
  simp only [encNFA_apply, encNFAFields, length_encPair, length_encNat]

theorem encNFA_upper (A : Problem.NFAData) : (encNFA A).length ≤ 18 * A.size := by
  have hT := length_encList_le encTrans transWeight 9 A.transitions
    (fun t _ => encTrans_upper t)
  have hI := length_encList_le encNat Problem.bitLength 3 A.initial
    (fun n _ => encNat_upper n)
  have hF := length_encList_le encNat Problem.bitLength 3 A.final
    (fun n _ => encNat_upper n)
  have hn := size_le_bitLength A.numStates
  rw [length_encNFA]
  unfold Problem.NFAData.size
  have e : (A.transitions.map fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1
      + Problem.bitLength t.2.2) = A.transitions.map transWeight := rfl
  rw [e]
  omega

theorem encNFA_lower (A : Problem.NFAData) : A.size ≤ (encNFA A).length := by
  have hT := le_length_encList encTrans transWeight A.transitions
    (fun t _ => encTrans_lower t)
  have hI := le_length_encList encNat Problem.bitLength A.initial
    (fun n _ => encNat_lower n)
  have hF := le_length_encList encNat Problem.bitLength A.final
    (fun n _ => encNat_lower n)
  have hn := bitLength_le_size A.numStates
  rw [length_encNFA]
  unfold Problem.NFAData.size
  have e : (A.transitions.map fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1
      + Problem.bitLength t.2.2) = A.transitions.map transWeight := rfl
  rw [e]
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encNFA i.K).length + 1 + (encList encNFA i.Ls).length := by
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair]

theorem enc_upper (i : Problem.Instance) : (enc i).length ≤ 37 * Problem.size i := by
  have hL := length_encList_le encNFA Problem.NFAData.size 37 i.Ls
    (fun A _ => by
      have := encNFA_upper A
      have : 1 ≤ A.size := by unfold Problem.NFAData.size; omega
      omega)
  have hK := encNFA_upper i.K
  rw [length_enc]
  unfold Problem.size
  omega

theorem enc_lower (i : Problem.Instance) : Problem.size i ≤ (enc i).length := by
  have hL := le_length_encList encNFA Problem.NFAData.size i.Ls
    (fun A _ => by have := encNFA_lower A; omega)
  have hK := encNFA_lower i.K
  rw [length_enc]
  unfold Problem.size
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨37, 1, fun i => by have := enc_upper i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := enc_lower i; rw [pow_one]; omega⟩

end Spec

/-- **Proposition 6.1.** There is a fixed alphabet `Fin q` over which the containment problem for
Boolean CRPQs, restricted to instances `γ₁() = x –K→ y ⫅? ⋀_{j∈⟦1,p⟧} x –L_j→ y = γ₂()`
satisfying conditions (1) and (2), is `EXPSPACE`-hard under polynomial-time many-one reductions,
with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
