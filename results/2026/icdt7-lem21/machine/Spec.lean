import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Encoding of positive CNF game instances as bit strings

An instance `(m, clauses, p)` is encoded with the library's encodings of
`Turing.MultiTapeTM`:

  `encPair encUnary (encPair encNat (encList (encList encNat))) (m, p, clauses)`

that is, `m` in unary (framed), then the player `p` in binary (framed), then the list of
clauses, each clause being the list of its variable indices in binary.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The components of an instance: number of variables, player, clauses. -/
def toTuple (I : Problem.Instance) : ℕ × ℕ × List (List ℕ) :=
  (I.numVars, I.player, I.clauses)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨m, cs, p⟩ ⟨m', cs', p'⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the components: `m` in unary, `p` in binary, clauses as a list of lists of
binary numbers. -/
def encTuple : ℕ × ℕ × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encNat (encList (encList encNat)))

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encTuple (toTuple I), fun _ _ h => toTuple_injective (encTuple.injective h)⟩

theorem enc_apply (I : Problem.Instance) :
    enc I = frame (List.replicate I.numVars true) ++
      (frame I.player.bits ++ encList (encList encNat) I.clauses) := rfl

/-- Length of the encoding of a clause. -/
theorem length_encList_nat (D : List ℕ) :
    (encList encNat D).length = (D.map (fun j => 2 * Nat.size j + 1)).sum := by
  induction D with
  | nil => simp
  | cons j D ih =>
    simp only [encList_cons, List.length_append, length_frame, encNat_apply, ih,
      List.map_cons, List.sum_cons, ← Nat.size_eq_bits_len]

/-- Length of the encoding of the clause list. -/
theorem length_encList_clauses (cs : List (List ℕ)) :
    (encList (encList encNat) cs).length =
      (cs.map (fun D => 2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1)).sum := by
  induction cs with
  | nil => simp
  | cons D cs ih =>
    simp only [encList_cons, List.length_append, length_frame, length_encList_nat, ih,
      List.map_cons, List.sum_cons]

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.numVars + 1 + (2 * Nat.size I.player + 1) +
      (I.clauses.map (fun D => 2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1)).sum := by
  rw [enc_apply]
  simp only [List.length_append, length_frame, List.length_replicate,
    length_encList_clauses, ← Nat.size_eq_bits_len]
  omega

theorem clause_le (D : List ℕ) :
    2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1 ≤
      4 * (1 + (D.map (fun j => Nat.size j + 1)).sum) := by
  have : (D.map (fun j => 2 * Nat.size j + 1)).sum ≤ 2 * (D.map (fun j => Nat.size j + 1)).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (fun j _ => by omega)
  omega

theorem clause_ge (D : List ℕ) :
    1 + (D.map (fun j => Nat.size j + 1)).sum ≤
      2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1 := by
  have : (D.map (fun j => Nat.size j + 1)).sum ≤ (D.map (fun j => 2 * Nat.size j + 1)).sum :=
    List.sum_le_sum (fun j _ => by omega)
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h : (I.clauses.map (fun D => 2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1)).sum ≤
      4 * (I.clauses.map (fun D => 1 + (D.map (fun j => Nat.size j + 1)).sum)).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (fun D _ => clause_le D)
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h : (I.clauses.map (fun D => 1 + (D.map (fun j => Nat.size j + 1)).sum)).sum ≤
      (I.clauses.map (fun D => 2 * (D.map (fun j => 2 * Nat.size j + 1)).sum + 1)).sum :=
    List.sum_le_sum (fun D _ => clause_ge D)
  unfold Problem.size
  omega

end Spec

/-- Lemma 21: computing `Problem.count` (that is, `m! · Shapley(p, ν_CNF)` in the positive CNF
game) is `FP^#P`-hard: every function in `#P`, for any encoding `enc` of its instances, is
computable in polynomial time (input encoded by `enc`, output in binary by `encNat`) by an oracle
machine whose oracle is the bit graph of `Problem.count`, i.e. the set of words
`encPair Spec.enc encNat (I, k)` such that bit `k` of `Problem.count I` is `1`. -/
def MainStatement : Prop := Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP Problem.count
