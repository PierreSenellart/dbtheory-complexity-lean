import Problem
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Theorem 3.3 of Standke–Kimelfeld as a hardness statement

`Spec.enc` encodes an instance of `Problem` (the endogenous facts, the exogenous facts, and
the fact `f`) as a bit string, with the library's binary encoding of natural numbers
(`encNat`), its framed encoding of pairs (`encPair`), and its framed encoding of lists
(`encList`). `MainStatement` states that, for every value of the fixed part, `Problem.count`
is `#P`-hard under polynomial-time Turing reductions (oracle access to the bits of
`Problem.count q`, with instances encoded by `Spec.enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The isomorphism between instances and triples `(Dⁿ, (Dˣ, f))`. -/
def toTriple : Problem.Instance ≃ List Problem.Fact × (List Problem.Fact × Problem.Fact) where
  toFun i := (i.endo, (i.exo, i.fact))
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoding of a fact `R(a₁, …, a_k)`: the relation name in binary, framed, followed by the
list of the constants, each in binary and framed. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encList encNat)

/-- Encoding of an instance: the framed list of endogenous facts, then the framed list of
exogenous facts, then the fact `f`; every fact is encoded by `encFact` and framed inside
its list. -/
def enc : Problem.Instance ↪ List Bool :=
  toTriple.toEmbedding.trans (encPair (encList encFact) (encPair (encList encFact) encFact))

lemma enc_apply (i : Problem.Instance) :
    enc i = encPair (encList encFact) (encPair (encList encFact) encFact)
      (i.endo, (i.exo, i.fact)) := rfl

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

lemma length_encList_encNat (l : List ℕ) :
    (encList encNat l).length = (l.map fun a => 2 * Nat.size a + 1).sum := by
  rw [length_encList]
  simp only [length_encNat]

lemma size_le_bitLength (n : ℕ) : Nat.size n ≤ Problem.bitLength n :=
  le_max_left _ _

lemma bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ Nat.size n + 1 := by
  unfold Problem.bitLength; omega

lemma length_encFact (g : Problem.Fact) :
    (encFact g).length = 2 * Nat.size g.1 + 1 + (g.2.map fun a => 2 * Nat.size a + 1).sum := by
  simp only [encFact, length_encPair, length_encNat, length_encList_encNat]

lemma length_encFact_le (g : Problem.Fact) : (encFact g).length ≤ 2 * Problem.factSize g := by
  rw [length_encFact]
  unfold Problem.factSize
  obtain ⟨R, l⟩ := g
  have h1 := size_le_bitLength R
  have h2 : (l.map fun a => 2 * Nat.size a + 1).sum ≤ 2 * (l.map Problem.bitLength).sum + l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := size_le_bitLength a
      omega
  simp only
  omega

lemma factSize_le_length_encFact (g : Problem.Fact) :
    Problem.factSize g ≤ 2 * (encFact g).length := by
  rw [length_encFact]
  unfold Problem.factSize
  obtain ⟨R, l⟩ := g
  have h1 := bitLength_le_size R
  have h2 : (l.map Problem.bitLength).sum + l.length ≤
      2 * (l.map fun a => 2 * Nat.size a + 1).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := bitLength_le_size a
      omega
  simp only
  omega

lemma length_encList_encFact_le (l : List Problem.Fact) :
    (encList encFact l).length ≤ 5 * (l.map Problem.factSize).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := length_encFact_le g
    have : 1 ≤ Problem.factSize g := by unfold Problem.factSize; omega
    omega

lemma sum_factSize_le_length_encList (l : List Problem.Fact) :
    (l.map Problem.factSize).sum ≤ (encList encFact l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := factSize_le_length_encFact g
    omega

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encList encFact i.endo).length + 1 +
      (2 * (encList encFact i.exo).length + 1 + (encFact i.fact).length) := by
  rw [enc_apply, length_encPair, length_encPair]

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨22, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := length_encList_encFact_le i.endo
  have h2 := length_encList_encFact_le i.exo
  have h3 := length_encFact_le i.fact
  omega

/-- The size of an instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := sum_factSize_le_length_encList i.endo
  have h2 := sum_factSize_le_length_encList i.exo
  have h3 := factSize_le_length_encFact i.fact
  omega

end Spec

/-- **Theorem 3.3** (Standke–Kimelfeld): for every aggregate conjunctive query
`A = α ∘ τ ∘ Q` with `τ ≡ c`, `α` constant per singleton with `α({{c}}) ≠ 0`, and `Q`
self-join-free and not all-hierarchical (the fixed part `q`), every function in `#P`
is computable in polynomial time with an oracle for the bits of `Problem.count q`,
whose instances are encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
