import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Bit-string encoding of `Res_set(axb|cxd)` instances, and the statement of Proposition 4.12

An instance `(D, k)` is encoded as the pair (`encPair`) of the encoded database and the binary
threshold `encNat k`. A database is encoded as the list (`encList`) of the words of its facts,
taken in increasing lexicographic order of these words, so that the encoding of the finite set
`D` is canonical. A fact `v --ℓ--> v'` is encoded as the tuple `encPair encNat (encPair
encLetter encNat) (v, ℓ, v')`: node identifiers in binary, the label by its unary rank in the
fixed enumeration `a, x, b, c, d` (`encFinEnum`).

See `Spec.NOTES.md` for the choices made.
-/

open Turing.MultiTapeTM

namespace Spec

/-- The fixed enumeration `a, x, b, c, d` of the alphabet. -/
instance : FinEnum Problem.Letter :=
  FinEnum.ofList [.a, .x, .b, .c, .d] (by intro l; cases l <;> decide)

/-- Letters encoded by their unary rank in the enumeration `a, x, b, c, d`. -/
def encLetter : Problem.Letter ↪ List Bool := encFinEnum Problem.Letter

/-- A fact `v --ℓ--> v'` encoded as the tuple `(v, ℓ, v')`, with nodes in binary. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encPair encLetter encNat)

/-- The words of the facts of `D`, in increasing lexicographic order. -/
def dbWords (D : Problem.Database) : List (List Bool) :=
  (D.map encFact).sort (· ≤ ·)

theorem dbWords_injective : Function.Injective dbWords := by
  intro D D' h
  have h' : (D.map encFact) = (D'.map encFact) := by
    rw [← Finset.sort_toFinset (D.map encFact) (· ≤ ·),
      ← Finset.sort_toFinset (D'.map encFact) (· ≤ ·)]
    exact congrArg List.toFinset h
  exact Finset.map_injective encFact h'

/-- A database encoded as the list of the words of its facts, in lexicographic order. -/
def encDb : Problem.Database ↪ List Bool :=
  ⟨fun D => encList encBits (dbWords D), fun _ _ h =>
    dbWords_injective ((encList encBits).injective h)⟩

/-- An instance `(D, k)` encoded as the pair of the encoded database and `k` in binary. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair encDb encNat (I.db, I.k), fun I J h => by
    have := (encPair encDb encNat).injective h
    cases I; cases J
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    subst h1; subst h2; rfl⟩

/-! ### Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem length_encLetter_le (l : Problem.Letter) : (encLetter l).length ≤ 4 := by
  have := length_encFinEnum_lt l
  have hc : Nat.card Problem.Letter = 5 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard]; rfl
  unfold encLetter; omega

/-- The cost of a fact in `Problem.size`. -/
def factCost (f : Problem.Fact) : ℕ :=
  Problem.bitLength f.tail + 1 + Problem.bitLength f.head

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length =
      2 * Nat.size f.tail + 1 + (2 * (encLetter f.label).length + 1 + Nat.size f.head) := by
  simp only [encFact, length_encPair, length_encNat]; rfl

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 12 * factCost f := by
  have h1 := length_encFact f
  have h2 := length_encLetter_le f.label
  have h3 : Nat.size f.tail ≤ Problem.bitLength f.tail := le_max_right _ _
  have h4 : Nat.size f.head ≤ Problem.bitLength f.head := le_max_right _ _
  have h5 : 1 ≤ Problem.bitLength f.tail := le_max_left _ _
  unfold factCost; omega

theorem factCost_le (f : Problem.Fact) : factCost f ≤ (encFact f).length + 1 := by
  have h1 := length_encFact f
  have h3 : Problem.bitLength f.tail ≤ Nat.size f.tail + 1 := by
    unfold Problem.bitLength; omega
  have h4 : Problem.bitLength f.head ≤ Nat.size f.head + 1 := by
    unfold Problem.bitLength; omega
  unfold factCost; omega

theorem length_encDb (D : Problem.Database) :
    (encDb D).length = ∑ f ∈ D, (2 * (encFact f).length + 1) := by
  change (encList encBits (dbWords D)).length = _
  rw [length_encList]
  have : ((dbWords D).map fun w => 2 * (encBits w).length + 1).sum =
      ∑ w ∈ D.map encFact, (2 * w.length + 1) := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (D.map encFact) (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
    rfl
  rw [this, Finset.sum_map]

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encDb I.db).length + 1 + Nat.size I.k := by
  change (encPair encDb encNat (I.db, I.k)).length = _
  rw [length_encPair, length_encNat]

theorem size_eq (I : Problem.Instance) :
    Problem.size I = (∑ f ∈ I.db, factCost f) + Problem.bitLength I.k := rfl

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨50, 1, fun I => ?_⟩
  rw [length_enc, length_encDb, size_eq, pow_one]
  have hsum : ∑ f ∈ I.db, (2 * (encFact f).length + 1) ≤ ∑ f ∈ I.db, 25 * factCost f := by
    apply Finset.sum_le_sum
    intro f _
    have := length_encFact_le f
    have : 1 ≤ factCost f := by unfold factCost; omega
    omega
  rw [← Finset.mul_sum] at hsum
  have hk : Nat.size I.k ≤ Problem.bitLength I.k := le_max_right _ _
  nlinarith

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, length_encDb, size_eq, pow_one, one_mul]
  have hsum : ∑ f ∈ I.db, factCost f ≤ ∑ f ∈ I.db, (2 * (encFact f).length + 1) := by
    apply Finset.sum_le_sum
    intro f _
    have := factCost_le f
    omega
  have hk : Problem.bitLength I.k ≤ Nat.size I.k + 1 := by
    unfold Problem.bitLength; omega
  omega

end Spec

/-- Proposition 4.12 (Proposition 4.13 of the full version): `Res_set(axb|cxd)` is NP-hard. Every
problem in NP, under any encoding of its instances, reduces in polynomial time to deciding
`RES_set(Q_{axb|cxd}, D) ≤ k` for instances `(D, k)` encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
