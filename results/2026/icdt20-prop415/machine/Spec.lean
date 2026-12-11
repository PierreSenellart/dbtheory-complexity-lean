import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic

/-!
# Bit-string encoding of the instances of `SVC^pdr_{q_{R¬ST}}`

An instance `(D, α)` is encoded with the library's encoding combinators:

* a constant `c : ℕ` is `encNat c = c.bits`, little-endian binary (`0` is the empty word);
* a fact is a tagged sum (`encSum`): `R(a)` is `false :: encNat a`, `S(a, b)` is
  `true :: false :: frame (encNat a) ++ encNat b`, `T(a)` is `true :: true :: encNat a`;
* the database `D` is listed in increasing order for the lexicographic order on the fact
  encodings, and that list is encoded with `encList` (concatenation of framed facts);
* the instance is the pair `(D, α)` encoded with `encPair`: framed encoding of the database,
  followed by the encoding of `α`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A fact as a value of the sum type `ℕ ⊕ (ℕ × ℕ) ⊕ ℕ`: `R(a) ↦ inl a`,
`S(a, b) ↦ inr (inl (a, b))`, `T(a) ↦ inr (inr a)`. -/
def factSum : Problem.Fact → ℕ ⊕ (ℕ × ℕ) ⊕ ℕ
  | .R a => .inl a
  | .S a b => .inr (.inl (a, b))
  | .T a => .inr (.inr a)

theorem factSum_injective : Function.Injective factSum := by
  intro f g h
  cases f <;> cases g <;> simp_all [factSum]

/-- Encoding of a fact: a tagged sum of binary encodings of its constants. -/
def encFact : Problem.Fact ↪ List Bool :=
  (⟨factSum, factSum_injective⟩ : Problem.Fact ↪ ℕ ⊕ (ℕ × ℕ) ⊕ ℕ).trans
    (encSum encNat (encSum (encPair encNat encNat) encNat))

/-- The linear order on facts used to list a database: lexicographic order on their
encodings. -/
@[instance_reducible] def factOrder : LinearOrder Problem.Fact :=
  LinearOrder.lift' encFact encFact.injective

attribute [local instance] factOrder

/-- The facts of a database, in increasing order for `factOrder`. -/
def dbList (D : Finset Problem.Fact) : List Problem.Fact :=
  D.sort (· ≤ ·)

theorem dbList_injective : Function.Injective dbList := by
  intro D D' h
  have h' := congrArg List.toFinset h
  simpa [dbList, Finset.sort_toFinset] using h'

/-- The encoding of an instance `(D, α)`: `encPair (encList encFact) encFact` applied to the
sorted list of the facts of `D` and to `α`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair (encList encFact) encFact (dbList I.db, I.fact), by
    intro I J h
    have h' := (encPair (encList encFact) encFact).injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have h1' := dbList_injective h1
    cases I; cases J
    simp only at h1' h2
    rw [h1', h2]⟩

theorem enc_apply (I : Problem.Instance) :
    enc I = encPair (encList encFact) encFact (dbList I.db, I.fact) := rfl

/-! ### Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem size_le_bitLength (n : ℕ) : Nat.size n ≤ Problem.bitLength n :=
  le_max_right _ _

theorem bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ Nat.size n + 1 := by
  unfold Problem.bitLength; omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = match f with
      | .R a => 1 + Nat.size a
      | .S a b => 3 + 2 * Nat.size a + Nat.size b
      | .T a => 2 + Nat.size a := by
  cases f <;> simp [encFact, factSum, length_frame, Nat.size_eq_bits_len] <;> omega

theorem two_le_factSize (f : Problem.Fact) : 2 ≤ f.size := by
  have h : ∀ n, 1 ≤ Problem.bitLength n := fun n => le_max_left _ _
  cases f with
  | R a => have := h a; simp [Problem.Fact.size]; omega
  | S a b => have := h a; simp [Problem.Fact.size]; omega
  | T a => have := h a; simp [Problem.Fact.size]; omega

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * f.size := by
  rw [length_encFact]
  cases f with
  | R a => have := size_le_bitLength a; simp [Problem.Fact.size]; omega
  | S a b =>
    have := size_le_bitLength a; have := size_le_bitLength b; simp [Problem.Fact.size]; omega
  | T a => have := size_le_bitLength a; simp [Problem.Fact.size]; omega

theorem factSize_le (f : Problem.Fact) : f.size ≤ 3 * (encFact f).length + 3 := by
  rw [length_encFact]
  cases f with
  | R a => have := bitLength_le_size a; simp [Problem.Fact.size]; omega
  | S a b =>
    have := bitLength_le_size a; have := bitLength_le_size b; simp [Problem.Fact.size]; omega
  | T a => have := bitLength_le_size a; simp [Problem.Fact.size]; omega

theorem length_encList (l : List Problem.Fact) :
    (encList encFact l).length = (l.map fun f => 2 * (encFact f).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem sum_dbList (D : Finset Problem.Fact) (g : Problem.Fact → ℕ) :
    ((dbList D).map g).sum = ∑ f ∈ D, g f := by
  unfold dbList
  rw [← List.sum_toFinset g (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ f ∈ I.db, (2 * (encFact f).length + 1)) + 1 + (encFact I.fact).length := by
  rw [enc_apply, length_encPair, length_encList, sum_dbList]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨15, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have hsum : ∑ f ∈ I.db, (2 * (encFact f).length + 1) ≤ ∑ f ∈ I.db, 7 * f.size :=
    Finset.sum_le_sum fun f _ => by
      have := length_encFact_le f; have := two_le_factSize f; omega
  rw [← Finset.mul_sum] at hsum
  have := length_encFact_le I.fact
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨6, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have hsum : ∑ f ∈ I.db, f.size ≤ ∑ f ∈ I.db, 3 * (2 * (encFact f).length + 1) :=
    Finset.sum_le_sum fun f _ => by have := factSize_le f; omega
  rw [← Finset.mul_sum] at hsum
  have := factSize_le I.fact
  unfold Problem.size
  omega

end Spec

/-- Proposition 4.15: `SVC^pdr_{q_{R¬ST}}` is `#P`-hard under polynomial-time Turing
reductions. Every `#P` function, under any encoding of its instances, is computable in
polynomial time with an oracle for the bits of `Problem.count` (instances encoded with
`Spec.enc`, values in binary). -/
def MainStatement : Prop := Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP Problem.count
