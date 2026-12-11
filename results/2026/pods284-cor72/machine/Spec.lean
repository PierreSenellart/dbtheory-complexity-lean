import Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting

/-!
# Encoding of the instances of `Problem` as bit strings, and the statement of Corollary 7.2

* A rational constant is encoded by the library's `encRat` (numerator in binary
  sign-magnitude form, framed, followed by the denominator in binary).
* A fact `R(a₁, …, a_k)` is encoded as the pair `(R, [a₁, …, a_k])`, with `R` in binary
  (`encNat`) and the list of constants by `encList encRat`.
* An instance `(Dⁿ, Dˣ, f)` is encoded as the nested pair `(Dⁿ, (Dˣ, f))`, with both lists of
  facts encoded by `encList`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of a fact `R(a₁, …, a_k)` as the framed binary code of `R` followed by the list
of the codes of its constants. -/
def encFact : Problem.Fact ↪ List Bool where
  toFun F := encPair encNat (encList encRat) (F.rel, F.args)
  inj' F G h := by
    have h' := (encPair encNat (encList encRat)).injective h
    simp only [Prod.mk.injEq] at h'
    cases F; cases G
    simp_all

/-- Encoding of an instance `(Dⁿ, Dˣ, f)` as the nested pair `(Dⁿ, (Dˣ, f))`. -/
def enc : Problem.Instance ↪ List Bool where
  toFun I := encPair (encList encFact) (encPair (encList encFact) encFact)
    (I.endo, (I.exo, I.fact))
  inj' I J h := by
    have h' := (encPair (encList encFact) (encPair (encList encFact) encFact)).injective h
    simp only [Prod.mk.injEq] at h'
    cases I; cases J
    simp_all

theorem length_encRat_bounds (v : ℚ) :
    Problem.ratSize v ≤ (encRat v).length ∧ (encRat v).length ≤ 3 * Problem.ratSize v := by
  rw [length_encRat]
  unfold Problem.ratSize
  omega

/-- Number of bits spent on a framed rational constant in the code of a fact. -/
def ratCost (a : ℚ) : ℕ := 2 * (encRat a).length + 1

theorem length_encFact (F : Problem.Fact) :
    (encFact F).length = 2 * (Nat.size F.rel) + 1 + (F.args.map ratCost).sum := by
  change (encPair encNat (encList encRat) (F.rel, F.args)).length = _
  rw [length_encPair, length_encList, encNat_apply, Nat.size_eq_bits_len]
  rfl

theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem sum_map_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem length_encFact_bounds (F : Problem.Fact) :
    Problem.factSize F ≤ (encFact F).length ∧ (encFact F).length ≤ 7 * Problem.factSize F := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 := sum_map_le F.args Problem.ratSize ratCost
    (fun a => by have := (length_encRat_bounds a).1; unfold ratCost; omega)
  have h2 := sum_map_le F.args ratCost
    (fun a => 7 * Problem.ratSize a)
    (fun a => by
      have := (length_encRat_bounds a).2
      unfold ratCost
      have : 1 ≤ Problem.ratSize a := by unfold Problem.ratSize; omega
      omega)
  rw [sum_map_mul] at h2
  constructor <;> omega

theorem length_encList_encFact_bounds (l : List Problem.Fact) :
    (l.map Problem.factSize).sum ≤ (encList encFact l).length ∧
      (encList encFact l).length ≤ 15 * (l.map Problem.factSize).sum := by
  rw [length_encList]
  have h1 := sum_map_le l Problem.factSize (fun a => 2 * (encFact a).length + 1)
    (fun a => by have := (length_encFact_bounds a).1; omega)
  have h2 := sum_map_le l (fun a => 2 * (encFact a).length + 1)
    (fun a => 15 * Problem.factSize a)
    (fun a => by
      have := (length_encFact_bounds a).2
      have : 1 ≤ Problem.factSize a := by unfold Problem.factSize; omega
      omega)
  rw [sum_map_mul] at h2
  exact ⟨h1, h2⟩

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encList encFact I.endo).length + 1 +
      (2 * (encList encFact I.exo).length + 1 + (encFact I.fact).length) := by
  change (encPair (encList encFact) (encPair (encList encFact) encFact)
    (I.endo, (I.exo, I.fact))).length = _
  rw [length_encPair, length_encPair]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨32, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := (length_encList_encFact_bounds I.endo).2
  have h2 := (length_encList_encFact_bounds I.exo).2
  have h3 := (length_encFact_bounds I.fact).2
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := (length_encList_encFact_bounds I.endo).1
  have h2 := (length_encList_encFact_bounds I.exo).1
  have h3 := (length_encFact_bounds I.fact).1
  unfold Problem.size
  omega

end Spec

/-- Corollary 7.2: for every aggregate query `A = α ∘ τ^i_id ∘ Q` as in `Problem.Param`, every
function of `#P` is computable in polynomial time with an oracle for the bits of
`Problem.count q` (the encoded Shapley value), that is, `Problem.count q` is `FP^#P`-hard. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
