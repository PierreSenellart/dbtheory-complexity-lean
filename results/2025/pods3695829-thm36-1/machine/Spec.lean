import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 3.6 (1): WhyMultiplicity_ALL[C] is NP-complete, C ∈ {Dat, LDat}

The instances of `Problem` (a database, a tuple, and a bag given as a list of pairs) are encoded
as bit strings with the library's standard combinators: natural numbers in binary (`encNat`),
lists as concatenations of framed elements (`encList`), and records as right-nested framed tuples
of their fields (`enc_structure`, built on `encPair`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A predicate `R/n`: its name and its arity, both in binary. -/
enc_structure encPred : Problem.Pred where name : encNat, arity : encNat

/-- A fact `R(c̄)`: its predicate, then the list of its constants in binary. -/
enc_structure encFact : Problem.Fact where pred : encPred, args : (encList encNat)

/-- An entry `(α, k)` of the bag: the fact `α`, then the multiplicity `k` in binary. -/
def encBagEntry : Problem.Fact × ℕ ↪ List Bool := encPair encFact encNat

/-- An instance: the list of facts of the database, the list of constants of the tuple, and the
list of the pairs of the bag, in this order. -/
enc_structure encInstance : Problem.Instance where
  db : (encList encFact), tuple : (encList encNat), bag : (encList encBagEntry)

/-- The encoding of the instances of `WhyMultiplicity_ALL[Q]` as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.numSize n := by
  rw [length_encNat]; exact le_max_right _ _

theorem numSize_le (n : ℕ) : Problem.numSize n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.numSize]; omega

theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := le_max_left _ _

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * (2 * (encNat f.pred.name).length + 1 +
      (encNat f.pred.arity).length) + 1 + (encList encNat f.args).length := by
  simp only [encFact_apply, encFactFields, encPair_apply, List.length_append, length_frame,
    encPred_apply, encPredFields]

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 5 * Problem.factSize f := by
  rw [length_encFact, length_encList, Problem.factSize]
  have h1 := length_encNat_le f.pred.name
  have h2 := length_encNat_le f.pred.arity
  have h3 : (f.args.map fun a => 2 * (encNat a).length + 1).sum ≤
      3 * (f.args.map Problem.numSize).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum ?_
    · intro a _
      have := length_encNat_le a
      have := one_le_numSize a
      omega
  omega

theorem factSize_le (f : Problem.Fact) : Problem.factSize f ≤ (encFact f).length := by
  rw [length_encFact, length_encList, Problem.factSize]
  have h1 := numSize_le f.pred.name
  have h2 := numSize_le f.pred.arity
  have h3 : (f.args.map Problem.numSize).sum ≤
      (f.args.map fun a => 2 * (encNat a).length + 1).sum := by
    refine List.sum_le_sum ?_
    · intro a _
      have := numSize_le a
      omega
  omega

theorem length_encBagEntry (p : Problem.Fact × ℕ) :
    (encBagEntry p).length = 2 * (encFact p.1).length + 1 + (encNat p.2).length := by
  simp only [encBagEntry, length_encPair]

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encList encFact i.db).length + 1 +
      (2 * (encList encNat i.tuple).length + 1) + (encList encBagEntry i.bag).length := by
  simp only [enc, encInstance_apply, encInstanceFields, encPair_apply, List.length_append,
    length_frame]
  ring

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨22, 1, fun i => ?_⟩
  rw [pow_one, length_enc, length_encList, length_encList, length_encList, Problem.size]
  have hdb : (i.db.map fun a => 2 * (encFact a).length + 1).sum ≤
      11 * (i.db.map Problem.factSize).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum ?_
    · intro a _
      have := length_encFact_le a
      have : 1 ≤ Problem.factSize a := by rw [Problem.factSize]; omega
      omega
  have htu : (i.tuple.map fun a => 2 * (encNat a).length + 1).sum ≤
      3 * (i.tuple.map Problem.numSize).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum ?_
    · intro a _
      have := length_encNat_le a
      have := one_le_numSize a
      omega
  have hbag : (i.bag.map fun a => 2 * (encBagEntry a).length + 1).sum ≤
      20 * (i.bag.map fun p => Problem.factSize p.1 + Problem.numSize p.2).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum ?_
    · intro a _
      rw [length_encBagEntry]
      have := length_encFact_le a.1
      have := length_encNat_le a.2
      have := one_le_numSize a.2
      omega
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [pow_one, one_mul, length_enc, length_encList, length_encList, length_encList, Problem.size]
  have hdb : (i.db.map Problem.factSize).sum ≤
      (i.db.map fun a => 2 * (encFact a).length + 1).sum := by
    refine List.sum_le_sum ?_
    · intro a _
      have := factSize_le a
      omega
  have htu : (i.tuple.map Problem.numSize).sum ≤
      (i.tuple.map fun a => 2 * (encNat a).length + 1).sum := by
    refine List.sum_le_sum ?_
    · intro a _
      have := numSize_le a
      omega
  have hbag : (i.bag.map fun p => Problem.factSize p.1 + Problem.numSize p.2).sum ≤
      (i.bag.map fun a => 2 * (encBagEntry a).length + 1).sum := by
    refine List.sum_le_sum ?_
    · intro a _
      rw [length_encBagEntry]
      have := factSize_le a.1
      have := numSize_le a.2
      omega
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 3.6 (1): for every value of the fixed part (a class `C ∈ {Dat, LDat}` and a query
`Q` from `C`), `WhyMultiplicity_ALL[Q]` is in NP; and for each of the two classes `C`, some query
`Q` from `C` makes `WhyMultiplicity_ALL[Q]` NP-hard under polynomial-time many-one reductions.
Instances are encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧ NPHard Spec.enc {i | Problem.IsYes q i})
