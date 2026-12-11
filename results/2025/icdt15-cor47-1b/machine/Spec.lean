import Problem
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Corollary 4.7(1), second sentence, of ten Cate, Kolaitis, Lutz, "Query Repairs"

For inputs consisting of a bounded number of examples, ⪯^cod-generalization-existence is
coNP-complete: for every bound `b` on the number of examples, the problem `Problem.IsYes b`
is in coNP, and for some bound it is coNP-hard under polynomial-time many-one reductions.

Instances are encoded as bit strings with the library's standard encoders
(`Turing.MultiTapeTM.encNat`, `encList`, `encPair`); a finite set is encoded as the list of the
encodings of its elements, sorted lexicographically. See `Spec.NOTES.md`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A finite set, encoded as the list (framed elements, concatenated) of the encodings of its
elements, sorted in the lexicographic order of bit strings. -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h' := (encList encBits).injective h
    have : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), ← Finset.sort_toFinset (t.map e) (· ≤ ·)]
      exact congrArg List.toFinset h'
    exact Finset.map_injective e this⟩

/-- A fact or atom `R(a₁, …, aₙ)`: the relation symbol in binary, then the list of its
arguments, each in binary. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encList encNat)

/-- A database instance: the finite set of its facts. -/
def encDB : Problem.DB ↪ List Bool := encFinset encFact

/-- A data example `(I, a)`: the instance, then the tuple `a` as a list of numbers in binary. -/
def encExample : Problem.DataExample ↪ List Bool := encPair encDB (encList encNat)

/-- A CQ: its list of answer variables, then its list of body atoms. -/
def encCQ : Problem.CQ ↪ List Bool :=
  ⟨fun q => encPair (encList encNat) (encList encFact) (q.head, q.body), fun q q' h => by
    have h' := (encPair (encList encNat) (encList encFact)).injective h
    cases q; cases q'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    subst h1; subst h2; rfl⟩

/-- An annotated CQ `(q, E⁺, E⁻)`: the query, the set of positive examples, the set of
negative examples. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun x => encPair encCQ (encPair (encFinset encExample) (encFinset encExample))
      (x.query, x.pos, x.neg), fun x x' h => by
    have h' := (encPair encCQ (encPair (encFinset encExample) (encFinset encExample))).injective h
    cases x; cases x'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    subst h1; subst h2; subst h3; rfl⟩

/-! ### Length bounds -/

section Lengths

private theorem sum_sort {β : Type} [LinearOrder β] (s : Finset β) (g : β → ℕ) :
    ((s.sort (· ≤ ·)).map g).sum = ∑ x ∈ s, g x := by
  rw [Finset.sum, ← Finset.sort_eq s (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]

private theorem length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ a ∈ s, (2 * (e a).length + 1) := by
  show (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList, sum_sort, Finset.sum_map]
  rfl

private theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem nat_le (n : ℕ) : (encNat n).length ≤ Problem.bits n := by
  rw [length_encNat]; exact le_max_right _ _

private theorem bits_le (n : ℕ) : Problem.bits n ≤ (encNat n).length + 1 := by
  rw [length_encNat]; unfold Problem.bits; omega

private theorem one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

private theorem tuple_le (l : List ℕ) :
    (encList encNat l).length ≤ 2 * Problem.tupleSize l := by
  rw [length_encList]
  unfold Problem.tupleSize
  have : (l.map fun n => 2 * (encNat n).length + 1).sum ≤
      (l.map fun n => 2 * (Problem.bits n + 1)).sum :=
    List.sum_le_sum fun n _ => by have := nat_le n; omega
  rw [List.sum_map_mul_left] at this
  omega

private theorem tupleSize_le (l : List ℕ) :
    Problem.tupleSize l ≤ 2 * (encList encNat l).length + 1 := by
  rw [length_encList]
  unfold Problem.tupleSize
  have : (l.map fun n => Problem.bits n + 1).sum ≤
      (l.map fun n => 2 * (2 * (encNat n).length + 1)).sum :=
    List.sum_le_sum fun n _ => by have := bits_le n; omega
  rw [List.sum_map_mul_left] at this
  omega

private theorem fact_le (f : Problem.Fact) :
    (encFact f).length ≤ 3 * Problem.factSize f := by
  show (encPair encNat (encList encNat) f).length ≤ _
  rw [length_encPair]
  unfold Problem.factSize
  have := nat_le f.1; have := one_le_bits f.1; have := tuple_le f.2
  omega

private theorem factSize_le (f : Problem.Fact) :
    Problem.factSize f ≤ 2 * (encFact f).length := by
  show _ ≤ 2 * (encPair encNat (encList encNat) f).length
  rw [length_encPair]
  unfold Problem.factSize
  have := bits_le f.1; have := tupleSize_le f.2
  omega

private theorem two_le_factSize (f : Problem.Fact) : 2 ≤ Problem.factSize f := by
  unfold Problem.factSize Problem.tupleSize
  have := one_le_bits f.1
  omega

private theorem db_le (I : Problem.DB) : (encDB I).length ≤ 7 * Problem.dbSize I := by
  show (encFinset encFact I).length ≤ _
  rw [length_encFinset]
  unfold Problem.dbSize
  have : ∑ f ∈ I, (2 * (encFact f).length + 1) ≤ 7 * I.sum Problem.factSize := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => by
      have := fact_le f; have := two_le_factSize f; omega
  omega

private theorem dbSize_le (I : Problem.DB) : Problem.dbSize I ≤ (encDB I).length + 1 := by
  show _ ≤ (encFinset encFact I).length + 1
  rw [length_encFinset]
  unfold Problem.dbSize
  have : I.sum Problem.factSize ≤ ∑ f ∈ I, (2 * (encFact f).length + 1) :=
    Finset.sum_le_sum fun f _ => by have := factSize_le f; omega
  omega

private theorem example_le (e : Problem.DataExample) :
    (encExample e).length ≤ 15 * Problem.exampleSize e := by
  show (encPair encDB (encList encNat) e).length ≤ _
  rw [length_encPair]
  unfold Problem.exampleSize
  have := db_le e.1; have := tuple_le e.2
  have : 1 ≤ Problem.dbSize e.1 := by unfold Problem.dbSize; omega
  omega

private theorem exampleSize_le (e : Problem.DataExample) :
    Problem.exampleSize e ≤ 2 * (encExample e).length := by
  show _ ≤ 2 * (encPair encDB (encList encNat) e).length
  rw [length_encPair]
  unfold Problem.exampleSize
  have := dbSize_le e.1; have := tupleSize_le e.2
  omega

private theorem one_le_exampleSize (e : Problem.DataExample) : 1 ≤ Problem.exampleSize e := by
  unfold Problem.exampleSize Problem.dbSize
  omega

private theorem examples_le (s : Finset Problem.DataExample) :
    (encFinset encExample s).length ≤ 31 * s.sum Problem.exampleSize := by
  rw [length_encFinset, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => by
    have := example_le e; have := one_le_exampleSize e; omega

private theorem examplesSize_le (s : Finset Problem.DataExample) :
    s.sum Problem.exampleSize ≤ (encFinset encExample s).length := by
  rw [length_encFinset]
  exact Finset.sum_le_sum fun e _ => by have := exampleSize_le e; omega

private theorem length_encCQ (q : Problem.CQ) :
    (encCQ q).length = 2 * (encList encNat q.head).length + 1 +
      (q.body.map fun f => 2 * (encFact f).length + 1).sum := by
  show (encPair (encList encNat) (encList encFact) (q.head, q.body)).length = _
  rw [length_encPair, length_encList encFact]

private theorem cq_le (q : Problem.CQ) : (encCQ q).length ≤ 7 * Problem.cqSize q := by
  rw [length_encCQ]
  unfold Problem.cqSize
  have := tuple_le q.head
  have : (q.body.map fun f => 2 * (encFact f).length + 1).sum ≤
      (q.body.map fun f => 7 * Problem.factSize f).sum :=
    List.sum_le_sum fun f _ => by have := fact_le f; have := two_le_factSize f; omega
  rw [List.sum_map_mul_left] at this
  omega

private theorem cqSize_le (q : Problem.CQ) : Problem.cqSize q ≤ (encCQ q).length + 1 := by
  rw [length_encCQ]
  unfold Problem.cqSize
  have := tupleSize_le q.head
  have : (q.body.map Problem.factSize).sum ≤
      (q.body.map fun f => 2 * (encFact f).length + 1).sum :=
    List.sum_le_sum fun f _ => by have := factSize_le f; omega
  omega

private theorem length_enc (x : Problem.Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encFinset encExample x.pos).length + 1 + (encFinset encExample x.neg).length) := by
  show (encPair encCQ (encPair (encFinset encExample) (encFinset encExample))
    (x.query, x.pos, x.neg)).length = _
  rw [length_encPair, length_encPair]

end Lengths

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨62, 1, fun x => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := cq_le x.query; have := examples_le x.pos; have := examples_le x.neg
  omega

/-- The size of an instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun x => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := cqSize_le x.query; have := examplesSize_le x.pos; have := examplesSize_le x.neg
  omega

end Spec

open Cslib.Complexity in
/-- Corollary 4.7(1), second sentence: for every bound on the number of examples,
⪯^cod-generalization-existence restricted to inputs with at most that many examples is in coNP,
and for some bound it is coNP-hard. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ coNP Spec.enc) ∧
  (∃ q, coNPHard Spec.enc {i | Problem.IsYes q i})
