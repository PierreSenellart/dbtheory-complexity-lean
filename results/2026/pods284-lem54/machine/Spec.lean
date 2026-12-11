import Problem
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Bit-string encoding of the instances of `Problem`, and the statement of Lemma 5.4

* A rational constant is encoded by the library's `encRat` (framed binary pair of the
  sign-magnitude numerator and the binary denominator).
* A fact is encoded by the library's tagged sum `encSum`: tag `false` followed by
  `encPair encRat encRat (a, b)` for `R(a, b)`, tag `true` followed by `encRat b` for `S(b)`.
* A finite set of facts is encoded by `encList` of its elements listed in increasing
  lexicographic order of their codes.
* An instance is the framed pair `(endo, (exo, fact))`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A fact as an element of `(ℚ × ℚ) ⊕ ℚ`: `R(a, b) ↦ inl (a, b)`, `S(b) ↦ inr b`. -/
def factToSum : Problem.Fact → (ℚ × ℚ) ⊕ ℚ
  | .R a b => .inl (a, b)
  | .S b => .inr b

theorem factToSum_injective : Function.Injective factToSum := by
  rintro (⟨a, b⟩ | b) (⟨a', b'⟩ | b') h <;> simp_all [factToSum]

/-- Encoding of a fact: a tag bit (`false` for `R`, `true` for `S`) followed by the
encoding of its constants (`encPair encRat encRat` for `R`, `encRat` for `S`). -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun x => encSum (encPair encRat encRat) encRat (factToSum x),
    fun _ _ h => factToSum_injective ((encSum (encPair encRat encRat) encRat).injective h)⟩

/-- Facts ordered by the lexicographic order of their codes. -/
instance factLinearOrder : LinearOrder Problem.Fact :=
  LinearOrder.lift' encFact encFact.injective

/-- The facts of a finite set, in increasing order (`factLinearOrder`). -/
def sortedFacts (s : Finset Problem.Fact) : List Problem.Fact :=
  s.sort (· ≤ ·)

theorem sortedFacts_injective : Function.Injective sortedFacts := fun s t h => by
  rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset t (· ≤ ·)]
  exact congrArg List.toFinset h

/-- Encoding of a finite set of facts: the framed codes of its facts, in increasing order. -/
def encFactSet : Finset Problem.Fact ↪ List Bool :=
  ⟨fun s => encList encFact (sortedFacts s),
    fun _ _ h => sortedFacts_injective ((encList encFact).injective h)⟩

/-- An instance as the triple `(endo, (exo, fact))`. -/
def instToTriple (i : Problem.Instance) :
    Finset Problem.Fact × (Finset Problem.Fact × Problem.Fact) :=
  (i.endo, (i.exo, i.fact))

theorem instToTriple_injective : Function.Injective instToTriple := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [instToTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Encoding of an instance: `encPair encFactSet (encPair encFactSet encFact)` applied to
`(endo, (exo, fact))`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encFactSet (encPair encFactSet encFact) (instToTriple i),
    fun _ _ h => instToTriple_injective
      ((encPair encFactSet (encPair encFactSet encFact)).injective h)⟩

/-! ### Length bounds -/

theorem ratSize_le_length (r : ℚ) : Problem.ratSize r ≤ (encRat r).length := by
  rw [length_encRat]; unfold Problem.ratSize; omega

theorem length_le_ratSize (r : ℚ) : (encRat r).length ≤ 3 * Problem.ratSize r := by
  rw [length_encRat]; unfold Problem.ratSize; omega

theorem length_encFact (x : Problem.Fact) :
    (encFact x).length = match x with
      | .R a b => 2 * (encRat a).length + (encRat b).length + 2
      | .S b => (encRat b).length + 1 := by
  cases x with
  | R a b =>
    change (encSum (encPair encRat encRat) encRat (.inl (a, b))).length = _
    rw [length_encSum]
    simp only [Sum.elim_inl, length_encPair]
    omega
  | S b =>
    change (encSum (encPair encRat encRat) encRat (.inr b)).length = _
    rw [length_encSum]
    rfl

theorem factSize_le_length (x : Problem.Fact) : Problem.factSize x ≤ (encFact x).length := by
  rw [length_encFact]
  cases x with
  | R a b =>
    have := ratSize_le_length a; have := ratSize_le_length b
    simp only [Problem.factSize]; omega
  | S b =>
    have := ratSize_le_length b
    simp only [Problem.factSize]; omega

theorem length_le_factSize (x : Problem.Fact) : (encFact x).length ≤ 6 * Problem.factSize x := by
  rw [length_encFact]
  cases x with
  | R a b =>
    have := length_le_ratSize a; have := length_le_ratSize b
    simp only [Problem.factSize]; omega
  | S b =>
    have := length_le_ratSize b
    simp only [Problem.factSize]; omega

theorem length_encFactSet (s : Finset Problem.Fact) :
    (encFactSet s).length = ∑ x ∈ s, (2 * (encFact x).length + 1) := by
  change (encList encFact (sortedFacts s)).length = _
  have hnd : (sortedFacts s).Nodup := Finset.sort_nodup s (· ≤ ·)
  have hfs : (sortedFacts s).toFinset = s := Finset.sort_toFinset s (· ≤ ·)
  conv_rhs => rw [← hfs]
  rw [List.sum_toFinset _ hnd]
  change (List.flatMap (frame ∘ encFact) (sortedFacts s)).length = _
  rw [List.length_flatMap]
  simp only [Function.comp_apply, length_frame]

theorem sum_factSize_le (s : Finset Problem.Fact) :
    s.sum Problem.factSize ≤ (encFactSet s).length := by
  rw [length_encFactSet]
  refine Finset.sum_le_sum fun x _ => ?_
  have := factSize_le_length x
  omega

theorem length_encFactSet_le (s : Finset Problem.Fact) :
    (encFactSet s).length ≤ 13 * s.sum Problem.factSize := by
  rw [length_encFactSet, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := length_le_factSize x
  have h2 : 1 ≤ Problem.factSize x := by cases x <;> simp only [Problem.factSize] <;> omega
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encFactSet i.endo).length + 1 +
      (2 * (encFactSet i.exo).length + 1 + (encFact i.fact).length) := by
  change (encPair encFactSet (encPair encFactSet encFact) (instToTriple i)).length = _
  rw [length_encPair, length_encPair]
  rfl

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨28, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := length_encFactSet_le i.endo
  have h2 := length_encFactSet_le i.exo
  have h3 := length_le_factSize i.fact
  unfold Problem.size
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := sum_factSize_le i.endo
  have h2 := sum_factSize_le i.exo
  have h3 := factSize_le_length i.fact
  unfold Problem.size
  omega

end Spec

/-- Lemma 5.4: for each fixed aggregate query `q` (`Avg ∘ τ_ReLU ∘ Q_xyy`, or
`Qnt_q ∘ τ_{>0} ∘ Q_xyy` for a rational `0 < q < 1`), every function in `#P` is computable in
polynomial time with an oracle for the bits of `Problem.count q` (encoded by `Spec.enc`). -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
