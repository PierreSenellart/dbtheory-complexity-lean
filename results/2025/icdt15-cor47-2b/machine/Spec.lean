import Problem
import CslibFrontier.Computability.Complexity.Classes.DP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Corollary 4.7(2), second sentence, of "Query Repairs"

⪯^cod-generalization-verification with at most `b` input examples is in DP for every bound `b`,
and DP-hard for some bound `b`. Instances are encoded as bit strings by `Spec.enc`, built from the
library's binary natural-number encoding `encNat`, framed lists `encList` and framed pairs
`encPair`; a finite set is encoded as the list of the codes of its elements, sorted
lexicographically. See `Spec.NOTES.md`.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## The encoding -/

/-- A finite set, encoded as the framed list of the codes of its elements under `e`, in
increasing lexicographic order of the codes. -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h1 := (encList encBits).injective h
    have h2 : s.map e = t.map e := by
      have := congrArg List.toFinset h1
      simpa only [Finset.sort_toFinset] using this
    exact Finset.map_injective e h2⟩

/-- A fact or atom `(name, args)`: the binary name, framed, followed by the framed list of the
binary arguments. -/
def encFact : (ℕ × List ℕ) ↪ List Bool := encPair encNat (encList encNat)

/-- A database instance: the finite set of its facts. -/
def encDB : DB ↪ List Bool := encFinset encFact

/-- A data example `(I, a)`: the framed instance followed by the framed list of the binary
values of the tuple. -/
def encExample : DataExample ↪ List Bool := encPair encDB (encList encNat)

/-- A CQ: the framed list of its answer variables, framed, followed by the framed list of its
atoms. -/
def encCQ : CQ ↪ List Bool :=
  (⟨fun q => (q.head, q.body), fun q q' h => by
    cases q; cases q'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩ : CQ ↪ List ℕ × List Atom).trans (encPair (encList encNat) (encList encFact))

/-- A collection of labeled examples: the framed set of positive examples followed by the set of
negative examples. -/
def encExamples : Examples ↪ List Bool :=
  (⟨fun E => (E.pos, E.neg), fun E E' h => by
    cases E; cases E'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩ : Examples ↪ Finset DataExample × Finset DataExample).trans
    (encPair (encFinset encExample) (encFinset encExample))

/-- An input `(q, E, q')`: framed `q`, framed `E`, then `q'`. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨fun x => (x.q, x.E, x.q'), fun x x' h => by
    cases x; cases x'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩ : Problem.Instance ↪ CQ × Examples × CQ).trans
    (encPair encCQ (encPair encExamples encCQ))

/-! ## Lengths of encodings -/

theorem encCQ_apply (q : CQ) :
    encCQ q = encPair (encList encNat) (encList encFact) (q.head, q.body) := rfl

theorem encExamples_apply (E : Examples) :
    encExamples E = encPair (encFinset encExample) (encFinset encExample) (E.pos, E.neg) := rfl

theorem enc_apply (x : Problem.Instance) :
    enc x = encPair encCQ (encPair encExamples encCQ) (x.q, x.E, x.q') := rfl

theorem length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ a ∈ s, (2 * (e a).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList]
  have h : (((s.map e).sort (· ≤ ·)).map fun w => 2 * (encBits w).length + 1).sum =
      ∑ w ∈ s.map e, (2 * w.length + 1) := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (s.map e) (· ≤ ·), Multiset.map_coe,
      Multiset.sum_coe]
    rfl
  rw [h, Finset.sum_map]

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem encList_encNat_le (l : List ℕ) : (encList encNat l).length ≤ 2 * listSize l := by
  rw [length_encList]
  induction l with
  | nil => simp [listSize]
  | cons n l ih =>
    simp only [listSize, List.map_cons, List.sum_cons] at ih ⊢
    have : n.size ≤ bits n := le_max_left _ _
    rw [length_encNat]
    omega

theorem listSize_le_encList_encNat (l : List ℕ) : listSize l ≤ 2 * (encList encNat l).length := by
  rw [length_encList]
  induction l with
  | nil => simp [listSize]
  | cons n l ih =>
    simp only [listSize, List.map_cons, List.sum_cons] at ih ⊢
    have : bits n ≤ n.size + 1 := max_le (by omega) (by omega)
    rw [length_encNat]
    omega

theorem encFact_le (f : ℕ × List ℕ) : (encFact f).length ≤ 2 * factSize f := by
  have h1 := encList_encNat_le f.2
  have h2 : f.1.size ≤ bits f.1 := le_max_left _ _
  simp only [encFact, length_encPair, length_encNat, factSize]
  omega

theorem factSize_le_encFact (f : ℕ × List ℕ) : factSize f ≤ 2 * (encFact f).length := by
  have h1 := listSize_le_encList_encNat f.2
  have h2 : bits f.1 ≤ f.1.size + 1 := max_le (by omega) (by omega)
  simp only [encFact, length_encPair, length_encNat, factSize]
  omega

theorem encDB_le (I : DB) : (encDB I).length ≤ 5 * ∑ f ∈ I, factSize f := by
  rw [encDB, length_encFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have := encFact_le f
  have : 1 ≤ factSize f := by simp only [factSize]; omega
  omega

theorem sum_factSize_le_encDB (I : DB) : ∑ f ∈ I, factSize f ≤ (encDB I).length := by
  rw [encDB, length_encFinset]
  refine Finset.sum_le_sum fun f _ => ?_
  have := factSize_le_encFact f
  omega

theorem encExample_le (e : DataExample) : (encExample e).length ≤ 10 * exampleSize e := by
  have h1 := encDB_le e.1
  have h2 := encList_encNat_le e.2
  simp only [encExample, length_encPair, exampleSize]
  omega

theorem exampleSize_le_encExample (e : DataExample) :
    exampleSize e ≤ 2 * (encExample e).length := by
  have h1 := sum_factSize_le_encDB e.1
  have h2 := listSize_le_encList_encNat e.2
  simp only [encExample, length_encPair, exampleSize]
  omega

theorem encExamples_le (s : Finset DataExample) :
    (encFinset encExample s).length ≤ 21 * ∑ e ∈ s, exampleSize e := by
  rw [length_encFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have := encExample_le e
  have : 1 ≤ exampleSize e := by simp only [exampleSize]; omega
  omega

theorem sum_exampleSize_le (s : Finset DataExample) :
    ∑ e ∈ s, exampleSize e ≤ (encFinset encExample s).length := by
  rw [length_encFinset]
  refine Finset.sum_le_sum fun e _ => ?_
  have := exampleSize_le_encExample e
  omega

theorem encBody_le (l : List Atom) :
    (encList encFact l).length ≤ 5 * (l.map factSize).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := encFact_le a
    have : 1 ≤ factSize a := by simp only [factSize]; omega
    omega

theorem body_le_encBody (l : List Atom) :
    (l.map factSize).sum ≤ (encList encFact l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := factSize_le_encFact a
    omega

theorem encCQ_le (q : CQ) : (encCQ q).length ≤ 5 * cqSize q := by
  have h1 := encList_encNat_le q.head
  have h2 := encBody_le q.body
  simp only [encCQ_apply, length_encPair, cqSize]
  omega

theorem cqSize_le_encCQ (q : CQ) : cqSize q ≤ 2 * (encCQ q).length := by
  have h1 := listSize_le_encList_encNat q.head
  have h2 := body_le_encBody q.body
  simp only [encCQ_apply, length_encPair, cqSize]
  omega

theorem length_enc (x : Problem.Instance) :
    (enc x).length = 2 * (encCQ x.q).length + 1 +
      (2 * (2 * (encFinset encExample x.E.pos).length + 1 +
        (encFinset encExample x.E.neg).length) + 1 + (encCQ x.q').length) := by
  simp only [enc_apply, encExamples_apply, length_encPair]

/-! ## Polynomial equivalence of the encoding length and the size -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨100, 1, fun x => ?_⟩
  have h1 := encCQ_le x.q
  have h2 := encCQ_le x.q'
  have h3 := encExamples_le x.E.pos
  have h4 := encExamples_le x.E.neg
  rw [length_enc, pow_one]
  simp only [Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun x => ?_⟩
  have h1 := cqSize_le_encCQ x.q
  have h2 := cqSize_le_encCQ x.q'
  have h3 := sum_exampleSize_le x.E.pos
  have h4 := sum_exampleSize_le x.E.neg
  rw [length_enc, pow_one]
  simp only [Problem.size]
  omega

end Spec

open Cslib.Complexity in
/-- Corollary 4.7(2), second sentence: for every bound `b` on the number of input examples,
⪯^cod-generalization-verification with at most `b` examples is in DP, and for some bound `b`
it is DP-hard, under polynomial-time many-one reductions, with instances encoded by
`Spec.enc`. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ DP Spec.enc) ∧
  (∃ q, DPHard Spec.enc {i | Problem.IsYes q i})
