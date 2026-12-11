import Problem
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Theorem 5.15(2), second sentence

Encoding of the instances of `Problem` as bit strings, built from the library encodings
`Turing.MultiTapeTM.encNat` (binary, least significant bit first), `Turing.MultiTapeTM.encList`
(concatenation of framed elements) and `Turing.MultiTapeTM.encPair` (framed first component
followed by the second component). A finite set is encoded as the list of the encodings of its
elements, sorted lexicographically (`Spec.encFinset`). The encoded length and `Problem.size`
are linearly related (`Spec.enc_length_le`, `Spec.size_le_enc`).

`MainStatement`: for every bound `b` on the number of examples, ⪯^edit-dist-repair-existence
restricted to inputs with at most `b` examples is in coNP, and for some bound it is coNP-hard
under polynomial-time many-one reductions.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## The encoding -/

/-- A finite set encoded as the list of the encodings of its elements, in increasing
lexicographic order of these bit strings (`false < true`, a proper prefix before its
extensions), each element framed (`encList encBits`). -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits ((s.map e).sort (· ≤ ·)), fun s t h => by
    have h1 := (encList encBits).injective h
    have h2 : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), h1, Finset.sort_toFinset]
    exact Finset.map_injective e h2⟩

/-- An atom / fact as the pair (relation symbol, argument list). -/
def atomEquiv : Atom ≃ ℕ × List ℕ :=
  ⟨fun a => (a.rel, a.args), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- A CQ as the pair (answer variables, body atoms). -/
def cqEquiv : CQ ≃ List ℕ × List Atom :=
  ⟨fun q => (q.head, q.body), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- A data example as the pair (set of facts, distinguished tuple). -/
def exampleEquiv : DataExample ≃ Finset Atom × List ℕ :=
  ⟨fun e => (e.facts, e.tuple), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- An instance as the triple (query, positive examples, negative examples). -/
def instanceEquiv : Instance ≃ CQ × Finset DataExample × Finset DataExample :=
  ⟨fun x => (x.query, x.pos, x.neg), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Encoding of an atom / fact `R(u₁, …, uₙ)`: the framed binary encoding of `R` followed by
the list of the framed binary encodings of `u₁, …, uₙ`. -/
def encAtom : Atom ↪ List Bool :=
  atomEquiv.toEmbedding.trans (encPair encNat (encList encNat))

/-- Encoding of a CQ: the framed list of answer variables followed by the list of framed
body atoms (in the order of the body). -/
def encCQ : CQ ↪ List Bool :=
  cqEquiv.toEmbedding.trans (encPair (encList encNat) (encList encAtom))

/-- Encoding of a data example: the framed encoding of its set of facts (`encFinset`)
followed by the list of the values of its tuple. -/
def encExample : DataExample ↪ List Bool :=
  exampleEquiv.toEmbedding.trans (encPair (encFinset encAtom) (encList encNat))

/-- Encoding of an instance `(q, E⁺, E⁻)`: the framed encoding of `q`, then the framed
encoding of the set `E⁺`, then the encoding of the set `E⁻` (each set by `encFinset`). -/
def enc : Instance ↪ List Bool :=
  instanceEquiv.toEmbedding.trans
    (encPair encCQ (encPair (encFinset encExample) (encFinset encExample)))

/-! ## Lengths -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 1).sum := by
  simp [encList, List.length_flatMap, Function.comp_def]

lemma length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = ∑ x ∈ s, (2 * (e x).length + 1) := by
  change (encList encBits ((s.map e).sort (· ≤ ·))).length = _
  rw [length_encList]
  simp only [encBits_apply]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, Finset.sum_map]

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

lemma length_encAtom (a : Atom) :
    (encAtom a).length = 2 * (encNat a.rel).length + 1 + (encList encNat a.args).length := by
  simp [encAtom, atomEquiv]

lemma length_encCQ (q : CQ) :
    (encCQ q).length = 2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
  simp [encCQ, cqEquiv]

lemma length_encExample (e : DataExample) :
    (encExample e).length =
      2 * (encFinset encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp [encExample, exampleEquiv]

lemma length_enc (x : Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encFinset encExample x.pos).length + 1 + (encFinset encExample x.neg).length) := by
  simp [enc, instanceEquiv]

/-! ## Linear bounds, layer by layer -/

lemma nat_le (n : ℕ) : 2 * (encNat n).length + 1 ≤ 2 * (numBits n + 1) := by
  rw [length_encNat, numBits]; omega

lemma nat_ge (n : ℕ) : numBits n + 1 ≤ 2 * (2 * (encNat n).length + 1) := by
  rw [length_encNat, numBits]; omega

lemma list_le (l : List ℕ) : (encList encNat l).length ≤ 2 * listSize l := by
  rw [length_encList, listSize, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun n _ => nat_le n

lemma list_ge (l : List ℕ) : listSize l ≤ 2 * (encList encNat l).length := by
  rw [length_encList, listSize, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun n _ => nat_ge n

lemma atomSize_pos (a : Atom) : 1 ≤ atomSize a := by
  unfold atomSize; omega

lemma atom_le (a : Atom) : 2 * (encAtom a).length + 1 ≤ 5 * atomSize a := by
  have h1 := nat_le a.rel
  have h2 := list_le a.args
  rw [length_encAtom]; unfold atomSize; omega

lemma atom_ge (a : Atom) : atomSize a ≤ 2 * (encAtom a).length + 1 := by
  have h1 := nat_ge a.rel
  have h2 := list_ge a.args
  rw [length_encAtom]; unfold atomSize; omega

lemma cq_le (q : CQ) : (encCQ q).length ≤ 5 * cqSize q := by
  have h1 := list_le q.head
  have h2 : (encList encAtom q.body).length ≤ 5 * (q.body.map atomSize).sum := by
    rw [length_encList, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun a _ => atom_le a
  rw [length_encCQ]; unfold cqSize; omega

lemma cq_ge (q : CQ) : cqSize q ≤ (encCQ q).length := by
  have h1 := list_ge q.head
  have h2 : (q.body.map atomSize).sum ≤ (encList encAtom q.body).length := by
    rw [length_encList]
    exact List.sum_le_sum fun a _ => atom_ge a
  rw [length_encCQ]; unfold cqSize; omega

lemma exampleSize_pos (e : DataExample) : 1 ≤ exampleSize e := by
  unfold exampleSize; omega

lemma example_le (e : DataExample) : 2 * (encExample e).length + 1 ≤ 21 * exampleSize e := by
  have h1 := list_le e.tuple
  have h2 : (encFinset encAtom e.facts).length ≤ 5 * ∑ a ∈ e.facts, atomSize a := by
    rw [length_encFinset, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => atom_le a
  rw [length_encExample]; unfold exampleSize; omega

lemma example_ge (e : DataExample) : exampleSize e ≤ 2 * (encExample e).length + 1 := by
  have h1 := list_ge e.tuple
  have h2 : ∑ a ∈ e.facts, atomSize a ≤ (encFinset encAtom e.facts).length := by
    rw [length_encFinset]
    exact Finset.sum_le_sum fun a _ => atom_ge a
  rw [length_encExample]; unfold exampleSize; omega

lemma examples_le (s : Finset DataExample) :
    (encFinset encExample s).length ≤ 21 * ∑ e ∈ s, exampleSize e := by
  rw [length_encFinset, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => example_le e

lemma examples_ge (s : Finset DataExample) :
    ∑ e ∈ s, exampleSize e ≤ (encFinset encExample s).length := by
  rw [length_encFinset]
  exact Finset.sum_le_sum fun e _ => example_ge e

lemma cqSize_pos (q : CQ) : 1 ≤ cqSize q := by
  unfold cqSize; omega

lemma enc_le (x : Instance) : (enc x).length ≤ 52 * size x := by
  have h1 := cq_le x.query
  have h2 := examples_le x.pos
  have h3 := examples_le x.neg
  have h4 := cqSize_pos x.query
  rw [length_enc]; unfold size; omega

lemma enc_ge (x : Instance) : size x ≤ (enc x).length := by
  have h1 := cq_ge x.query
  have h2 := examples_ge x.pos
  have h3 := examples_ge x.neg
  rw [length_enc]; unfold size; omega

/-! ## Polynomial relation between encoded length and size -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨52, 1, fun i => by have := enc_le i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := enc_ge i; rw [pow_one]; omega⟩

end Spec

/- Theorem 5.15(2), second sentence: for every bound `b` on the number of examples,
⪯^edit-dist-repair-existence restricted to inputs with at most `b` examples is in coNP, and
for some bound `b` it is coNP-hard under polynomial-time many-one reductions, with respect to
the encoding `Spec.enc` of instances. -/
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ coNP Spec.enc) ∧
  (∃ q, coNPHard Spec.enc {i | Problem.IsYes q i})
