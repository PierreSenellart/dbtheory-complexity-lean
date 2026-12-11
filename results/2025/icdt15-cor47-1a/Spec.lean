import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# `⪯^cod`-generalization-existence on finite structures

An annotated CQ `(q, E)` (`Problem.Instance`) is represented by a finite structure over the
relational vocabulary `Language.codGen`. The universe has four kinds of elements:

* **points** (`pt`), linearly ordered by `lt`: a ruler `0 < 1 < … < M - 1`. Points serve as
  bit positions of numbers and as positions in lists;
* **blocks**: the query `q` (`qry`), viewed as the pair (body, head), and the data examples
  of `E⁺` (`pex`) and of `E⁻` (`nex`), viewed as the pair (facts, tuple);
* **atoms**: one element per entry of the body of `q` or of the list of facts of an example,
  linked to its block by `inb`;
* **entries**: one element per entry of an argument list of an atom (`arg`) or of the
  head / tuple of a block (`tup`), with its position in that list given by `idx`.

Every number (relation symbol of an atom, query variable, database value) is written in
binary along the ruler: `bit o p` says that bit number `rank p` of the number carried by `o`
is `1`, where `rank p` is the number of points below `p`.

`Spec.problem` holds on a structure when it represents (`Spec.Represents`) a yes-instance
(`Problem.IsYes`); `Spec.wfSentence` is the first-order condition under which a structure
represents an instance at all (`Spec.decoding`).
-/

namespace FirstOrder.Language

/-- The relational vocabulary of annotated conjunctive queries `(q, E)`. -/
fo_language codGen with cg where
  /-- `pt p`: `p` is a point of the ruler. -/
  pt : 1
  /-- `lt p p'`: the point `p` is before the point `p'`. -/
  lt : 2
  /-- `qry b`: `b` is the block of the query `q` (body and head). -/
  qry : 1
  /-- `pex b`: `b` is the block of a positive example (facts and tuple). -/
  pex : 1
  /-- `nex b`: `b` is the block of a negative example (facts and tuple). -/
  nex : 1
  /-- `inb a b`: `a` is an atom of the body of the query block `b`, or a fact of the
  example block `b`. -/
  inb : 2
  /-- `arg o a`: `o` is an entry of the argument list of the atom `a`. -/
  arg : 2
  /-- `tup o b`: `o` is an entry of the head of the query block `b`, or of the tuple of the
  example block `b`. -/
  tup : 2
  /-- `idx o p`: the entry `o` is at position `rank p` of its list. -/
  idx : 2
  /-- `bit o p`: bit number `rank p` of the number carried by `o` is `1`; an atom carries
  its relation symbol, an entry its variable or value. -/
  bit : 2

end FirstOrder.Language

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary. -/
abbrev L : FirstOrder.Language := FirstOrder.Language.codGen

/-! ### Reading a structure -/

section Reading

variable {A : Type} [L.Structure A]

/-- `p` is a point of the ruler. -/
def Pt (p : A) : Prop := RelMap cgPt ![p]

/-- The point `p` is before the point `p'`. -/
def Lt (p p' : A) : Prop := RelMap cgLt ![p, p']

/-- `b` is the query block. -/
def Qry (b : A) : Prop := RelMap cgQry ![b]

/-- `b` is a positive example block. -/
def Pex (b : A) : Prop := RelMap cgPex ![b]

/-- `b` is a negative example block. -/
def Nex (b : A) : Prop := RelMap cgNex ![b]

/-- `a` is an atom (or fact) of the block `b`. -/
def Inb (a b : A) : Prop := RelMap cgInb ![a, b]

/-- `o` is at the list position given by the point `p`. -/
def Idx (o p : A) : Prop := RelMap cgIdx ![o, p]

/-- Bit `p` of the number carried by `o` is set. -/
def Bit (o p : A) : Prop := RelMap cgBit ![o, p]

/-- The rank of a point: the number of points before it. -/
noncomputable def rank (p : A) : ℕ := Nat.card {q : A // Pt q ∧ Lt q p}

/-- `o` carries the number `n`: the set bits of `n` are exactly the ranks of the points `p`
with `bit o p`. -/
def HasVal (o : A) (n : ℕ) : Prop :=
  ∀ i : ℕ, n.testBit i = true ↔ ∃ p : A, Pt p ∧ rank p = i ∧ Bit o p

/-- The entry `o` is at position `i` of its list. -/
def AtPos (o : A) (i : ℕ) : Prop := ∃ p : A, Pt p ∧ Idx o p ∧ rank p = i

/-- The list of numbers carried by the entries `o` with `r o a` (for `r` one of `arg`, `tup`)
is `l`: position `i` of `l` holds `v` exactly when some such entry is at position `i` and
carries `v`. -/
def ListIs (r : L.Relations 2) (a : A) (l : List ℕ) : Prop :=
  ∀ (i v : ℕ), l[i]? = some v ↔ ∃ o : A, RelMap r ![o, a] ∧ AtPos o i ∧ HasVal o v

/-- The element `a` represents the atom (or fact) `α`: it carries the relation symbol `α.1`
and its arguments are `α.2`. -/
def AtomIs (a : A) (α : Problem.Atom) : Prop := HasVal a α.1 ∧ ListIs cgArg a α.2

/-- The block `b` represents the data example `e` (for the query block, `e` is the pair
(body, head)): its atoms represent exactly the facts of `e`, and its tuple is the tuple of
`e`. -/
def BlockIs (b : A) (e : Problem.DataExample) : Prop :=
  (∀ α : Problem.Atom, α ∈ e.facts ↔ ∃ a : A, Inb a b ∧ AtomIs a α) ∧ ListIs cgTup b e.tuple

/-- The blocks satisfying `K` represent exactly the data examples of the list `l`. -/
def ExamplesAre (K : A → Prop) (l : List Problem.DataExample) : Prop :=
  (∀ e ∈ l, ∃ b : A, K b ∧ BlockIs b e) ∧ ∀ b : A, K b → ∃ e ∈ l, BlockIs b e

/-- The structure `A` represents the annotated CQ `x`: it has exactly one query block, which
represents `q`, and its positive (resp. negative) example blocks represent exactly the
examples of `E⁺` (resp. `E⁻`). -/
def Represents (A : Type) [L.Structure A] (x : Problem.Instance) : Prop :=
  (∃ b : A, Qry b ∧ (∀ b' : A, Qry b' → b' = b) ∧ BlockIs b ⟨x.query.body, x.query.head⟩) ∧
    ExamplesAre (Pex (A := A)) x.pos ∧ ExamplesAre (Nex (A := A)) x.neg

end Reading

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (φ : A ≃[L] B)
include φ

private theorem exists_iso {P : B → Prop} : (∃ b, P b) ↔ ∃ a, P (φ a) :=
  ⟨fun ⟨b, h⟩ => ⟨φ.symm b, by simpa using h⟩, fun ⟨a, h⟩ => ⟨φ a, h⟩⟩

private theorem forall_iso {P : B → Prop} : (∀ b, P b) ↔ ∀ a, P (φ a) :=
  ⟨fun h a => h _, fun h b => by simpa using h (φ.symm b)⟩

private theorem rel1_iso (r : L.Relations 1) (a : A) : RelMap r ![φ a] ↔ RelMap r ![a] :=
  (relMap_equiv₁ φ r a).symm

private theorem rel2_iso (r : L.Relations 2) (a a' : A) :
    RelMap r ![φ a, φ a'] ↔ RelMap r ![a, a'] :=
  (relMap_equiv₂ φ r a a').symm

private theorem rank_iso (p : A) : rank (φ p) = rank p := by
  unfold rank
  refine (Nat.card_congr (φ.toEquiv.subtypeEquiv fun q => ?_)).symm
  change _ ↔ RelMap cgPt ![φ q] ∧ RelMap cgLt ![φ q, φ p]
  rw [rel1_iso φ, rel2_iso φ]
  rfl

private theorem hasVal_iso (o : A) (n : ℕ) : HasVal (φ o) n ↔ HasVal o n := by
  unfold HasVal
  refine forall_congr' fun i => iff_congr Iff.rfl ?_
  rw [exists_iso φ]
  refine exists_congr fun p => ?_
  unfold Pt Bit
  rw [rel1_iso φ, rel2_iso φ, rank_iso φ]

private theorem atPos_iso (o : A) (i : ℕ) : AtPos (φ o) i ↔ AtPos o i := by
  unfold AtPos
  rw [exists_iso φ]
  refine exists_congr fun p => ?_
  unfold Pt Idx
  rw [rel1_iso φ, rel2_iso φ, rank_iso φ]

private theorem listIs_iso (r : L.Relations 2) (a : A) (l : List ℕ) :
    ListIs r (φ a) l ↔ ListIs r a l := by
  unfold ListIs
  refine forall_congr' fun i => forall_congr' fun v => iff_congr Iff.rfl ?_
  rw [exists_iso φ]
  refine exists_congr fun o => ?_
  rw [rel2_iso φ, atPos_iso φ, hasVal_iso φ]

private theorem atomIs_iso (a : A) (α : Problem.Atom) : AtomIs (φ a) α ↔ AtomIs a α := by
  unfold AtomIs
  rw [hasVal_iso φ, listIs_iso φ]

private theorem blockIs_iso (b : A) (e : Problem.DataExample) :
    BlockIs (φ b) e ↔ BlockIs b e := by
  unfold BlockIs
  refine and_congr (forall_congr' fun α => iff_congr Iff.rfl ?_) (listIs_iso φ _ _ _)
  rw [exists_iso φ]
  refine exists_congr fun a => ?_
  unfold Inb
  rw [rel2_iso φ, atomIs_iso φ]

private theorem examplesAre_iso (r : L.Relations 1) (l : List Problem.DataExample) :
    ExamplesAre (fun b : B => RelMap r ![b]) l ↔ ExamplesAre (fun a : A => RelMap r ![a]) l := by
  unfold ExamplesAre
  refine and_congr (forall_congr' fun e => forall_congr' fun _ => ?_) ?_
  · rw [exists_iso φ]
    refine exists_congr fun b => ?_
    dsimp only
    rw [rel1_iso φ, blockIs_iso φ]
  · rw [forall_iso φ]
    refine forall_congr' fun b => ?_
    dsimp only
    rw [rel1_iso φ]
    refine imp_congr Iff.rfl (exists_congr fun e => and_congr Iff.rfl ?_)
    rw [blockIs_iso φ]

private theorem represents_iso (x : Problem.Instance) : Represents B x ↔ Represents A x := by
  unfold Represents
  refine and_congr ?_ (and_congr (examplesAre_iso φ cgPex _) (examplesAre_iso φ cgNex _))
  rw [exists_iso φ]
  refine exists_congr fun b => ?_
  unfold Qry
  rw [rel1_iso φ, forall_iso φ, blockIs_iso φ]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun b' => ?_) Iff.rfl)
  rw [rel1_iso φ]
  exact imp_congr Iff.rfl φ.injective.eq_iff

end Iso

/-! ### Two instances represented by one structure have the same answer -/

section Same

open Problem

/-- Two data examples with the same facts (as a set) and the same tuple. -/
def SameEx (e e' : DataExample) : Prop :=
  (∀ α : Atom, α ∈ e.facts ↔ α ∈ e'.facts) ∧ e.tuple = e'.tuple

/-- Two lists of data examples that agree up to `SameEx`, as sets. -/
def Corr (l l' : List DataExample) : Prop :=
  (∀ e ∈ l, ∃ e' ∈ l', SameEx e e') ∧ ∀ e' ∈ l', ∃ e ∈ l, SameEx e e'

/-- Two annotated CQs that agree up to the order and multiplicity of atoms, facts and
examples. -/
def SameInst (x y : Instance) : Prop :=
  x.query.head = y.query.head ∧ (∀ α : Atom, α ∈ x.query.body ↔ α ∈ y.query.body) ∧
    Corr x.pos y.pos ∧ Corr x.neg y.neg

variable {A : Type} [L.Structure A]

private theorem hasVal_unique {o : A} {n m : ℕ} (h1 : HasVal o n) (h2 : HasVal o m) :
    n = m :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((h1 i).trans (h2 i).symm)

private theorem listIs_unique {r : L.Relations 2} {a : A} {l l' : List ℕ} (h1 : ListIs r a l)
    (h2 : ListIs r a l') : l = l' := by
  refine List.ext_getElem? fun i => ?_
  cases h : l[i]? with
  | none =>
    cases h' : l'[i]? with
    | none => rfl
    | some v =>
      have := (h1 i v).mpr ((h2 i v).mp h')
      rw [h] at this
      exact absurd this (by simp)
  | some v => exact ((h2 i v).mpr ((h1 i v).mp h)).symm

private theorem atomIs_unique {a : A} {α β : Atom} (h1 : AtomIs a α) (h2 : AtomIs a β) :
    α = β :=
  Prod.ext (hasVal_unique h1.1 h2.1) (listIs_unique h1.2 h2.2)

private theorem blockIs_same {b : A} {e e' : DataExample} (h1 : BlockIs b e)
    (h2 : BlockIs b e') : SameEx e e' :=
  ⟨fun α => (h1.1 α).trans (h2.1 α).symm, listIs_unique h1.2 h2.2⟩

private theorem examplesAre_corr {K : A → Prop} {l l' : List DataExample}
    (h1 : ExamplesAre K l) (h2 : ExamplesAre K l') : Corr l l' := by
  constructor
  · intro e he
    obtain ⟨b, hb, hbe⟩ := h1.1 e he
    obtain ⟨e', he', hbe'⟩ := h2.2 b hb
    exact ⟨e', he', blockIs_same hbe hbe'⟩
  · intro e' he'
    obtain ⟨b, hb, hbe'⟩ := h2.1 e' he'
    obtain ⟨e, he, hbe⟩ := h1.2 b hb
    exact ⟨e, he, blockIs_same hbe hbe'⟩

private theorem represents_same {x y : Instance} (hx : Represents A x) (hy : Represents A y) :
    SameInst x y := by
  obtain ⟨⟨b, hb, hbu, hbx⟩, hpx, hnx⟩ := hx
  obtain ⟨⟨b', hb', -, hby⟩, hpy, hny⟩ := hy
  rw [hbu b' hb'] at hby
  have h := blockIs_same hbx hby
  exact ⟨h.2, h.1, examplesAre_corr hpx hpy, examplesAre_corr hnx hny⟩

private theorem SameEx.symm {e e' : DataExample} (h : SameEx e e') : SameEx e' e :=
  ⟨fun α => (h.1 α).symm, h.2.symm⟩

private theorem Corr.symm {l l' : List DataExample} (h : Corr l l') : Corr l' l :=
  ⟨fun e he => let ⟨e', he', hs⟩ := h.2 e he; ⟨e', he', hs.symm⟩,
    fun e he => let ⟨e', he', hs⟩ := h.1 e he; ⟨e', he', hs.symm⟩⟩

private theorem SameInst.symm {x y : Instance} (h : SameInst x y) : SameInst y x :=
  ⟨h.1.symm, fun α => (h.2.1 α).symm, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem answers_congr {q q' : CQ} {e e' : DataExample}
    (hb : ∀ α : Atom, α ∈ q.body ↔ α ∈ q'.body) (hh : q.head = q'.head)
    (he : SameEx e e') : Answers q e ↔ Answers q' e' := by
  unfold Answers
  refine exists_congr fun h => and_congr ⟨fun H α hα => ?_, fun H α hα => ?_⟩ ?_
  · exact (he.1 _).mp (H α ((hb α).mpr hα))
  · exact (he.1 _).mpr (H α ((hb α).mp hα))
  · rw [hh, he.2]

private theorem corr_forall {l l' : List DataExample} (h : Corr l l') {P : DataExample → Prop}
    (hP : ∀ e e', SameEx e e' → (P e ↔ P e')) : (∀ e ∈ l, P e) ↔ ∀ e ∈ l', P e := by
  constructor
  · intro H e' he'
    obtain ⟨e, he, hs⟩ := h.2 e' he'
    exact (hP e e' hs).mp (H e he)
  · intro H e he
    obtain ⟨e', he', hs⟩ := h.1 e he
    exact (hP e e' hs).mpr (H e' he')

private theorem corr_exists {l l' : List DataExample} (h : Corr l l') {P : DataExample → Prop}
    (hP : ∀ e e', SameEx e e' → (P e ↔ P e')) : (∃ e ∈ l, P e) ↔ ∃ e ∈ l', P e := by
  constructor
  · rintro ⟨e, he, hPe⟩
    obtain ⟨e', he', hs⟩ := h.1 e he
    exact ⟨e', he', (hP e e' hs).mp hPe⟩
  · rintro ⟨e', he', hPe⟩
    obtain ⟨e, he, hs⟩ := h.2 e' he'
    exact ⟨e, he, (hP e e' hs).mpr hPe⟩

private theorem mem_allAtoms (x : Instance) (α : Atom) :
    α ∈ x.allAtoms ↔ α ∈ x.query.body ∨ (∃ e ∈ x.pos, α ∈ e.facts) ∨
      ∃ e ∈ x.neg, α ∈ e.facts := by
  simp [Instance.allAtoms, List.mem_flatMap]

variable {x y : Instance} (h : SameInst x y)
include h

private theorem allAtoms_congr (α : Atom) : α ∈ x.allAtoms ↔ α ∈ y.allAtoms := by
  rw [mem_allAtoms, mem_allAtoms, h.2.1 α,
    corr_exists h.2.2.1 (P := fun e => α ∈ e.facts) fun e e' hs => hs.1 α,
    corr_exists h.2.2.2 (P := fun e => α ∈ e.facts) fun e e' hs => hs.1 α]

private theorem atomOverSchema_congr (α : Atom) : x.AtomOverSchema α ↔ y.AtomOverSchema α := by
  unfold Instance.AtomOverSchema
  exact exists_congr fun β => and_congr (allAtoms_congr h β) Iff.rfl

private theorem exampleOverSchema_congr (e : DataExample) :
    x.ExampleOverSchema e ↔ y.ExampleOverSchema e := by
  unfold Instance.ExampleOverSchema
  exact forall_congr' fun α => imp_congr Iff.rfl (atomOverSchema_congr h α)

private theorem isCandidate_congr (q : CQ) : x.IsCandidate q ↔ y.IsCandidate q := by
  unfold Instance.IsCandidate
  rw [h.1]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun α => imp_congr Iff.rfl (atomOverSchema_congr h α)))

private theorem denot_congr (q : CQ) : x.denot q = y.denot q :=
  Set.ext fun e => and_congr (exampleOverSchema_congr h e) Iff.rfl

private theorem denot_query_congr : x.denot x.query = y.denot y.query :=
  Set.ext fun e => and_congr (exampleOverSchema_congr h e)
    (answers_congr h.2.1 h.1 ⟨fun _ => Iff.rfl, rfl⟩)

private theorem fits_congr (q : CQ) : Fits q x.pos x.neg ↔ Fits q y.pos y.neg := by
  unfold Fits
  exact and_congr
    (corr_forall h.2.2.1 fun e e' hs => answers_congr (fun _ => Iff.rfl) rfl hs)
    (corr_forall h.2.2.2 fun e e' hs => not_congr (answers_congr (fun _ => Iff.rfl) rfl hs))

private theorem genCond_congr (q : CQ) : x.GenCond q ↔ y.GenCond q := by
  unfold Instance.GenCond Instance.Contained
  rw [isCandidate_congr h, fits_congr h, denot_query_congr h, denot_congr h]

private theorem codLt_congr (q q' : CQ) : x.CodLt q q' ↔ y.CodLt q q' := by
  unfold Instance.CodLt Instance.CodLe
  rw [denot_query_congr h, denot_congr h, denot_congr h]

private theorem wellFormed_congr : x.WellFormed ↔ y.WellFormed := by
  unfold Instance.WellFormed CQ.Safe Instance.ConsistentArities
  rw [h.1]
  refine and_congr (forall_congr' fun v => imp_congr Iff.rfl
      (exists_congr fun α => and_congr (h.2.1 α) Iff.rfl)) (and_congr ?_ (and_congr ?_ ?_))
  · exact forall_congr' fun α => imp_congr (allAtoms_congr h α)
      (forall_congr' fun β => imp_congr (allAtoms_congr h β) Iff.rfl)
  · exact corr_forall h.2.2.1 fun e e' hs => by rw [hs.2]
  · exact corr_forall h.2.2.2 fun e e' hs => by rw [hs.2]

private theorem isYes_congr : IsYes x ↔ IsYes y := by
  unfold IsYes Instance.IsCodGeneralization
  rw [wellFormed_congr h]
  refine and_congr Iff.rfl (exists_congr fun q => and_congr (genCond_congr h q) ?_)
  exact not_congr (exists_congr fun q' => and_congr (genCond_congr h q') (codLt_congr h q' q))

end Same

/-- `⪯^cod`-generalization-existence on finite structures: the structure represents an
annotated CQ `(q, E)` for which a `⪯^cod`-generalization exists. -/
def problem : DecisionProblem L where
  Holds := fun A _ => ∃ x : Problem.Instance, Represents A x ∧ Problem.IsYes x
  iso_invariant := fun φ => exists_congr fun x => and_congr (represents_iso φ x).symm Iff.rfl

/-! ### The encoding -/

section Encoding

open Problem

/-- The blocks of an instance: first the query, as the pair (body, head), then the examples
of `E⁺`, then those of `E⁻`. -/
def blocks (x : Instance) : List DataExample :=
  ⟨x.query.body, x.query.head⟩ :: (x.pos ++ x.neg)

/-- The block with index `b`. -/
def blk (x : Instance) (b : Fin (blocks x).length) : DataExample := (blocks x)[b.1]

/-- Atom indices: a block and a position in its list of atoms (facts). -/
abbrev AtomIx (x : Instance) : Type := Σ b : Fin (blocks x).length, Fin (blk x b).facts.length

/-- The atom (fact) with index `a`. -/
def atomOf (x : Instance) (a : AtomIx x) : Atom := (blk x a.1).facts[a.2.1]

/-- Argument indices: an atom index and a position in the argument list of that atom. -/
abbrev ArgIx (x : Instance) : Type := Σ a : AtomIx x, Fin (atomOf x a).2.length

/-- Tuple indices: a block and a position in its head (query) or tuple (example). -/
abbrev TupIx (x : Instance) : Type := Σ b : Fin (blocks x).length, Fin (blk x b).tuple.length

/-- The universe encoding `x`: the points `0, …, size x - 1` of the ruler, the blocks, the
atoms, the argument entries and the tuple entries. -/
abbrev Univ (x : Instance) : Type :=
  Fin (Problem.size x) ⊕ Fin (blocks x).length ⊕ AtomIx x ⊕ ArgIx x ⊕ TupIx x

/-- The relations of the structure encoding `x`. Points are ordered as numbers; block `0` is
the query, blocks `1, …, |E⁺|` the positive examples and the remaining blocks the negative
examples; an entry at position `k` of its list is at the point `k`; bit `j` of a number is
read off with `Nat.testBit`. -/
def relBool (x : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Univ x) → Bool
  | _, .pt, v => (v 0).isLeft
  | _, .lt, v =>
    match v 0, v 1 with
    | .inl i, .inl j => decide (i.1 < j.1)
    | _, _ => false
  | _, .qry, v =>
    match v 0 with
    | .inr (.inl b) => decide (b.1 = 0)
    | _ => false
  | _, .pex, v =>
    match v 0 with
    | .inr (.inl b) => decide (1 ≤ b.1 ∧ b.1 ≤ x.pos.length)
    | _ => false
  | _, .nex, v =>
    match v 0 with
    | .inr (.inl b) => decide (x.pos.length < b.1)
    | _ => false
  | _, .inb, v =>
    match v 0, v 1 with
    | .inr (.inr (.inl a)), .inr (.inl b) => decide (a.1 = b)
    | _, _ => false
  | _, .arg, v =>
    match v 0, v 1 with
    | .inr (.inr (.inr (.inl o))), .inr (.inr (.inl a)) => decide (o.1 = a)
    | _, _ => false
  | _, .tup, v =>
    match v 0, v 1 with
    | .inr (.inr (.inr (.inr o))), .inr (.inl b) => decide (o.1 = b)
    | _, _ => false
  | _, .idx, v =>
    match v 0, v 1 with
    | .inr (.inr (.inr (.inl o))), .inl i => decide (o.2.1 = i.1)
    | .inr (.inr (.inr (.inr o))), .inl i => decide (o.2.1 = i.1)
    | _, _ => false
  | _, .bit, v =>
    match v 0, v 1 with
    | .inr (.inr (.inl a)), .inl i => (atomOf x a).1.testBit i.1
    | .inr (.inr (.inr (.inl o))), .inl i => ((atomOf x o.1).2[o.2.1]).testBit i.1
    | .inr (.inr (.inr (.inr o))), .inl i => ((blk x o.1).tuple[o.2.1]).testBit i.1
    | _, _ => false

/-! #### Size bounds -/

private theorem length_lt_listSize (l : List ℕ) : l.length < listSize l := by
  induction l with
  | nil => simp [listSize]
  | cons n l ih =>
    simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem numSize_lt_listSize {l : List ℕ} {v : ℕ} (h : v ∈ l) :
    numSize v < listSize l := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n => numSize n + 1) h)
  simp only [listSize]
  omega

private theorem atomSize_lt_atomsSize {l : List Atom} {α : Atom} (h : α ∈ l) :
    atomSize α < atomsSize l := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := atomSize) h)
  simp only [atomsSize]
  omega

private theorem facts_count_lt (l : List Atom) :
    (l.map fun α => α.2.length).sum + l.length < atomsSize l := by
  induction l with
  | nil => simp [atomsSize]
  | cons α l ih =>
    have h1 := length_lt_listSize α.2
    have h2 : atomSize α = numSize α.1 + listSize α.2 + 1 := rfl
    simp only [atomsSize, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- The number of block, atom and entry elements contributed by a block. -/
def blockCount (e : DataExample) : ℕ :=
  1 + e.facts.length + (e.facts.map fun α => α.2.length).sum + e.tuple.length

private theorem blockCount_le (e : DataExample) : blockCount e ≤ exampleSize e := by
  have h1 := facts_count_lt e.facts
  have h2 := length_lt_listSize e.tuple
  simp only [blockCount, exampleSize]
  omega

private theorem blocks_sum (x : Instance) :
    ((blocks x).map exampleSize).sum + 2 = Problem.size x := by
  have hq : exampleSize ⟨x.query.body, x.query.head⟩ = cqSize x.query := by
    simp only [exampleSize, cqSize]
    omega
  simp only [blocks, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hq,
    Problem.size]
  omega

private theorem exampleSize_le {x : Instance} {e : DataExample} (h : e ∈ blocks x) :
    exampleSize e ≤ Problem.size x := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := exampleSize) h)
  have := blocks_sum x
  omega

private theorem blk_mem (x : Instance) (b : Fin (blocks x).length) : blk x b ∈ blocks x :=
  List.getElem_mem _

private theorem lt_two_pow_of_numSize {n m : ℕ} (h : numSize n ≤ m) : n < 2 ^ m :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n) (Nat.pow_le_pow_right (by norm_num) h)

private theorem atomOf_mem (x : Instance) (a : AtomIx x) : atomOf x a ∈ (blk x a.1).facts :=
  List.getElem_mem _

private theorem atomSize_le (x : Instance) (a : AtomIx x) :
    atomSize (atomOf x a) < Problem.size x := by
  have h1 := atomSize_lt_atomsSize (atomOf_mem x a)
  have h2 := exampleSize_le (blk_mem x a.1)
  simp only [exampleSize] at h2
  omega

private theorem sym_lt (x : Instance) (a : AtomIx x) :
    (atomOf x a).1 < 2 ^ Problem.size x := by
  have := atomSize_le x a
  refine lt_two_pow_of_numSize ?_
  simp only [atomSize] at this
  omega

private theorem argLen_lt (x : Instance) (a : AtomIx x) :
    (atomOf x a).2.length < Problem.size x := by
  have := atomSize_le x a
  have := length_lt_listSize (atomOf x a).2
  simp only [atomSize] at *
  omega

private theorem arg_lt (x : Instance) (o : ArgIx x) :
    (atomOf x o.1).2[o.2.1] < 2 ^ Problem.size x := by
  have := atomSize_le x o.1
  have := numSize_lt_listSize (List.getElem_mem o.2.2 : (atomOf x o.1).2[o.2.1] ∈ _)
  refine lt_two_pow_of_numSize ?_
  simp only [atomSize] at *
  omega

private theorem tupLen_lt (x : Instance) (b : Fin (blocks x).length) :
    (blk x b).tuple.length < Problem.size x := by
  have h1 := exampleSize_le (blk_mem x b)
  have h2 := length_lt_listSize (blk x b).tuple
  simp only [exampleSize] at h1
  omega

private theorem tup_lt (x : Instance) (o : TupIx x) :
    (blk x o.1).tuple[o.2.1] < 2 ^ Problem.size x := by
  have h1 := exampleSize_le (blk_mem x o.1)
  have h2 := numSize_lt_listSize (List.getElem_mem o.2.2 : (blk x o.1).tuple[o.2.1] ∈ _)
  refine lt_two_pow_of_numSize ?_
  simp only [exampleSize] at h1
  omega

private theorem card_univ (x : Instance) :
    Fintype.card (Univ x) = Problem.size x + ((blocks x).map blockCount).sum := by
  simp only [Univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, AtomIx, ArgIx,
    TupIx]
  rw [Fintype.sum_sigma]
  have e1 : ∀ b : Fin (blocks x).length,
      ∑ j : Fin (blk x b).facts.length, (atomOf x ⟨b, j⟩).2.length =
        ((blk x b).facts.map fun α => α.2.length).sum := fun b =>
    Fin.sum_univ_fun_getElem (blk x b).facts (fun α => α.2.length)
  simp only [e1]
  have e2 := Fin.sum_univ_fun_getElem (blocks x) blockCount
  simp only [blockCount] at e2
  rw [← e2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, blk]
  ring

private theorem card_univ_le (x : Instance) : Fintype.card (Univ x) ≤ 2 * Problem.size x := by
  rw [card_univ]
  have := List.sum_le_sum (l := blocks x) fun e _ => blockCount_le e
  have := blocks_sum x
  omega

/-- The encoding of annotated CQs. The universe has `size x` points, so that every number of
`x` fits in binary on the ruler and every list of `x` fits along it, plus one element per
block, atom (fact), argument and tuple entry. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R => relBool x R
  card_le := Encoding.linear_bound (c := 2) fun x => by
    rw [Nat.card_eq_fintype_card]
    have := card_univ_le x
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    rw [Nat.card_eq_fintype_card, card_univ]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

end Encoding

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [L.Structure A]

/-- The entries `o` with `r o a`, for each `a`, form a list: each has exactly one position, no
two have the same position, and the positions used are downward closed. -/
def ListWF (r : L.Relations 2) : Prop :=
  (∀ o a : A, RelMap r ![o, a] → ∃ p, Pt p ∧ Idx o p ∧ ∀ p', Pt p' → Idx o p' → p' = p) ∧
  (∀ o o' a p : A, RelMap r ![o, a] → RelMap r ![o', a] → Pt p → Idx o p → Idx o' p →
    o = o') ∧
  (∀ o a p p' : A, RelMap r ![o, a] → Pt p → Idx o p → Pt p' → Lt p' p →
    ∃ o', RelMap r ![o', a] ∧ Idx o' p')

/-- Well-formedness: there is exactly one query block, `lt` is a strict linear order on the
points, and the argument lists of atoms and the tuples of blocks are lists (`ListWF`). -/
def WF : Prop :=
  (∃ b : A, Qry b ∧ ∀ b' : A, Qry b' → b' = b) ∧
  (∀ p : A, Pt p → ¬Lt p p) ∧
  (∀ p q r : A, Pt p → Pt q → Pt r → Lt p q → Lt q r → Lt p r) ∧
  (∀ p q : A, Pt p → Pt q → Lt p q ∨ p = q ∨ Lt q p) ∧
  ListWF A cgArg ∧ ListWF A cgTup

end WellFormed

/-- `ListWF`, as a first-order sentence. -/
noncomputable def listWFSentence (r : L.Relations 2) : L.Sentence :=
  (fo% ∀ o, ∀ a, (r)(o, a) →
      ∃ p, cgPt(p) ∧ cgIdx(o, p) ∧ ∀ q, cgPt(q) → cgIdx(o, q) → q ≐ p) ⊓
    ((fo% ∀ o, ∀ o2, ∀ a, ∀ p, (r)(o, a) → (r)(o2, a) → cgPt(p) → cgIdx(o, p) →
        cgIdx(o2, p) → o ≐ o2) ⊓
      (fo% ∀ o, ∀ a, ∀ p, ∀ q, (r)(o, a) → cgPt(p) → cgIdx(o, p) → cgPt(q) → cgLt(q, p) →
        ∃ o2, (r)(o2, a) ∧ cgIdx(o2, q)))

/-- The well-formedness condition `WF`, as a first-order sentence. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∃ b, cgQry(b) ∧ ∀ c, cgQry(c) → c ≐ b) ⊓
    ((fo% ∀ p, cgPt(p) → ¬ cgLt(p, p)) ⊓
      ((fo% ∀ p, ∀ q, ∀ r, cgPt(p) → cgPt(q) → cgPt(r) → cgLt(p, q) → cgLt(q, r) →
          cgLt(p, r)) ⊓
        ((fo% ∀ p, ∀ q, cgPt(p) → cgPt(q) → cgLt(p, q) ∨ p ≐ q ∨ cgLt(q, p)) ⊓
          (listWFSentence cgArg ⊓ listWFSentence cgTup))))

/-- The structures satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

private theorem forall_fin_one {A : Type} (P : (Fin 1 → A) → Prop) :
    (∀ f, P f) ↔ ∀ a, P fun _ => a := by
  refine ⟨fun h a => h _, fun h f => ?_⟩
  have hf : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hf]
  exact h _

private theorem exists_fin_one {A : Type} (P : (Fin 1 → A) → Prop) :
    (∃ f, P f) ↔ ∃ a, P fun _ => a := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f 0, ?_⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
  have e : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [← e]
  exact hf

private theorem realize_listWFSentence {A : Type} [L.Structure A] (r : L.Relations 2) :
    A ⊨ listWFSentence r ↔ ListWF A r := by
  simp only [listWFSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin_one, exists_fin_one]
  rfl

private theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  have h1 := realize_listWFSentence (A := A) cgArg
  have h2 := realize_listWFSentence (A := A) cgTup
  simp only [Sentence.Realize] at h1 h2
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, h1, h2, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Formula.realize_sup, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin_one, exists_fin_one]
  rfl

/-! ### Encoded structures -/

section Encoded

open Problem

variable {x : Instance}

/-- The structure encoding `x`. -/
instance univStr (x : Instance) : L.Structure (Univ x) := encoding.str x

private theorem relMap_univ {n : ℕ} (R : L.Relations n) (v : Fin n → Univ x) :
    RelMap R v ↔ relBool x R v = true := Iff.rfl

private theorem pt_iff (p : Univ x) : Pt p ↔ ∃ i, p = Sum.inl i := by
  rcases p with i | b | a | o | t <;> simp [Pt, relMap_univ, relBool]

private theorem lt_iff (p q : Univ x) :
    Lt p q ↔ ∃ i j, p = Sum.inl i ∧ q = Sum.inl j ∧ i.1 < j.1 := by
  rcases p with i | b | a | o | t <;> rcases q with j | b' | a' | o' | t' <;>
    simp [Lt, relMap_univ, relBool]

private theorem qry_iff (q : Univ x) : Qry q ↔ ∃ b, q = Sum.inr (Sum.inl b) ∧ b.1 = 0 := by
  rcases q with i | b | a | o | t <;> simp [Qry, relMap_univ, relBool]

private theorem pex_iff (q : Univ x) :
    Pex q ↔ ∃ b, q = Sum.inr (Sum.inl b) ∧ 1 ≤ b.1 ∧ b.1 ≤ x.pos.length := by
  rcases q with i | b | a | o | t <;> simp [Pex, relMap_univ, relBool]

private theorem nex_iff (q : Univ x) :
    Nex q ↔ ∃ b, q = Sum.inr (Sum.inl b) ∧ x.pos.length < b.1 := by
  rcases q with i | b | a | o | t <;> simp [Nex, relMap_univ, relBool]

private theorem inb_iff (a b : Univ x) :
    Inb a b ↔ ∃ c : AtomIx x, a = Sum.inr (Sum.inr (Sum.inl c)) ∧ b = Sum.inr (Sum.inl c.1) := by
  constructor
  · intro h
    rcases a with i | b | c | o | t <;> rcases b with j | b' | a' | o' | t' <;>
      first
        | exact Bool.noConfusion h
        | exact ⟨c, rfl, by rw [of_decide_eq_true h]⟩
  · rintro ⟨c, rfl, rfl⟩
    exact decide_eq_true rfl

private theorem arg_iff (o a : Univ x) :
    RelMap cgArg ![o, a] ↔ ∃ e : ArgIx x, o = Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∧
      a = Sum.inr (Sum.inr (Sum.inl e.1)) := by
  constructor
  · intro h
    rcases o with i | b | c | e | t <;> rcases a with j | b' | a' | o' | t' <;>
      first
        | exact Bool.noConfusion h
        | exact ⟨e, rfl, by rw [of_decide_eq_true h]⟩
  · rintro ⟨e, rfl, rfl⟩
    exact decide_eq_true rfl

private theorem tup_iff (o b : Univ x) :
    RelMap cgTup ![o, b] ↔ ∃ t : TupIx x, o = Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) ∧
      b = Sum.inr (Sum.inl t.1) := by
  constructor
  · intro h
    rcases o with i | b | c | e | t <;> rcases b with j | b' | a' | o' | t' <;>
      first
        | exact Bool.noConfusion h
        | exact ⟨t, rfl, by rw [of_decide_eq_true h]⟩
  · rintro ⟨t, rfl, rfl⟩
    exact decide_eq_true rfl

private theorem idx_arg (e : ArgIx x) (p : Univ x) :
    Idx (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) : Univ x) p ↔
      ∃ j, p = Sum.inl j ∧ j.1 = e.2.1 := by
  rcases p with j | b' | a' | o' | t' <;> simp [Idx, relMap_univ, relBool, eq_comm]

private theorem idx_tup (t : TupIx x) (p : Univ x) :
    Idx (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) : Univ x) p ↔
      ∃ j, p = Sum.inl j ∧ j.1 = t.2.1 := by
  rcases p with j | b' | a' | o' | t' <;> simp [Idx, relMap_univ, relBool, eq_comm]

private theorem bit_atm (a : AtomIx x) (p : Univ x) :
    Bit (Sum.inr (Sum.inr (Sum.inl a)) : Univ x) p ↔
      ∃ j, p = Sum.inl j ∧ (atomOf x a).1.testBit j.1 = true := by
  rcases p with j | b' | a' | o' | t' <;> simp [Bit, relMap_univ, relBool]

private theorem bit_arg (e : ArgIx x) (p : Univ x) :
    Bit (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) : Univ x) p ↔
      ∃ j, p = Sum.inl j ∧ ((atomOf x e.1).2[e.2.1]).testBit j.1 = true := by
  rcases p with j | b' | a' | o' | t' <;> simp [Bit, relMap_univ, relBool]

private theorem bit_tup (t : TupIx x) (p : Univ x) :
    Bit (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) : Univ x) p ↔
      ∃ j, p = Sum.inl j ∧ ((blk x t.1).tuple[t.2.1]).testBit j.1 = true := by
  rcases p with j | b' | a' | o' | t' <;> simp [Bit, relMap_univ, relBool]

private theorem rank_univ (i : Fin (Problem.size x)) : rank (A := Univ x) (Sum.inl i) = i.1 := by
  have hset : {q : Univ x | Pt q ∧ Lt q (Sum.inl i)} =
      Sum.inl '' {j : Fin (Problem.size x) | j.1 < i.1} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, pt_iff, lt_iff]
    constructor
    · rintro ⟨-, i', j', rfl, h, hlt⟩
      cases h
      exact ⟨i', hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, j, i, rfl, rfl, hj⟩
  have h := Nat.card_image_of_injective (Sum.inl_injective (β := Fin (blocks x).length ⊕
    AtomIx x ⊕ ArgIx x ⊕ TupIx x)) {j : Fin (Problem.size x) | j.1 < i.1}
  rw [← hset] at h
  unfold rank
  change Nat.card ↥{q : Univ x | Pt q ∧ Lt q (Sum.inl i)} = _
  rw [h, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  rw [← Fintype.card_subtype]
  exact Fintype.card_fin_lt_of_le i.2.le

private theorem hasVal_univ (o : Univ x) (n : ℕ) (hn : n < 2 ^ Problem.size x)
    (hb : ∀ p : Univ x, Bit o p ↔ ∃ j, p = Sum.inl j ∧ n.testBit j.1 = true) : HasVal o n := by
  intro i
  constructor
  · intro ht
    have hi : i < Problem.size x := by
      by_contra hc
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at ht
      exact absurd ht (by simp)
    exact ⟨Sum.inl ⟨i, hi⟩, (pt_iff _).mpr ⟨_, rfl⟩, rank_univ _, (hb _).mpr ⟨_, rfl, ht⟩⟩
  · rintro ⟨p, -, hr, hbit⟩
    obtain ⟨j, rfl, hj⟩ := (hb p).mp hbit
    rw [rank_univ] at hr
    rw [← hr]
    exact hj

private theorem atPos_univ (o : Univ x) (k : ℕ) (hk : k < Problem.size x)
    (hidx : ∀ p : Univ x, Idx o p ↔ ∃ j, p = Sum.inl j ∧ j.1 = k) (i : ℕ) :
    AtPos o i ↔ i = k := by
  constructor
  · rintro ⟨p, -, hp, hr⟩
    obtain ⟨j, rfl, hj⟩ := (hidx p).mp hp
    rw [rank_univ] at hr
    omega
  · rintro rfl
    exact ⟨Sum.inl ⟨i, hk⟩, (pt_iff _).mpr ⟨_, rfl⟩, (hidx _).mpr ⟨_, rfl, rfl⟩, rank_univ _⟩

private theorem listIs_of {A : Type} [L.Structure A] (r : L.Relations 2) (a : A) (l : List ℕ)
    (f : Fin l.length → A) (hr : ∀ o, RelMap r ![o, a] ↔ ∃ k, o = f k)
    (hpos : ∀ k i, AtPos (f k) i ↔ i = k.1) (hval : ∀ k : Fin l.length, HasVal (f k) l[k.1]) :
    ListIs r a l := by
  intro i v
  constructor
  · intro h
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨f ⟨i, hi⟩, (hr _).mpr ⟨_, rfl⟩, (hpos _ _).mpr rfl, hv ▸ hval _⟩
  · rintro ⟨o, ho, hp, hv⟩
    obtain ⟨k, rfl⟩ := (hr o).mp ho
    have hik := (hpos k i).mp hp
    subst hik
    rw [hasVal_unique hv (hval k)]
    exact List.getElem?_eq_getElem k.2

private theorem atomIs_univ (a : AtomIx x) :
    AtomIs (Sum.inr (Sum.inr (Sum.inl a)) : Univ x) (atomOf x a) := by
  refine ⟨hasVal_univ _ _ (sym_lt x a) (bit_atm a), ?_⟩
  refine listIs_of _ _ _ (fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, k⟩))))
    (fun o => ?_) (fun k i => ?_) (fun k => ?_)
  · rw [arg_iff]
    constructor
    · rintro ⟨e, rfl, he⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq] at he
      subst he
      exact ⟨e.2, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨a, k⟩, rfl, rfl⟩
  · exact atPos_univ _ _ ((k.2).trans (argLen_lt x a)) (idx_arg _) i
  · exact hasVal_univ _ _ (arg_lt x ⟨a, k⟩) (bit_arg _)

private theorem blockIs_univ (b : Fin (blocks x).length) :
    BlockIs (Sum.inr (Sum.inl b) : Univ x) (blk x b) := by
  constructor
  · intro α
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      exact ⟨_, (inb_iff _ _).mpr ⟨⟨b, ⟨j, hj⟩⟩, rfl, rfl⟩, atomIs_univ ⟨b, ⟨j, hj⟩⟩⟩
    · rintro ⟨a, ha, hα⟩
      obtain ⟨c, rfl, hc⟩ := (inb_iff _ _).mp ha
      simp only [Sum.inr.injEq, Sum.inl.injEq] at hc
      subst hc
      rw [atomIs_unique hα (atomIs_univ c)]
      exact atomOf_mem x c
  · refine listIs_of _ _ _ (fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨b, k⟩))))
      (fun o => ?_) (fun k i => ?_) (fun k => ?_)
    · rw [tup_iff]
      constructor
      · rintro ⟨t, rfl, ht⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
        subst ht
        exact ⟨t.2, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨b, k⟩, rfl, rfl⟩
    · exact atPos_univ _ _ ((k.2).trans (tupLen_lt x b)) (idx_tup _) i
    · exact hasVal_univ _ _ (tup_lt x ⟨b, k⟩) (bit_tup _)

private theorem length_blocks (x : Instance) :
    (blocks x).length = x.pos.length + x.neg.length + 1 := by
  simp [blocks]

private theorem represents_univ (x : Instance) : Represents (Univ x) x := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨Sum.inr (Sum.inl ⟨0, by simp [blocks]⟩), (qry_iff _).mpr ⟨_, rfl, rfl⟩,
      fun b' hb' => ?_, blockIs_univ _⟩
    obtain ⟨c, rfl, hc⟩ := (qry_iff b').mp hb'
    congr 2
    exact Fin.ext hc
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hb : j + 1 < (blocks x).length := by rw [length_blocks]; omega
    refine ⟨Sum.inr (Sum.inl ⟨j + 1, hb⟩), (pex_iff _).mpr ⟨_, rfl, by simp, by simp; omega⟩, ?_⟩
    have := blockIs_univ (x := x) ⟨j + 1, hb⟩
    have he : blk x ⟨j + 1, hb⟩ = x.pos[j] := by
      simp [blk, blocks, List.getElem_append_left hj]
    rwa [he] at this
  · intro q hq
    obtain ⟨b, rfl, h1, h2⟩ := (pex_iff q).mp hq
    obtain ⟨k, hk⟩ : ∃ k, b.1 = k + 1 := ⟨b.1 - 1, by omega⟩
    have hk' : k < x.pos.length := by omega
    refine ⟨x.pos[k], List.getElem_mem _, ?_⟩
    have := blockIs_univ (x := x) b
    have he : blk x b = x.pos[k] := by
      simp [blk, blocks, hk, List.getElem_append_left hk']
    rwa [he] at this
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hb : x.pos.length + j + 1 < (blocks x).length := by rw [length_blocks]; omega
    refine ⟨Sum.inr (Sum.inl ⟨x.pos.length + j + 1, hb⟩), (nex_iff _).mpr ⟨_, rfl, by simp⟩, ?_⟩
    have := blockIs_univ (x := x) ⟨x.pos.length + j + 1, hb⟩
    have he : blk x ⟨x.pos.length + j + 1, hb⟩ = x.neg[j] := by
      simp [blk, blocks, List.getElem_append_right]
    rwa [he] at this
  · intro q hq
    obtain ⟨b, rfl, h1⟩ := (nex_iff q).mp hq
    obtain ⟨k, hk⟩ : ∃ k, b.1 = x.pos.length + k + 1 := ⟨b.1 - 1 - x.pos.length, by omega⟩
    have hb : b.1 < x.pos.length + x.neg.length + 1 := lt_of_lt_of_eq b.2 (length_blocks x)
    have hk' : k < x.neg.length := by omega
    refine ⟨x.neg[k], List.getElem_mem _, ?_⟩
    have := blockIs_univ (x := x) b
    have he : blk x b = x.neg[k] := by
      simp [blk, blocks, hk, List.getElem_append_right]
    rwa [he] at this

private theorem wf_univ (x : Instance) : WF (Univ x) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨Sum.inr (Sum.inl ⟨0, by simp [blocks]⟩), (qry_iff _).mpr ⟨_, rfl, rfl⟩,
      fun b' hb' => ?_⟩
    obtain ⟨c, rfl, hc⟩ := (qry_iff b').mp hb'
    congr 2
    exact Fin.ext hc
  · intro p _ hlt
    obtain ⟨i, j, rfl, h, hij⟩ := (lt_iff _ _).mp hlt
    cases h
    omega
  · intro p q r _ _ _ h1 h2
    obtain ⟨i, j, rfl, rfl, hij⟩ := (lt_iff _ _).mp h1
    obtain ⟨j', k, h, rfl, hjk⟩ := (lt_iff _ _).mp h2
    cases h
    exact (lt_iff _ _).mpr ⟨i, k, rfl, rfl, by omega⟩
  · intro p q hp hq
    obtain ⟨i, rfl⟩ := (pt_iff p).mp hp
    obtain ⟨j, rfl⟩ := (pt_iff q).mp hq
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact Or.inl ((lt_iff _ _).mpr ⟨i, j, rfl, rfl, h⟩)
    · exact Or.inr (Or.inl (by rw [Fin.ext h]))
    · exact Or.inr (Or.inr ((lt_iff _ _).mpr ⟨j, i, rfl, rfl, h⟩))
  · intro o a h
    obtain ⟨e, rfl, rfl⟩ := (arg_iff _ _).mp h
    refine ⟨Sum.inl ⟨e.2.1, lt_trans e.2.2 (argLen_lt x e.1)⟩, (pt_iff _).mpr ⟨_, rfl⟩,
      (idx_arg e _).mpr ⟨_, rfl, rfl⟩, fun p' _ hp' => ?_⟩
    obtain ⟨j, rfl, hj⟩ := (idx_arg e p').mp hp'
    congr 1
    exact Fin.ext hj
  · intro o o' a p h h' _ hi hi'
    obtain ⟨⟨a1, k1⟩, rfl, rfl⟩ := (arg_iff _ _).mp h
    obtain ⟨⟨a2, k2⟩, rfl, ha⟩ := (arg_iff _ _).mp h'
    simp only [Sum.inr.injEq, Sum.inl.injEq] at ha
    subst ha
    obtain ⟨j, rfl, hj⟩ := (idx_arg _ _).mp hi
    obtain ⟨j', hj'eq, hj'⟩ := (idx_arg _ _).mp hi'
    cases hj'eq
    have : k1 = k2 := Fin.ext (hj.symm.trans hj')
    subst this
    rfl
  · intro o a p p' h _ hi _ hlt
    obtain ⟨e, rfl, rfl⟩ := (arg_iff _ _).mp h
    obtain ⟨j, rfl, hj⟩ := (idx_arg _ _).mp hi
    obtain ⟨i', j', rfl, h2, hlt'⟩ := (lt_iff _ _).mp hlt
    cases h2
    have hi' : i'.1 < (atomOf x e.1).2.length := by omega
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e.1, ⟨i'.1, hi'⟩⟩))),
      (arg_iff _ _).mpr ⟨_, rfl, rfl⟩, (idx_arg _ _).mpr ⟨i', rfl, rfl⟩⟩
  · intro o a h
    obtain ⟨t, rfl, rfl⟩ := (tup_iff _ _).mp h
    refine ⟨Sum.inl ⟨t.2.1, lt_trans t.2.2 (tupLen_lt x t.1)⟩, (pt_iff _).mpr ⟨_, rfl⟩,
      (idx_tup t _).mpr ⟨_, rfl, rfl⟩, fun p' _ hp' => ?_⟩
    obtain ⟨j, rfl, hj⟩ := (idx_tup t p').mp hp'
    congr 1
    exact Fin.ext hj
  · intro o o' a p h h' _ hi hi'
    obtain ⟨⟨b1, k1⟩, rfl, rfl⟩ := (tup_iff _ _).mp h
    obtain ⟨⟨b2, k2⟩, rfl, hb⟩ := (tup_iff _ _).mp h'
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hb
    subst hb
    obtain ⟨j, rfl, hj⟩ := (idx_tup _ _).mp hi
    obtain ⟨j', hj'eq, hj'⟩ := (idx_tup _ _).mp hi'
    cases hj'eq
    have : k1 = k2 := Fin.ext (hj.symm.trans hj')
    subst this
    rfl
  · intro o a p p' h _ hi _ hlt
    obtain ⟨t, rfl, rfl⟩ := (tup_iff _ _).mp h
    obtain ⟨j, rfl, hj⟩ := (idx_tup _ _).mp hi
    obtain ⟨i', j', rfl, h2, hlt'⟩ := (lt_iff _ _).mp hlt
    cases h2
    have hi' : i'.1 < (blk x t.1).tuple.length := by omega
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨t.1, ⟨i'.1, hi'⟩⟩))),
      (tup_iff _ _).mpr ⟨_, rfl, rfl⟩, (idx_tup _ _).mpr ⟨i', rfl, rfl⟩⟩

end Encoded

/-- The encoding is faithful: an annotated CQ is a yes-instance exactly when its encoding is
well-formed and represents a yes-instance. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro x
  change Problem.IsYes x ↔ (Univ x ⊨ wfSentence) ∧ ∃ y, Represents (Univ x) y ∧ Problem.IsYes y
  rw [realize_wfSentence]
  constructor
  · intro h
    exact ⟨wf_univ x, x, represents_univ x, h⟩
  · rintro ⟨-, y, hy, hyes⟩
    exact (isYes_congr (represents_same (represents_univ x) hy)).mpr hyes

/-! ### The decoding -/

section Decoding

open Problem

variable (S : FinPresentation L)

/-- The rank of a point of a presented structure: the number of points before it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => S.relBool cgPt ![q] && S.relBool cgLt ![q, p]).card

/-- Bit `i` of the number carried by `o`. -/
def bitB (o : Fin S.card) (i : ℕ) : Bool :=
  decide (∃ p : Fin S.card, S.relBool cgPt ![p] = true ∧ rankB S p = i ∧
    S.relBool cgBit ![o, p] = true)

/-- The number carried by `o`: its bits `0, …, S.card`, read from the ruler. -/
def valB (o : Fin S.card) : ℕ := Nat.ofBits fun i : Fin (S.card + 1) => bitB S o i.1

/-- The entry `o` is at position `i`. -/
def atPosB (o : Fin S.card) (i : ℕ) : Bool :=
  decide (∃ p : Fin S.card, S.relBool cgPt ![p] = true ∧ S.relBool cgIdx ![o, p] = true ∧
    rankB S p = i)

/-- The first entry `o` with `r o a` at position `i`, if any. -/
def entryAt (r : L.Relations 2) (a : Fin S.card) (i : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun o => S.relBool r ![o, a] && atPosB S o i

/-- The number of entries `o` with `r o a`. -/
def entryCount (r : L.Relations 2) (a : Fin S.card) : ℕ :=
  (Finset.univ.filter fun o => S.relBool r ![o, a] = true).card

/-- The list of numbers carried by the entries `o` with `r o a`, in the order of their
positions. -/
def listB (r : L.Relations 2) (a : Fin S.card) : List ℕ :=
  List.ofFn fun i : Fin (entryCount S r a) => ((entryAt S r a i.1).map (valB S)).getD 0

/-- The atom (fact) represented by `a`. -/
def atomB (a : Fin S.card) : Atom := (valB S a, listB S cgArg a)

/-- The data example (or, for the query block, the pair (body, head)) represented by `b`. -/
def blockB (b : Fin S.card) : DataExample :=
  ⟨((List.finRange S.card).filter fun a => S.relBool cgInb ![a, b]).map (atomB S),
    listB S cgTup b⟩

/-- The data examples represented by the blocks satisfying the unary relation `K`. -/
def examplesB (K : L.Relations 1) : List DataExample :=
  ((List.finRange S.card).filter fun b => S.relBool K ![b]).map (blockB S)

/-- The annotated CQ represented by a presented structure, read off its first query block. -/
def build : Instance :=
  match (List.finRange S.card).find? fun b => S.relBool cgQry ![b] with
  | some b => ⟨⟨(blockB S b).tuple, (blockB S b).facts⟩, examplesB S cgPex, examplesB S cgNex⟩
  | none => ⟨⟨[], []⟩, [], []⟩

/-- The entries `o` with `r o a` form lists, read on the relation tables. -/
def ListWFB (r : L.Relations 2) : Prop :=
  (∀ o a : Fin S.card, S.relBool r ![o, a] = true → ∃ p, S.relBool cgPt ![p] = true ∧
    S.relBool cgIdx ![o, p] = true ∧
      ∀ p', S.relBool cgPt ![p'] = true → S.relBool cgIdx ![o, p'] = true → p' = p) ∧
  (∀ o o' a p : Fin S.card, S.relBool r ![o, a] = true → S.relBool r ![o', a] = true →
    S.relBool cgPt ![p] = true → S.relBool cgIdx ![o, p] = true →
    S.relBool cgIdx ![o', p] = true → o = o') ∧
  (∀ o a p p' : Fin S.card, S.relBool r ![o, a] = true → S.relBool cgPt ![p] = true →
    S.relBool cgIdx ![o, p] = true → S.relBool cgPt ![p'] = true →
    S.relBool cgLt ![p', p] = true →
    ∃ o', S.relBool r ![o', a] = true ∧ S.relBool cgIdx ![o', p'] = true)

/-- Well-formedness, read on the relation tables. -/
def WFB : Prop :=
  (∃ b : Fin S.card, S.relBool cgQry ![b] = true ∧
    ∀ b' : Fin S.card, S.relBool cgQry ![b'] = true → b' = b) ∧
  (∀ p : Fin S.card, S.relBool cgPt ![p] = true → ¬S.relBool cgLt ![p, p] = true) ∧
  (∀ p q r : Fin S.card, S.relBool cgPt ![p] = true → S.relBool cgPt ![q] = true →
    S.relBool cgPt ![r] = true → S.relBool cgLt ![p, q] = true →
    S.relBool cgLt ![q, r] = true → S.relBool cgLt ![p, r] = true) ∧
  (∀ p q : Fin S.card, S.relBool cgPt ![p] = true → S.relBool cgPt ![q] = true →
    S.relBool cgLt ![p, q] = true ∨ p = q ∨ S.relBool cgLt ![q, p] = true) ∧
  ListWFB S cgArg ∧ ListWFB S cgTup

instance decListWFB (r : L.Relations 2) : Decidable (ListWFB S r) := by
  unfold ListWFB
  exact instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
    (dq := inferInstance))

instance decWFB : Decidable (WFB S) := by
  unfold WFB
  exact instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
    (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
      (dq := inferInstance))))

private theorem wf_iff_wfB : WF (Fin S.card) ↔ WFB S := Iff.rfl


/-- The decoder: on a well-formed presentation, the annotated CQ it represents. -/
def dec : Option Instance := if WFB S then some (build S) else none

/-! #### Correctness of the decoder -/

private theorem rank_eq (p : Fin S.card) : rank p = rankB S p := by
  classical
  unfold rank rankB
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext q
  simp [Pt, Lt, FinPresentation.relMap_iff]

private theorem rankB_le (p : Fin S.card) : rankB S p ≤ S.card := by
  unfold rankB
  exact (Finset.card_le_univ _).trans (by simp)

private theorem hasVal_valB (o : Fin S.card) : HasVal o (valB S o) := by
  intro i
  rw [valB, Nat.testBit_ofBits]
  constructor
  · intro h
    split at h
    · simp only [bitB, decide_eq_true_eq] at h
      simp only [rank_eq]
      exact h
    · exact absurd h (by simp)
  · intro h
    simp only [rank_eq] at h
    have h' : bitB S o i = true := by simp only [bitB, decide_eq_true_eq]; exact h
    obtain ⟨p, -, hr, -⟩ := h
    have hlt : i < S.card + 1 := by have := rankB_le S p; omega
    simp only [hlt, ↓reduceDIte]
    exact h'

private theorem atPosB_iff (o : Fin S.card) (i : ℕ) : atPosB S o i = true ↔ AtPos o i := by
  simp only [atPosB, decide_eq_true_eq, AtPos, rank_eq]
  rfl

variable {S}

section Order

variable (h1 : ∀ p : Fin S.card, Pt p → ¬Lt p p)
  (h2 : ∀ p q r : Fin S.card, Pt p → Pt q → Pt r → Lt p q → Lt q r → Lt p r)
  (h3 : ∀ p q : Fin S.card, Pt p → Pt q → Lt p q ∨ p = q ∨ Lt q p)

/-- The points before `p`. -/
private def below (p : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun q => S.relBool cgPt ![q] && S.relBool cgLt ![q, p]

private theorem mem_below (p q : Fin S.card) : q ∈ below p ↔ Pt q ∧ Lt q p := by
  simp [below, Pt, Lt, FinPresentation.relMap_iff]

include h1 h2 in
private theorem rankB_lt {p q : Fin S.card} (hp : Pt p) (hq : Pt q) (hlt : Lt q p) :
    rankB S q < rankB S p := by
  change (below q).card < (below p).card
  refine Finset.card_lt_card ⟨fun r hr => ?_, fun hsub => ?_⟩
  · rw [mem_below] at hr ⊢
    exact ⟨hr.1, h2 _ _ _ hr.1 hq hp hr.2 hlt⟩
  · have := hsub ((mem_below p q).mpr ⟨hq, hlt⟩)
    exact h1 q hq ((mem_below q q).mp this).2

include h1 h2 h3 in
private theorem rankB_inj {p q : Fin S.card} (hp : Pt p) (hq : Pt q)
    (h : rankB S p = rankB S q) : p = q := by
  rcases h3 p q hp hq with h' | h' | h'
  · have := rankB_lt h1 h2 hq hp h'
    omega
  · exact h'
  · have := rankB_lt h1 h2 hp hq h'
    omega

include h1 h2 h3 in
private theorem lt_of_rankB_lt {p q : Fin S.card} (hp : Pt p) (hq : Pt q)
    (h : rankB S q < rankB S p) : Lt q p := by
  rcases h3 q p hq hp with h' | h' | h'
  · exact h'
  · subst h'
    omega
  · have := rankB_lt h1 h2 hq hp h'
    omega

private theorem range_of_downward (T : Finset ℕ) (h : ∀ j ∈ T, ∀ i < j, i ∈ T) :
    T = Finset.range T.card := by
  have hsub : T ⊆ Finset.range T.card := by
    intro j hj
    have : Finset.range (j + 1) ⊆ T := fun i hi => by
      rw [Finset.mem_range] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h j hj i hi
      · exact hj
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    rw [Finset.mem_range]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

include h1 h2 h3 in
private theorem exists_rankB {p : Fin S.card} (hp : Pt p) {i : ℕ} (hi : i < rankB S p) :
    ∃ q, Pt q ∧ Lt q p ∧ rankB S q = i := by
  have himg : (below p).image (rankB S) = Finset.range (rankB S p) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      rw [mem_below] at hq
      exact Finset.mem_range.mpr (rankB_lt h1 h2 hp hq.1 hq.2)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · rfl
      · intro q hq q' hq' he
        exact rankB_inj h1 h2 h3 ((mem_below p q).mp hq).1 ((mem_below p q').mp hq').1 he
  have : i ∈ (below p).image (rankB S) := by
    rw [himg]
    exact Finset.mem_range.mpr hi
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp this
  exact ⟨q, ((mem_below p q).mp hq).1, ((mem_below p q).mp hq).2, rfl⟩

variable {r : L.Relations 2} (hl : ListWF (Fin S.card) r) (a : Fin S.card)

/-- The entries of `a`. -/
private def entries : Finset (Fin S.card) :=
  Finset.univ.filter fun o => S.relBool r ![o, a] = true

include hl h1 h2 h3 in
private theorem atPos_unique {o o' : Fin S.card} (ho : RelMap r ![o, a])
    (ho' : RelMap r ![o', a]) {i : ℕ} (hi : AtPos o i) (hi' : AtPos o' i) : o = o' := by
  obtain ⟨p, hp, hip, hr⟩ := hi
  obtain ⟨p', hp', hip', hr'⟩ := hi'
  rw [rank_eq] at hr hr'
  have := rankB_inj h1 h2 h3 hp hp' (hr.trans hr'.symm)
  subst this
  exact hl.2.1 o o' a p ho ho' hp hip hip'

include hl in
private theorem atPos_func {o : Fin S.card} (ho : RelMap r ![o, a]) {i j : ℕ}
    (hi : AtPos o i) (hj : AtPos o j) : i = j := by
  obtain ⟨p, hp, hip, rfl⟩ := hi
  obtain ⟨p', hp', hip', rfl⟩ := hj
  obtain ⟨q, -, -, hq⟩ := hl.1 o a ho
  rw [hq p hp hip, hq p' hp' hip']

include hl h1 h2 h3 in
private theorem exists_atPos_iff (i : ℕ) :
    (∃ o, RelMap r ![o, a] ∧ AtPos o i) ↔ i < entryCount S r a := by
  classical
  let posOf : Fin S.card → ℕ := fun o =>
    if h : ∃ j, AtPos o j then Classical.choose h else 0
  have hposOf : ∀ o, RelMap r ![o, a] → AtPos o (posOf o) := by
    intro o ho
    obtain ⟨p, hp, hip, -⟩ := hl.1 o a ho
    have hex : ∃ j, AtPos o j := ⟨rank p, p, hp, hip, rfl⟩
    simp only [posOf, dite_eq_left hex]
    exact Classical.choose_spec hex
  have hmem : ∀ o, o ∈ entries (r := r) a ↔ RelMap r ![o, a] := fun o => by
    simp [entries, FinPresentation.relMap_iff]
  let T := (entries (r := r) a).image posOf
  have hT : ∀ j, j ∈ T ↔ ∃ o, RelMap r ![o, a] ∧ AtPos o j := by
    intro j
    simp only [T, Finset.mem_image, hmem]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨o, ho, hposOf o ho⟩
    · rintro ⟨o, ho, hj⟩
      exact ⟨o, ho, atPos_func hl a ho (hposOf o ho) hj⟩
  have hcard : T.card = entryCount S r a := by
    simp only [T]
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro o ho o' ho' he
      have ho1 := (hmem o).mp ho
      have ho1' := (hmem o').mp ho'
      have h' := hposOf o' ho1'
      rw [← he] at h'
      exact atPos_unique h1 h2 h3 hl a ho1 ho1' (hposOf o ho1) h'
  have hdown : ∀ j ∈ T, ∀ i < j, i ∈ T := by
    intro j hj i hij
    obtain ⟨o, ho, p, hp, hip, hr⟩ := (hT j).mp hj
    rw [rank_eq] at hr
    obtain ⟨q, hq, hqp, hrq⟩ := exists_rankB h1 h2 h3 hp (i := i) (by omega)
    obtain ⟨o', ho', hiq⟩ := hl.2.2 o a p q ho hp hip hq hqp
    exact (hT i).mpr ⟨o', ho', q, hq, hiq, by rw [rank_eq]; exact hrq⟩
  rw [← hT, range_of_downward T hdown, Finset.mem_range, hcard]

include hl h1 h2 h3 in
private theorem listIs_listB : ListIs r a (listB S r a) := by
  have hentry : ∀ i, i < entryCount S r a → ∃ o, entryAt S r a i = some o ∧
      RelMap r ![o, a] ∧ AtPos o i := by
    intro i hi
    obtain ⟨o, ho, hpos⟩ := (exists_atPos_iff h1 h2 h3 hl a i).mpr hi
    have hsome : (entryAt S r a i).isSome := by
      unfold entryAt
      rw [List.find?_isSome]
      exact ⟨o, List.mem_finRange o, by
        rw [Bool.and_eq_true, atPosB_iff]
        exact ⟨ho, hpos⟩⟩
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hsome
    have hp := List.find?_some ho'
    rw [Bool.and_eq_true, atPosB_iff] at hp
    exact ⟨o', ho', hp.1, hp.2⟩
  intro i v
  unfold listB
  rw [List.getElem?_ofFn]
  constructor
  · intro h
    by_cases hi : i < entryCount S r a
    · rw [dite_eq_left hi] at h
      obtain ⟨o, he, ho, hpos⟩ := hentry i hi
      rw [Option.some_inj] at h
      simp only [he, Option.map_some, Option.getD_some] at h
      exact ⟨o, ho, hpos, h ▸ hasVal_valB S o⟩
    · rw [dite_eq_right hi] at h
      exact absurd h (by simp)
  · rintro ⟨o, ho, hpos, hv⟩
    have hi := (exists_atPos_iff h1 h2 h3 hl a i).mp ⟨o, ho, hpos⟩
    rw [dite_eq_left hi]
    obtain ⟨o', he, ho', hpos'⟩ := hentry i hi
    have := atPos_unique h1 h2 h3 hl a ho' ho hpos' hpos
    subst this
    simp only [he, Option.map_some, Option.getD_some]
    rw [hasVal_unique hv (hasVal_valB S o')]

end Order

private theorem represents_build (hw : WF (Fin S.card)) : Represents (Fin S.card) (build S) := by
  obtain ⟨⟨b0, hb0, hbu⟩, h1, h2, h3, hla, hlt⟩ := hw
  have hatom : ∀ a, AtomIs a (atomB S a) := fun a =>
    ⟨hasVal_valB S a, listIs_listB h1 h2 h3 hla a⟩
  have hblock : ∀ b, BlockIs b (blockB S b) := by
    intro b
    refine ⟨fun α => ?_, listIs_listB h1 h2 h3 hlt b⟩
    simp only [blockB, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, hatom a⟩
    · rintro ⟨a, ha, hα⟩
      exact ⟨a, ha, atomIs_unique (hatom a) hα⟩
  have hex : ∀ K : L.Relations 1, ExamplesAre (fun b : Fin S.card => RelMap K ![b])
      (examplesB S K) := by
    intro K
    constructor
    · intro e he
      simp only [examplesB, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at he
      obtain ⟨b, hb, rfl⟩ := he
      exact ⟨b, hb, hblock b⟩
    · intro b hb
      exact ⟨blockB S b, by
        simp only [examplesB, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨b, hb, rfl⟩, hblock b⟩
  have hfind : (List.finRange S.card).find? (fun b => S.relBool cgQry ![b]) = some b0 := by
    have hsome : ((List.finRange S.card).find? fun b => S.relBool cgQry ![b]).isSome := by
      rw [List.find?_isSome]
      exact ⟨b0, List.mem_finRange b0, hb0⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    rw [hb, hbu b (List.find?_some (p := fun b => S.relBool cgQry ![b]) hb)]
  unfold build
  rw [hfind]
  exact ⟨⟨b0, hb0, hbu, hblock b0⟩, hex cgPex, hex cgNex⟩

private theorem dec_sound (S : FinPresentation L) (x : Instance) (hx : x ∈ dec S) :
    IsYes x ↔ problem (Fin S.card) := by
  unfold dec at hx
  by_cases hw : WFB S
  swap
  · simp only [hw, ↓reduceIte] at hx
    exact absurd hx (by simp)
  simp only [hw, ↓reduceIte] at hx
  rw [← wf_iff_wfB] at hw
  rw [Option.mem_def, Option.some_inj] at hx
  subst hx
  change _ ↔ ∃ y, Represents (Fin S.card) y ∧ IsYes y
  constructor
  · intro h
    exact ⟨build S, represents_build hw, h⟩
  · rintro ⟨y, hy, hyes⟩
    exact (isYes_congr (represents_same hy (represents_build hw))).mp hyes

private theorem dec_total (S : FinPresentation L) (_ : 0 < S.card)
    (hw : wellFormed (Fin S.card)) : (dec S).isSome := by
  have hw' : WFB S := realize_wfSentence.mp hw
  unfold dec
  simp only [hw', ↓reduceIte]
  rfl

/-- The decoding of well-formed structures into annotated CQs. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := dec
  sound := dec_sound
  total := dec_total

end Decoding

end Spec

/-- Corollary 4.7(1), first sentence: `⪯^cod`-generalization-existence is coNExpTime-complete
(on well-formed structures). -/
def MainStatement : Prop := DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
