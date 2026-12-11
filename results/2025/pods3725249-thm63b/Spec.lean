import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Interpretation
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Numbers.BinEnum

/-!
# `eval-#^fms_ACQ` on finite structures

The counting problem of `Problem.lean` (an acyclic conjunctive query `q`, a number `k`, a
database `D`; count the minimal supports of `q` in `D` with exactly `k` facts), stated over
finite relational structures with the `DescriptiveComplexity` library.

An instance is laid out on a universe of four sorts:

* the **index** elements `0, …, N - 1`, linearly ordered by `lt`. They serve both as bit
  positions (every number of the instance, other than `k`, is written in binary on them)
  and as argument positions (the `p`-th argument of an atom or a fact sits at the index of
  rank `p`);
* one **atom** element per entry of the query list;
* one **fact** element per fact of the database;
* `min k (size)` **unit** elements: the number `k`, capped by the size of the instance and
  written in unary.

`Spec.NOTES.md` describes the encoding and the choices made in it.
-/

namespace FirstOrder.Language

/-- The vocabulary of `eval-#^fms_ACQ` instances. -/
fo_language fmsInstance with fms where
  /-- `idx x`: `x` is an index element (a bit position and an argument position). -/
  idx : 1
  /-- `atom x`: `x` is an atom of the query. -/
  atom : 1
  /-- `fact x`: `x` is a fact of the database. -/
  fact : 1
  /-- `unit x`: `x` is one of the unary units of the number `k`. -/
  unit : 1
  /-- `lt p p'`: the index `p` is strictly below the index `p'`. -/
  lt : 2
  /-- `relBit e j`: the bit of rank `j` of the relation name of the atom or fact `e` is 1. -/
  relBit : 2
  /-- `arg e p`: the atom or fact `e` has an argument at position `p`. -/
  arg : 2
  /-- `var e p`: the argument of the atom `e` at position `p` is a variable (otherwise it is
  a constant). -/
  var : 2
  /-- `argBit e p j`: the bit of rank `j` of the name (variable or constant) of the argument
  of `e` at position `p` is 1. -/
  argBit : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of the problem. -/
abbrev L : FirstOrder.Language.{0, 0} := Language.fmsInstance

fo_predicates Language.fmsInstance fms

/-! ## Well-formedness -/

/-- The well-formedness condition, as a Lean proposition about a structure:
* every element has exactly one of the four sorts;
* `lt` is a strict linear order on the index elements, and relates index elements only;
* `relBit`, `arg`, `var` and `argBit` are typed: their first argument is an atom or a
  fact (an atom for `var`), and their positions and bit ranks are index elements; `var`
  and `argBit` only speak of positions where the element has an argument;
* the argument positions of an atom or a fact form an initial segment of the indices;
* two facts with the same relation name and the same arguments are equal (a database is a
  set of facts). -/
def WFProp (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, FMSIdx x ∨ FMSAtom x ∨ FMSFact x ∨ FMSUnit x) ∧
  (∀ x : A, ¬(FMSIdx x ∧ FMSAtom x) ∧ ¬(FMSIdx x ∧ FMSFact x) ∧ ¬(FMSIdx x ∧ FMSUnit x) ∧
    ¬(FMSAtom x ∧ FMSFact x) ∧ ¬(FMSAtom x ∧ FMSUnit x) ∧ ¬(FMSFact x ∧ FMSUnit x)) ∧
  (∀ x y : A, FMSLt x y → FMSIdx x ∧ FMSIdx y) ∧
  (∀ x : A, ¬FMSLt x x) ∧
  (∀ x y z : A, FMSLt x y → FMSLt y z → FMSLt x z) ∧
  (∀ x y : A, FMSIdx x → FMSIdx y → x = y ∨ FMSLt x y ∨ FMSLt y x) ∧
  (∀ e j : A, FMSRelBit e j → (FMSAtom e ∨ FMSFact e) ∧ FMSIdx j) ∧
  (∀ e p : A, FMSArg e p → (FMSAtom e ∨ FMSFact e) ∧ FMSIdx p) ∧
  (∀ e p : A, FMSVar e p → FMSAtom e ∧ FMSArg e p) ∧
  (∀ e p j : A, FMSArgBit e p j → FMSArg e p ∧ FMSIdx j) ∧
  (∀ e p p' : A, FMSArg e p → FMSLt p' p → FMSArg e p') ∧
  (∀ f g : A, FMSFact f → FMSFact g → (∀ j, FMSRelBit f j ↔ FMSRelBit g j) →
    (∀ p, FMSArg f p ↔ FMSArg g p) → (∀ p j, FMSArgBit f p j ↔ FMSArgBit g p j) → f = g)

/-- The well-formedness condition, as a first-order sentence (`realize_wfSentence`). -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, fmsIdx(x) ∨ fmsAtom(x) ∨ fmsFact(x) ∨ fmsUnit(x)) ∧
    (∀ x, ¬(fmsIdx(x) ∧ fmsAtom(x)) ∧ ¬(fmsIdx(x) ∧ fmsFact(x)) ∧ ¬(fmsIdx(x) ∧ fmsUnit(x)) ∧
      ¬(fmsAtom(x) ∧ fmsFact(x)) ∧ ¬(fmsAtom(x) ∧ fmsUnit(x)) ∧ ¬(fmsFact(x) ∧ fmsUnit(x))) ∧
    (∀ x y, fmsLt(x, y) → fmsIdx(x) ∧ fmsIdx(y)) ∧
    (∀ x, ¬fmsLt(x, x)) ∧
    (∀ x y z, fmsLt(x, y) → fmsLt(y, z) → fmsLt(x, z)) ∧
    (∀ x y, fmsIdx(x) → fmsIdx(y) → x ≐ y ∨ fmsLt(x, y) ∨ fmsLt(y, x)) ∧
    (∀ e j, fmsRelBit(e, j) → (fmsAtom(e) ∨ fmsFact(e)) ∧ fmsIdx(j)) ∧
    (∀ e p, fmsArg(e, p) → (fmsAtom(e) ∨ fmsFact(e)) ∧ fmsIdx(p)) ∧
    (∀ e p, fmsVar(e, p) → fmsAtom(e) ∧ fmsArg(e, p)) ∧
    (∀ e p j, fmsArgBit(e, p, j) → fmsArg(e, p) ∧ fmsIdx(j)) ∧
    (∀ e p p', fmsArg(e, p) → fmsLt(p', p) → fmsArg(e, p')) ∧
    (∀ f g, fmsFact(f) → fmsFact(g) → (∀ j, fmsRelBit(f, j) ↔ fmsRelBit(g, j)) →
      (∀ p, fmsArg(f, p) ↔ fmsArg(g, p)) → (∀ p j, fmsArgBit(f, p, j) ↔ fmsArgBit(g, p, j)) →
      f ≐ g)

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

private theorem cons_two {A : Type} (a b c : A) (f : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → A) 2 = c := rfl

/-- The sentence `wfSentence` says `WFProp`. -/
theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two]
  rfl

/-! ## Reading an instance off a relation table -/

/-- A relation table on `A`: for each symbol, a test of its tuples. -/
abbrev Table (A : Type) : Type := ∀ n, L.Relations n → (Fin n → A) → Bool

section Decode

variable {A : Type} [Fintype A] (t : Table A)

/-- `idx x`, read off the table. -/
def tIdx (x : A) : Bool := t 1 fmsIdx ![x]
/-- `atom x`, read off the table. -/
def tAtom (x : A) : Bool := t 1 fmsAtom ![x]
/-- `fact x`, read off the table. -/
def tFact (x : A) : Bool := t 1 fmsFact ![x]
/-- `unit x`, read off the table. -/
def tUnit (x : A) : Bool := t 1 fmsUnit ![x]
/-- `lt x y`, read off the table. -/
def tLt (x y : A) : Bool := t 2 fmsLt ![x, y]
/-- `relBit e j`, read off the table. -/
def tRelBit (e j : A) : Bool := t 2 fmsRelBit ![e, j]
/-- `arg e p`, read off the table. -/
def tArg (e p : A) : Bool := t 2 fmsArg ![e, p]
/-- `var e p`, read off the table. -/
def tVar (e p : A) : Bool := t 2 fmsVar ![e, p]
/-- `argBit e p j`, read off the table. -/
def tArgBit (e p j : A) : Bool := t 3 fmsArgBit ![e, p, j]

/-- The rank of an element among the indices: the number of indices strictly below it. -/
def rank (p : A) : ℕ := (Finset.univ.filter fun q => tIdx t q && tLt t q p).card

/-- The number written in binary by a set `b` of bits: the sum of `2 ^ rank p` over the
indices `p` in `b`. -/
def num (b : A → Bool) : ℕ := ∑ p ∈ Finset.univ.filter (fun p => tIdx t p && b p), 2 ^ rank t p

/-- The number of argument positions of a row `ar` (the positions of an atom or a fact). -/
def rowArity (ar : A → Bool) : ℕ := (Finset.univ.filter fun p => tIdx t p && ar p).card

/-- The argument positions of rank `j` of a row `ar` (one of them on a well-formed
structure). -/
def rowSlot (ar : A → Bool) (j : ℕ) : Finset A :=
  Finset.univ.filter fun p => tIdx t p && ar p && rank t p == j

/-- The name of the `j`-th argument, from the positions `ar` and the bits `ab`. -/
def rowName (ar : A → Bool) (ab : A → A → Bool) (j : ℕ) : ℕ :=
  ∑ p ∈ rowSlot t ar j, num t (ab p)

/-- Whether the `j`-th argument is a variable, from the positions `ar` and the flags `vr`. -/
def rowIsVar (ar vr : A → Bool) (j : ℕ) : Bool := decide (∃ p ∈ rowSlot t ar j, vr p = true)

/-- The `j`-th argument of the atom `e`, as a term. -/
def argTerm (e : A) (j : ℕ) : Problem.Term :=
  if rowIsVar t (tArg t e) (tVar t e) j then .var (rowName t (tArg t e) (tArgBit t e) j)
  else .const (rowName t (tArg t e) (tArgBit t e) j)

/-- The atom an element stands for. -/
def atomOf (e : A) : Problem.Atom :=
  ⟨num t (tRelBit t e), (List.range (rowArity t (tArg t e))).map (argTerm t e)⟩

/-- The fact an element stands for. -/
def factOf (e : A) : Problem.Fact :=
  ⟨num t (tRelBit t e), (List.range (rowArity t (tArg t e))).map (rowName t (tArg t e) (tArgBit t e))⟩

/-- The instance a relation table presents: the atoms of the atom elements, listed in the
order of `l`; the number of unit elements; the facts of the fact elements. -/
def decode (l : List A) : Problem.Instance where
  query := (l.filter (tAtom t)).map (atomOf t)
  k := (Finset.univ.filter fun x => tUnit t x).card
  db := (Finset.univ.filter fun x => tFact t x).image (factOf t)

end Decode

/-! ### The decoding does not depend on the presentation -/

private theorem comp1 {A B : Type} (u : A ≃ B) (x : A) : (u ∘ ![x]) = ![u x] := by
  funext i; fin_cases i; rfl

private theorem comp2 {A B : Type} (u : A ≃ B) (x y : A) : (u ∘ ![x, y]) = ![u x, u y] := by
  funext i; fin_cases i <;> rfl

private theorem comp3 {A B : Type} (u : A ≃ B) (x y z : A) : (u ∘ ![x, y, z]) = ![u x, u y, u z] := by
  funext i; fin_cases i <;> rfl


section Transport

variable {A B : Type} [Fintype A] [Fintype B] (u : A ≃ B) {tA : Table A} {tB : Table B}
  (h : ∀ n (R : L.Relations n) (x : Fin n → A), tB n R (u ∘ x) = tA n R x)

include h

omit [Fintype A] [Fintype B] in
private theorem tIdx_map (x : A) : tIdx tB (u x) = tIdx tA x := by
  rw [tIdx, tIdx, ← comp1 u, h]
omit [Fintype A] [Fintype B] in
private theorem tAtom_map (x : A) : tAtom tB (u x) = tAtom tA x := by
  rw [tAtom, tAtom, ← comp1 u, h]
omit [Fintype A] [Fintype B] in
private theorem tFact_map (x : A) : tFact tB (u x) = tFact tA x := by
  rw [tFact, tFact, ← comp1 u, h]
omit [Fintype A] [Fintype B] in
private theorem tUnit_map (x : A) : tUnit tB (u x) = tUnit tA x := by
  rw [tUnit, tUnit, ← comp1 u, h]
omit [Fintype A] [Fintype B] in
private theorem tLt_map (x y : A) : tLt tB (u x) (u y) = tLt tA x y := by
  rw [tLt, tLt, ← comp2 u, h]
omit [Fintype A] [Fintype B] in
private theorem tRelBit_map (x y : A) : tRelBit tB (u x) (u y) = tRelBit tA x y := by
  rw [tRelBit, tRelBit, ← comp2 u, h]
omit [Fintype A] [Fintype B] in
private theorem tArg_map (x y : A) : tArg tB (u x) (u y) = tArg tA x y := by
  rw [tArg, tArg, ← comp2 u, h]
omit [Fintype A] [Fintype B] in
private theorem tVar_map (x y : A) : tVar tB (u x) (u y) = tVar tA x y := by
  rw [tVar, tVar, ← comp2 u, h]
omit [Fintype A] [Fintype B] in
private theorem tArgBit_map (x y z : A) : tArgBit tB (u x) (u y) (u z) = tArgBit tA x y z := by
  rw [tArgBit, tArgBit, ← comp3 u, h]

omit h in
private theorem card_filter_map (P : B → Bool) (Q : A → Bool) (hPQ : ∀ a, P (u a) = Q a) :
    (Finset.univ.filter fun b => P b).card = (Finset.univ.filter fun a => Q a).card :=
  (Finset.card_equiv u (fun a => by simp [hPQ])).symm

omit h in
private theorem sum_filter_map (P : B → Bool) (Q : A → Bool) (hPQ : ∀ a, P (u a) = Q a)
    (f : B → ℕ) (g : A → ℕ) (hfg : ∀ a, f (u a) = g a) :
    ∑ b ∈ Finset.univ.filter (fun b => P b), f b = ∑ a ∈ Finset.univ.filter (fun a => Q a), g a :=
  (Finset.sum_equiv u (fun a => by simp [hPQ]) (fun a _ => (hfg a).symm)).symm

private theorem rank_map (p : A) : rank tB (u p) = rank tA p :=
  card_filter_map u _ _ fun a => by rw [tIdx_map u h, tLt_map u h]

private theorem num_map {bA : A → Bool} {bB : B → Bool} (hb : ∀ a, bB (u a) = bA a) :
    num tB bB = num tA bA :=
  sum_filter_map u _ _ (fun a => by rw [tIdx_map u h, hb]) _ _ fun a => by rw [rank_map u h]

private theorem rowArity_map {arA : A → Bool} {arB : B → Bool} (har : ∀ a, arB (u a) = arA a) :
    rowArity tB arB = rowArity tA arA :=
  card_filter_map u _ _ fun a => by rw [tIdx_map u h, har]

private theorem mem_rowSlot_map {arA : A → Bool} {arB : B → Bool} (har : ∀ a, arB (u a) = arA a)
    (j : ℕ) (a : A) : u a ∈ rowSlot tB arB j ↔ a ∈ rowSlot tA arA j := by
  simp only [rowSlot, Finset.mem_filter, Finset.mem_univ, true_and, tIdx_map u h, har,
    rank_map u h]

private theorem rowName_map {arA : A → Bool} {arB : B → Bool} (har : ∀ a, arB (u a) = arA a)
    {abA : A → A → Bool} {abB : B → B → Bool} (hab : ∀ a a', abB (u a) (u a') = abA a a')
    (j : ℕ) : rowName tB arB abB j = rowName tA arA abA j :=
  sum_filter_map u _ _ (fun a => by rw [tIdx_map u h, har, rank_map u h]) _ _
    fun a => num_map u h fun a' => hab a a'

private theorem rowIsVar_map {arA : A → Bool} {arB : B → Bool} (har : ∀ a, arB (u a) = arA a)
    {vrA : A → Bool} {vrB : B → Bool} (hvr : ∀ a, vrB (u a) = vrA a) (j : ℕ) :
    rowIsVar tB arB vrB j = rowIsVar tA arA vrA j := by
  unfold rowIsVar
  rw [decide_eq_decide]
  constructor
  · rintro ⟨p, hp, hv⟩
    refine ⟨u.symm p, (mem_rowSlot_map u h har j _).1 (by simpa using hp), ?_⟩
    rw [← hvr]; simpa using hv
  · rintro ⟨a, ha, hv⟩
    exact ⟨u a, (mem_rowSlot_map u h har j a).2 ha, by rw [hvr]; exact hv⟩

private theorem atomOf_map (e : A) : atomOf tB (u e) = atomOf tA e := by
  have har : ∀ a, tArg tB (u e) (u a) = tArg tA e a := tArg_map u h e
  have hab : ∀ a a', tArgBit tB (u e) (u a) (u a') = tArgBit tA e a a' := tArgBit_map u h e
  simp only [atomOf]
  congr 1
  · exact num_map u h (tRelBit_map u h e)
  · rw [rowArity_map u h har]
    congr 1
    funext j
    simp only [argTerm, rowIsVar_map u h har (tVar_map u h e), rowName_map u h har hab]

private theorem factOf_map (e : A) : factOf tB (u e) = factOf tA e := by
  have har : ∀ a, tArg tB (u e) (u a) = tArg tA e a := tArg_map u h e
  have hab : ∀ a a', tArgBit tB (u e) (u a) (u a') = tArgBit tA e a a' := tArgBit_map u h e
  simp only [factOf]
  congr 1
  · exact num_map u h (tRelBit_map u h e)
  · rw [rowArity_map u h har]
    congr 1
    funext j
    exact rowName_map u h har hab j

private theorem decode_k_map (lA : List A) (lB : List B) : (decode tB lB).k = (decode tA lA).k :=
  card_filter_map u _ _ (tUnit_map u h)

private theorem decode_db_map (lA : List A) (lB : List B) :
    (decode tB lB).db = (decode tA lA).db := by
  ext f
  simp only [decode, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨u.symm b, ?_, ?_⟩
    · rw [← tFact_map u h]; simpa using hb
    · rw [← factOf_map u h]; simp
  · rintro ⟨a, ha, rfl⟩
    exact ⟨u a, by rw [tFact_map u h]; exact ha, factOf_map u h a⟩

private theorem decode_query_map (lA : List A) (lB : List B) (hlA : ∀ a, a ∈ lA)
    (hlB : ∀ b, b ∈ lB) : (decode tB lB).query.toFinset = (decode tA lA).query.toFinset := by
  ext x
  simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨b, ⟨-, hb⟩, rfl⟩
    refine ⟨u.symm b, ⟨hlA _, ?_⟩, ?_⟩
    · rw [← tAtom_map u h]; simpa using hb
    · rw [← atomOf_map u h]; simp
  · rintro ⟨a, ⟨-, ha⟩, rfl⟩
    exact ⟨u a, ⟨hlB _, by rw [tAtom_map u h]; exact ha⟩, atomOf_map u h a⟩

end Transport

/-! ## The concrete count depends on the query only through its set of atoms -/

/-- Acyclicity, as a property of a finite set of atoms. -/
private def AcyclicAt (s : Finset Atom) : Prop :=
  ∃ G : SimpleGraph {a // a ∈ s}, G.IsTree ∧
    ∀ α α' β : {a // a ∈ s}, ∀ p : G.Walk α α', p.IsPath → β ∈ p.support →
      α.1.vars ∩ α'.1.vars ⊆ β.1.vars

private theorem isAcyclic_iff (q : CQ) : IsAcyclic q ↔ AcyclicAt q.atoms := Iff.rfl

private theorem satisfies_of_atoms_eq {q q' : CQ} (h : q.atoms = q'.atoms) (S : Database) :
    Satisfies S q → Satisfies S q' := by
  have hv : q.vars = q'.vars := by simp only [CQ.vars, h]
  rintro ⟨g, hg⟩
  refine ⟨fun x => g ⟨x.1, by rw [hv]; exact x.2⟩, fun a ha => ?_⟩
  have h1 := hg a (h ▸ ha)
  convert h1 using 1
  simp only [Atom.image, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun t _ => ?_
  cases t with
  | var x =>
    simp only [Term.image]
    by_cases hx : x ∈ q.vars
    · rw [dite_eq_left hx, dite_eq_left (hv ▸ hx)]
    · rw [dite_eq_right hx, dite_eq_right (hv ▸ hx)]
  | const c => rfl

private theorem countFixedSizeMS_congr {q q' : CQ} (h : q.atoms = q'.atoms) (k : ℕ)
    (D : Database) : countFixedSizeMS q k D = countFixedSizeMS q' k D := by
  have hs : ∀ S, Satisfies S q ↔ Satisfies S q' := fun S =>
    ⟨satisfies_of_atoms_eq h S, satisfies_of_atoms_eq h.symm S⟩
  have hm : ∀ S, IsMinimalSupport q S ↔ IsMinimalSupport q' S := fun S => by
    simp only [IsMinimalSupport, hs]
  unfold countFixedSizeMS minimalSupports
  rw [Finset.filter_congr (p := IsMinimalSupport q) (q := IsMinimalSupport q') (s := D.powerset)
    fun S _ => hm S]

private theorem count_congr {q q' : CQ} (h : q.toFinset = q'.toFinset) (k : ℕ) (D : Database) :
    Problem.count ⟨q, k, D⟩ = Problem.count ⟨q', k, D⟩ := by
  have h' : q.atoms = q'.atoms := h
  have hA : IsAcyclic q ↔ IsAcyclic q' := by rw [isAcyclic_iff, isAcyclic_iff, h']
  have hS : OverCommonSchema q D ↔ OverCommonSchema q' D := by
    simp only [OverCommonSchema, usedSignatures, h']
  simp only [Problem.count, countFixedSizeMS_congr h' k D]
  by_cases h1 : IsAcyclic q ∧ OverCommonSchema q D
  · rw [ite_eq_left h1, ite_eq_left ⟨hA.1 h1.1, hS.1 h1.2⟩]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨hA.2 h2.1, hS.2 h2.2⟩]

private theorem countFixedSizeMS_eq_zero {q : CQ} {k : ℕ} {D : Database} (hk : D.card < k) :
    countFixedSizeMS q k D = 0 := by
  unfold countFixedSizeMS minimalSupports
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hSk
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  have := Finset.card_le_card hS.1
  omega

/-- The database has fewer facts than the size of the instance. -/
theorem card_db_lt_size (i : Instance) : i.db.card < Problem.size i := by
  have h1 : 1 ≤ numSize i.k := le_max_left _ _
  have h2 : i.db.card ≤ ∑ f ∈ i.db, f.size := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun f _ => le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  unfold Problem.size
  omega

/-- The number `k`, capped by the size of the instance. -/
def kCap (i : Instance) : ℕ := min i.k (Problem.size i)

/-- Capping `k` by the size of the instance does not change the count. -/
theorem count_kCap (i : Instance) :
    Problem.count ⟨i.query, kCap i, i.db⟩ = Problem.count i := by
  unfold kCap
  by_cases hk : i.k ≤ Problem.size i
  · rw [min_eq_left hk]
  · have hlt := card_db_lt_size i
    have e1 : countFixedSizeMS i.query (min i.k (Problem.size i)) i.db = 0 :=
      countFixedSizeMS_eq_zero (by omega)
    have e2 : countFixedSizeMS i.query i.k i.db = 0 := countFixedSizeMS_eq_zero (by omega)
    simp only [Problem.count, e1, e2, ite_self]

/-! ## The problem on finite structures -/

/-- Two tables related by an equivalence present instances with the same count. -/
theorem count_decode_map {A B : Type} [Fintype A] [Fintype B] (u : A ≃ B) {tA : Table A}
    {tB : Table B} (h : ∀ n (R : L.Relations n) (x : Fin n → A), tB n R (u ∘ x) = tA n R x)
    (lA : List A) (lB : List B) (hlA : ∀ a, a ∈ lA) (hlB : ∀ b, b ∈ lB) :
    Problem.count (decode tB lB) = Problem.count (decode tA lA) := by
  calc Problem.count (decode tB lB)
      = Problem.count ⟨(decode tB lB).query, (decode tA lA).k, (decode tA lA).db⟩ := by
        rw [← decode_k_map u h lA lB, ← decode_db_map u h lA lB]
    _ = Problem.count (decode tA lA) :=
        count_congr (decode_query_map u h lA lB hlA hlB) _ _

open Classical in
/-- The table of a structure: its relations, decided classically. -/
noncomputable def tableOf (A : Type) [L.Structure A] : Table A :=
  fun _ R x => decide (RelMap R x)

open Classical in
/-- **The problem on finite structures.** On a finite structure, the count of the instance
it presents (`decode`); `0` on infinite structures. -/
noncomputable def problem : CountingProblem L where
  Count A _ :=
    if h : Finite A then
      haveI := Fintype.ofFinite A
      Problem.count (decode (tableOf A) Finset.univ.toList)
    else 0
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := Finite.of_equiv A e.toEquiv
      rw [dite_eq_left hA, dite_eq_left hB]
      let := Fintype.ofFinite A
      let := Fintype.ofFinite B
      refine (count_decode_map e.toEquiv (fun n R x => ?_) _ _ (by simp) (by simp)).symm
      simp only [tableOf, decide_eq_decide]
      exact e.map_rel R x
    · have hB : ¬Finite B := fun hB => hA (Finite.of_equiv B e.symm.toEquiv)
      rw [dite_eq_right hA, dite_eq_right hB]

open Classical in
/-- On a finite structure, `problem` counts the instance presented by any table of it and any
list of its elements. -/
theorem problem_eq (A : Type) [L.Structure A] [Fintype A] (t : Table A)
    (ht : ∀ n (R : L.Relations n) (x : Fin n → A), t n R x = true ↔ RelMap R x)
    (l : List A) (hl : ∀ a, a ∈ l) : problem A = Problem.count (decode t l) := by
  change (if h : Finite A then _ else 0) = _
  rw [dite_eq_left (Finite.of_fintype A)]
  refine @count_decode_map A A _ (Fintype.ofFinite A) (Equiv.refl A) t (tableOf A)
    (fun n R x => ?_) l _ hl (by simp)
  simp only [tableOf]
  rw [Bool.eq_iff_iff, ht]
  simp

/-! ## The encoding -/

/-- The name of a term (a variable or a constant). -/
def termName : Problem.Term → ℕ
  | .var x => x
  | .const c => c

/-- Whether a term is a variable. -/
def termIsVar : Problem.Term → Bool
  | .var _ => true
  | .const _ => false

/-- The number of indices an atom needs: the binary length of its relation name and of the
names of its arguments, and its number of arguments. -/
def atomWidth (a : Atom) : ℕ :=
  max (numSize a.rel) (max a.args.length (a.args.toFinset.sup fun t => numSize (termName t)))

/-- The number of indices a fact needs: the binary length of its relation name and of its
constants, and its number of arguments. -/
def factWidth (f : Fact) : ℕ :=
  max (numSize f.rel) (max f.args.length (f.args.toFinset.sup numSize))

/-- The number of index elements of the encoding: the largest width of an atom or a fact. -/
def width (i : Instance) : ℕ := max (i.query.toFinset.sup atomWidth) (i.db.sup factWidth)

/-- The universe of the encoding of an instance: the indices, one element per entry of the
query list, one element per fact of the database, and `kCap i` units. -/
abbrev Univ (i : Instance) : Type :=
  Fin (width i) ⊕ Fin i.query.length ⊕ {f // f ∈ i.db} ⊕ Fin (kCap i)

/-- What an atom or fact element carries: its relation name, and its arguments as pairs
(is a variable, name); `none` on the other elements. -/
def entry (i : Instance) : Univ i → Option (ℕ × List (Bool × ℕ))
  | .inr (.inl a) =>
    some ((i.query.get a).rel, (i.query.get a).args.map fun t => (termIsVar t, termName t))
  | .inr (.inr (.inl f)) => some (f.1.rel, f.1.args.map fun c => (false, c))
  | _ => none

/-- **The encoder**: the relations of the encoding of an instance. -/
def encRel (i : Instance) : ∀ {n}, L.Relations n → (Fin n → Univ i) → Bool
  | _, .idx, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .atom, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .fact, x => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .unit, x => match x 0 with
    | .inr (.inr (.inr _)) => true
    | _ => false
  | _, .lt, x => match x 0, x 1 with
    | .inl a, .inl b => decide (a < b)
    | _, _ => false
  | _, .relBit, x => match entry i (x 0), x 1 with
    | some (r, _), .inl j => r.testBit j
    | _, _ => false
  | _, .arg, x => match entry i (x 0), x 1 with
    | some (_, l), .inl p => decide (p.1 < l.length)
    | _, _ => false
  | _, .var, x => match entry i (x 0), x 1 with
    | some (_, l), .inl p => (l[p.1]?).any Prod.fst
    | _, _ => false
  | _, .argBit, x => match entry i (x 0), x 1, x 2 with
    | some (_, l), .inl p, .inl j => (l[p.1]?).any fun c => c.2.testBit j
    | _, _, _ => false

/-- The table of the encoder. -/
def encTable (i : Instance) : Table (Univ i) := fun _ R x => encRel i R x

/-! ### Decoding an encoded instance gives it back -/

private theorem lt_two_pow_of_numSize_le {n N : ℕ} (h : numSize n ≤ N) : n < 2 ^ N :=
  lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) h))

private theorem sum_testBit {N w : ℕ} (hw : w < 2 ^ N) :
    ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N => w.testBit (j : ℕ)), 2 ^ (j : ℕ) = w := by
  have hE : BinEnum (fun a b : Fin N => a ≤ b) (fun _ => True) id :=
    ⟨Function.injective_id, fun q => ⟨fun _ => ⟨q, rfl⟩, fun _ => trivial⟩, fun _ _ => Iff.rfl⟩
  have h1 := hE.binNum_eq_sum (fun p => w.testBit p = true)
  rw [hE.binNum_eq_of_testBit w hw _ (fun p => Iff.rfl)] at h1
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1.symm
  simp only [id]
  split_ifs <;> rfl

private theorem filter_inl {α β : Type} [Fintype α] [Fintype β] (P : α ⊕ β → Bool)
    (hP : ∀ b, P (.inr b) = false) :
    Finset.univ.filter (fun x => P x) =
      (Finset.univ.filter fun a => P (.inl a)).map Function.Embedding.inl := by
  ext x
  rcases x with a | b <;> simp [hP]

private theorem card_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun p : Fin N => (p : ℕ) < m).card = m := by
  have : (Finset.univ.filter fun p : Fin N => (p : ℕ) < m).map Fin.valEmbedding =
      Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

section EncDecode

variable (i : Instance)

private theorem tIdx_enc (x : Univ i) : tIdx (encTable i) x = x.isLeft := by
  rcases x with j | a | f | u <;> rfl

private theorem rank_enc (j : Fin (width i)) : rank (encTable i) (.inl j) = j := by
  unfold rank
  rw [filter_inl _ (fun b => by simp [tIdx_enc]), Finset.card_map]
  have : (Finset.univ.filter fun a : Fin (width i) =>
      tIdx (encTable i) (.inl a) && tLt (encTable i) (.inl a) (.inl j)) = Finset.Iio j := by
    ext a
    simp [tIdx_enc, tLt, encTable, encRel]
  rw [this, Fin.card_Iio]

private theorem num_enc {b : Univ i → Bool} {w : ℕ} (hw : w < 2 ^ width i)
    (hb : ∀ j, b (.inl j) = w.testBit j) : num (encTable i) b = w := by
  unfold num
  rw [filter_inl _ (fun y => by simp [tIdx_enc]), Finset.sum_map]
  simp only [Function.Embedding.inl_apply, rank_enc, tIdx_enc, Sum.isLeft_inl, Bool.true_and, hb]
  exact sum_testBit hw

variable {i} {e : Univ i} {r : ℕ} {l : List (Bool × ℕ)}

private theorem tRelBit_enc (he : entry i e = some (r, l)) (j : Fin (width i)) :
    tRelBit (encTable i) e (.inl j) = r.testBit j := by
  simp [tRelBit, encTable, encRel, he]

private theorem tArg_enc (he : entry i e = some (r, l)) (p : Fin (width i)) :
    tArg (encTable i) e (.inl p) = decide (p.1 < l.length) := by
  simp [tArg, encTable, encRel, he]

private theorem tVar_enc (he : entry i e = some (r, l)) (p : Fin (width i)) :
    tVar (encTable i) e (.inl p) = (l[p.1]?).any Prod.fst := by
  simp [tVar, encTable, encRel, he]

private theorem tArgBit_enc (he : entry i e = some (r, l)) (p j : Fin (width i)) :
    tArgBit (encTable i) e (.inl p) (.inl j) = (l[p.1]?).any fun c => c.2.testBit j := by
  simp [tArgBit, encTable, encRel, he]

private theorem rowArity_enc (he : entry i e = some (r, l)) (hl : l.length ≤ width i) :
    rowArity (encTable i) (tArg (encTable i) e) = l.length := by
  unfold rowArity
  rw [filter_inl _ (fun y => by simp [tIdx_enc]), Finset.card_map]
  simp only [tIdx_enc, Sum.isLeft_inl, Bool.true_and, tArg_enc he, decide_eq_true_eq]
  exact card_lt hl

private theorem rowSlot_enc (he : entry i e = some (r, l)) (hl : l.length ≤ width i) (j : ℕ)
    (hj : j < l.length) :
    rowSlot (encTable i) (tArg (encTable i) e) j = {.inl ⟨j, by omega⟩} := by
  ext x
  rcases x with p | y
  · simp only [rowSlot, Finset.mem_filter, Finset.mem_univ, true_and, tIdx_enc, Sum.isLeft_inl,
      tArg_enc he, rank_enc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp [rowSlot, tIdx_enc]

private theorem rowName_enc (he : entry i e = some (r, l)) (hl : l.length ≤ width i)
    (hc : ∀ c ∈ l, c.2 < 2 ^ width i) (j : ℕ) (hj : j < l.length) :
    rowName (encTable i) (tArg (encTable i) e) (tArgBit (encTable i) e) j = l[j].2 := by
  unfold rowName
  rw [rowSlot_enc he hl j hj, Finset.sum_singleton]
  refine num_enc i (hc _ (List.getElem_mem hj)) fun b => ?_
  rw [tArgBit_enc he]
  simp [List.getElem?_eq_getElem hj]

private theorem rowIsVar_enc (he : entry i e = some (r, l)) (hl : l.length ≤ width i) (j : ℕ)
    (hj : j < l.length) :
    rowIsVar (encTable i) (tArg (encTable i) e) (tVar (encTable i) e) j = l[j].1 := by
  unfold rowIsVar
  rw [rowSlot_enc he hl j hj]
  simp [tVar_enc he, List.getElem?_eq_getElem hj]

/-- The term of a pair (is a variable, name). -/
private def mkTerm (c : Bool × ℕ) : Problem.Term := if c.1 then .var c.2 else .const c.2

private theorem atomOf_entry (he : entry i e = some (r, l)) (hr : r < 2 ^ width i)
    (hl : l.length ≤ width i) (hc : ∀ c ∈ l, c.2 < 2 ^ width i) :
    atomOf (encTable i) e = ⟨r, l.map mkTerm⟩ := by
  simp only [atomOf, num_enc i hr (tRelBit_enc he), rowArity_enc he hl, Atom.mk.injEq, true_and]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, argTerm, mkTerm, rowIsVar_enc he hl j h1,
    rowName_enc he hl hc j h1]

private theorem factOf_entry (he : entry i e = some (r, l)) (hr : r < 2 ^ width i)
    (hl : l.length ≤ width i) (hc : ∀ c ∈ l, c.2 < 2 ^ width i) :
    factOf (encTable i) e = ⟨r, l.map Prod.snd⟩ := by
  simp only [factOf, num_enc i hr (tRelBit_enc he), rowArity_enc he hl, Fact.mk.injEq, true_and]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, rowName_enc he hl hc j h1]

end EncDecode

private theorem atomWidth_le_width {i : Instance} {a : Atom} (ha : a ∈ i.query) :
    atomWidth a ≤ width i :=
  le_trans (Finset.le_sup (f := atomWidth) (List.mem_toFinset.2 ha)) (le_max_left _ _)

private theorem factWidth_le_width {i : Instance} {f : Fact} (hf : f ∈ i.db) :
    factWidth f ≤ width i :=
  le_trans (Finset.le_sup (f := factWidth) hf) (le_max_right _ _)

/-- The atom element of index `a` decodes to the `a`-th atom of the query. -/
theorem atomOf_enc (i : Instance) (a : Fin i.query.length) :
    atomOf (encTable i) (.inr (.inl a)) = i.query.get a := by
  have hw := atomWidth_le_width (List.get_mem i.query a)
  rw [atomOf_entry (r := (i.query.get a).rel)
    (l := (i.query.get a).args.map fun t => (termIsVar t, termName t)) rfl
    (lt_two_pow_of_numSize_le (le_trans (le_max_left _ _) hw))
    (by simpa using le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw)]
  · have hid : (mkTerm ∘ fun t => (termIsVar t, termName t)) = id := by
      funext t
      cases t <;> rfl
    rw [List.map_map, hid, List.map_id]
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    exact lt_two_pow_of_numSize_le (le_trans
      (Finset.le_sup (f := fun t => numSize (termName t)) (List.mem_toFinset.2 ht))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)))

/-- The fact element of `f` decodes to `f`. -/
theorem factOf_enc (i : Instance) (f : {f // f ∈ i.db}) :
    factOf (encTable i) (.inr (.inr (.inl f))) = f.1 := by
  have hw := factWidth_le_width f.2
  rw [factOf_entry (r := f.1.rel) (l := f.1.args.map fun c => (false, c)) rfl
    (lt_two_pow_of_numSize_le (le_trans (le_max_left _ _) hw))
    (by simpa using le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw)]
  · rw [List.map_map]
    exact congrArg (Problem.Fact.mk f.1.rel) (List.map_id' _)
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact lt_two_pow_of_numSize_le (le_trans
      (Finset.le_sup (f := numSize) (List.mem_toFinset.2 hx))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)))

private theorem decode_enc_query (i : Instance) (l : List (Univ i)) (hl : ∀ x, x ∈ l) :
    (decode (encTable i) l).query.toFinset = i.query.toFinset := by
  ext x
  simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩
    rcases y with j | a | f | u
    · simp [tAtom, encTable, encRel] at hy
    · rw [atomOf_enc]
      exact List.get_mem _ _
    · simp [tAtom, encTable, encRel] at hy
    · simp [tAtom, encTable, encRel] at hy
  · intro hx
    obtain ⟨a, rfl⟩ := List.get_of_mem hx
    exact ⟨.inr (.inl a), ⟨hl _, rfl⟩, atomOf_enc i a⟩

private theorem decode_enc_db (i : Instance) (l : List (Univ i)) :
    (decode (encTable i) l).db = i.db := by
  ext f
  simp only [decode, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with j | a | g | u
    · simp [tFact, encTable, encRel] at hy
    · simp [tFact, encTable, encRel] at hy
    · rw [factOf_enc]
      exact g.2
    · simp [tFact, encTable, encRel] at hy
  · intro hf
    exact ⟨.inr (.inr (.inl ⟨f, hf⟩)), rfl, factOf_enc i ⟨f, hf⟩⟩

private theorem decode_enc_k (i : Instance) (l : List (Univ i)) :
    (decode (encTable i) l).k = kCap i := by
  simp only [decode, Finset.card_filter, Fintype.sum_sum_type]
  simp [tUnit, encTable, encRel]

/-! ### Size bounds -/

private theorem termSize_eq (t : Problem.Term) : t.size = 1 + numSize (termName t) := by
  cases t <;> rfl

private theorem atomWidth_le_size (a : Atom) : atomWidth a ≤ a.size := by
  have hlen : a.args.length ≤ (a.args.map Problem.Term.size).sum := by
    simpa using List.length_le_sum_of_one_le (a.args.map Problem.Term.size)
      (by simp [termSize_eq])
  have hsup : (a.args.toFinset.sup fun t => numSize (termName t)) ≤
      (a.args.map Problem.Term.size).sum :=
    Finset.sup_le fun t ht => le_trans (by rw [termSize_eq]; omega)
      (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_toFinset.1 ht)))
  unfold atomWidth Atom.size
  exact max_le (Nat.le_add_right _ _)
    (max_le (le_trans hlen (Nat.le_add_left _ _)) (le_trans hsup (Nat.le_add_left _ _)))

private theorem factWidth_le_size (f : Fact) : factWidth f ≤ f.size := by
  have hlen : f.args.length ≤ (f.args.map numSize).sum := by
    simpa using List.length_le_sum_of_one_le (f.args.map numSize)
      (by simp [numSize])
  have hsup : f.args.toFinset.sup numSize ≤ (f.args.map numSize).sum :=
    Finset.sup_le fun c hc =>
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_toFinset.1 hc))
  unfold factWidth Fact.size
  exact max_le (Nat.le_add_right _ _)
    (max_le (le_trans hlen (Nat.le_add_left _ _)) (le_trans hsup (Nat.le_add_left _ _)))

private theorem atomSize_le (a : Atom) :
    a.size ≤ atomWidth a + atomWidth a * (1 + atomWidth a) := by
  have h1 : numSize a.rel ≤ atomWidth a := le_max_left _ _
  have h2 : a.args.length ≤ atomWidth a := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : (a.args.map Problem.Term.size).sum ≤ a.args.length * (1 + atomWidth a) := by
    have := List.sum_le_length_nsmul (a.args.map Problem.Term.size) (1 + atomWidth a) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      rw [termSize_eq]
      have : numSize (termName t) ≤ atomWidth a :=
        le_trans (Finset.le_sup (f := fun t => numSize (termName t)) (List.mem_toFinset.2 ht))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      omega)
    simpa using this
  unfold Atom.size
  have := Nat.mul_le_mul_right (1 + atomWidth a) h2
  omega

private theorem factSize_le (f : Fact) : f.size ≤ factWidth f + factWidth f * factWidth f := by
  have h1 : numSize f.rel ≤ factWidth f := le_max_left _ _
  have h2 : f.args.length ≤ factWidth f := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : (f.args.map numSize).sum ≤ f.args.length * factWidth f := by
    have := List.sum_le_length_nsmul (f.args.map numSize) (factWidth f) (by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact le_trans (Finset.le_sup (f := numSize) (List.mem_toFinset.2 hc))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    simpa using this
  unfold Fact.size
  have := Nat.mul_le_mul_right (factWidth f) h2
  omega

private theorem width_le_size (i : Instance) : width i ≤ Problem.size i := by
  refine max_le (Finset.sup_le fun a ha => ?_) (Finset.sup_le fun f hf => ?_)
  · refine le_trans (atomWidth_le_size a) (le_trans (List.le_sum_of_mem
      (List.mem_map_of_mem (List.mem_toFinset.1 ha))) ?_)
    unfold Problem.size
    omega
  · refine le_trans (factWidth_le_size f) (le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf) ?_)
    unfold Problem.size
    omega

private theorem length_le_size (i : Instance) : i.query.length ≤ Problem.size i := by
  have : i.query.length ≤ (i.query.map Atom.size).sum := by
    simpa using List.length_le_sum_of_one_le (i.query.map Atom.size) (by
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  unfold Problem.size
  omega

private theorem numSize_k_le (i : Instance) : numSize i.k ≤ kCap i + 1 := by
  unfold kCap
  by_cases hk : i.k ≤ Problem.size i
  · rw [min_eq_left hk]
    have : i.k.size ≤ i.k := Nat.size_le.2 Nat.lt_two_pow_self
    unfold numSize
    omega
  · rw [min_eq_right (by omega)]
    have : numSize i.k ≤ Problem.size i := by unfold Problem.size; omega
    omega

private theorem size_le (i : Instance) :
    Problem.size i ≤ (kCap i + 1) +
      (i.query.length + i.db.card) * (width i + width i * (1 + width i)) := by
  have hq : (i.query.map Atom.size).sum ≤
      i.query.length * (width i + width i * (1 + width i)) := by
    have := List.sum_le_length_nsmul (i.query.map Atom.size) (width i + width i * (1 + width i))
      (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have hw := atomWidth_le_width ha
        exact le_trans (atomSize_le a)
          (Nat.add_le_add hw (Nat.mul_le_mul hw (Nat.add_le_add_left hw 1))))
    simpa using this
  have hd : ∑ f ∈ i.db, f.size ≤ i.db.card * (width i + width i * (1 + width i)) := by
    have := Finset.sum_le_card_nsmul i.db Fact.size (width i + width i * (1 + width i)) (by
      intro f hf
      have hw := factWidth_le_width hf
      exact le_trans (factSize_le f)
        (Nat.add_le_add hw (Nat.mul_le_mul hw (le_trans hw (Nat.le_add_left _ _)))))
    simpa using this
  have hk := numSize_k_le i
  unfold Problem.size
  rw [Nat.add_mul]
  omega

private theorem card_univ (i : Instance) :
    Nat.card (Univ i) = width i + (i.query.length + (i.db.card + kCap i)) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum]

/-- **The encoding** of instances: the universe `Univ i`, the relations `encRel i`, and the
two polynomial bounds between `Problem.size` and the size of the universe. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i _ R x => encRel i R x
  card_le := Encoding.linear_bound (c := 4) fun i => by
    rw [card_univ]
    have := width_le_size i
    have := length_le_size i
    have := card_db_lt_size i
    have : kCap i ≤ Problem.size i := min_le_right _ _
    omega
  le_card := ⟨3, 3, fun i => by
    rw [card_univ]
    have h := size_le i
    set c := width i + (i.query.length + (i.db.card + kCap i))
    have h1 : i.query.length + i.db.card ≤ c + 1 := by omega
    have h2 : width i + width i * (1 + width i) ≤ (c + 1) + (c + 1) * (c + 1) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : kCap i + 1 ≤ c + 1 := by omega
    have h5 : (c + 1) * ((c + 1) + (c + 1) * (c + 1)) ≤ 2 * (c + 1) ^ 3 := by
      have : 1 ≤ c + 1 := by omega
      nlinarith
    have h6 : c + 1 ≤ (c + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Encoded instances are well formed -/

private theorem any_getElem?_lt {α : Type} {l : List α} {p : ℕ} {f : α → Bool}
    (h : (l[p]?).any f = true) : p < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

private theorem any_map_getElem?_lt {α β : Type} {l : List α} {p : ℕ} {g : α → β}
    {f : β → Bool} (h : ((l[p]?).map g).any f = true) : p < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

private theorem factOf_congr {A : Type} [Fintype A] (t : Table A) {e e' : A}
    (h1 : ∀ j, tRelBit t e j = tRelBit t e' j) (h2 : ∀ p, tArg t e p = tArg t e' p)
    (h3 : ∀ p j, tArgBit t e p j = tArgBit t e' p j) : factOf t e = factOf t e' := by
  have e1 : tRelBit t e = tRelBit t e' := funext h1
  have e2 : tArg t e = tArg t e' := funext h2
  have e3 : tArgBit t e = tArgBit t e' := funext fun p => funext (h3 p)
  unfold factOf
  rw [e1, e2, e3]

/-- The encoding of an instance satisfies `WFProp`. -/
theorem encoding_wfProp (i : Instance) : WFProp (encoding.Univ i) := by
  have hm : ∀ {n} (R : L.Relations n) (x : Fin n → encoding.Univ i),
      RelMap R x ↔ encRel i R x = true := fun _ _ => Iff.rfl
  simp only [WFProp, FMSIdx, FMSAtom, FMSFact, FMSUnit, FMSLt, FMSRelBit, FMSArg, FMSVar,
    FMSArgBit, hm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | a | f | u) <;> simp [encRel]
  · rintro (j | a | f | u) <;> simp [encRel]
  · rintro (j | x) (k | y) <;> simp [encRel]
  · rintro (j | x) <;> simp [encRel]
  · rintro (j | x) (k | y) (m | z) <;> simp [encRel]
    exact lt_trans
  · rintro (j | x) (k | y) <;> simp [encRel]
    exact (eq_or_ne j k).imp (congrArg _) id
  · rintro (j | a | f | u) (k | y) <;> simp [encRel, entry]
  · rintro (j | a | f | u) (k | y) <;> simp [encRel, entry]
  · rintro (j | a | f | u) (k | y) <;> simp [encRel, entry]
    · exact any_map_getElem?_lt
    · generalize (f : Problem.Fact).args[(k : ℕ)]? = o
      cases o <;> rfl
  · rintro (j | a | f | u) (k | y) (m | z) <;> simp [encRel, entry]
    · exact any_map_getElem?_lt
    · exact any_map_getElem?_lt
  · rintro (j | a | f | u) (k | y) (m | z) <;> simp [encRel, entry]
    · intro h1 h2
      exact lt_trans h2 h1
    · intro h1 h2
      exact lt_trans h2 h1
  · rintro (j | a | f | u) (j' | a' | f' | u') <;> simp [encRel]
    intro h1 h2 h3
    have := factOf_congr (encTable i) (e := .inr (.inr (.inl f))) (e' := .inr (.inr (.inl f')))
      h1 h2 h3
    rw [factOf_enc, factOf_enc] at this
    rw [Subtype.ext this]

/-! ### Faithfulness -/

private theorem count_decode_enc (i : Instance) (l : List (Univ i)) (hl : ∀ x, x ∈ l) :
    Problem.count (decode (encTable i) l) = Problem.count i := by
  have hq := decode_enc_query i l hl
  have hk := decode_enc_k i l
  have hd := decode_enc_db i l
  generalize decode (encTable i) l = d at hq hk hd ⊢
  obtain ⟨q', k', D'⟩ := d
  simp only at hq hk hd
  subst hk hd
  rw [← count_kCap i]
  exact count_congr hq _ _

/-- **Faithfulness**: on every encoded instance, the problem restricted to well-formed
structures returns the count of `Problem.lean`. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := by
  intro i
  have hwf : encoding.Univ i ⊨ wfSentence := (realize_wfSentence _).2 (encoding_wfProp i)
  rw [CountingProblem.restrict_of_realize _ _ _ hwf,
    problem_eq (encoding.Univ i) (encTable i) (fun _ _ _ => Iff.rfl) Finset.univ.toList
      (by simp)]
  exact (count_decode_enc i _ fun x => Finset.mem_toList.2 (Finset.mem_univ x)).symm

/-! ## The decoder -/

instance (S : FinPresentation L) {n : ℕ} (R : L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  decidable_of_iff _ (FinPresentation.relMap_iff S R x).symm

set_option synthInstance.maxSize 2048 in
instance (S : FinPresentation L) : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp FMSIdx FMSAtom FMSFact FMSUnit FMSLt FMSRelBit FMSArg FMSVar FMSArgBit
  infer_instance

/-- **The decoder**: a presented structure that satisfies the well-formedness condition is
read as the instance it presents (`decode`, atoms listed in the order of the elements);
`none` otherwise. -/
def decodePres (S : FinPresentation L) : Option Instance :=
  if WFProp (Fin S.card) then
    some (decode (fun _ R x => S.relBool R x) (List.finRange S.card))
  else none

/-- **The decoding** of well-formed structures: decoded instances have the count of the
structure they come from, and every well-formed structure decodes. -/
def decoding : CountDecoding L wellFormed Problem.count problem where
  dec := decodePres
  sound S i hi := by
    unfold decodePres at hi
    split_ifs at hi
    · obtain rfl := Option.some.inj hi
      exact (problem_eq (Fin S.card) _ (fun _ _ _ => Iff.rfl) _ (List.mem_finRange)).symm
    · exact absurd hi (by simp)
  total S _ hW := by
    have : WFProp (Fin S.card) := (realize_wfSentence _).1 hW
    simp [decodePres, this]

end Spec

/-- **Theorem 6.3, second sentence** (Bienvenu, Figueira, Lafourcade, PODS 2025):
`eval-#^fms_ACQ`, with the query part of the input, is `#P`-hard: every problem of `#P`
reduces to it with one call. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
