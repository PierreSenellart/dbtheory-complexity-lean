import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Corollary 4 as a statement about finite structures

An instance of `Problem` (two Boolean CQs `φ_s`, `φ_b`) is encoded as a finite structure of
the vocabulary `Spec.L`. The universe consists of

* one element per atom occurrence of `φ_s` (marked `atomS`) and of `φ_b` (marked `atomB`);
* `K` *positions* (marked `pos`), linearly ordered by `lt`; position number `j` (its rank in
  `lt`) serves both as the `j`-th argument slot of an atom and as the bit of weight `2 ^ j`
  of a binary number.

The relation symbol of an atom `e` is the number whose `1`-bits are the positions `j` with
`relBit(e, j)`. The argument of `e` in slot `j` is described by `argVar(e, j)`,
`argConst(e, j)`, `argMars(e, j)` or `argVenus(e, j)` (its kind) and, for a variable or an
ordinary constant, by its index, the number whose `1`-bits are the positions `b` with
`argBit(e, j, b)`.

`Spec.problem` reads a structure as an instance in this way (`Spec.Reads`) and asks whether the
instance read is a yes-instance of `Problem.IsYes`. `Spec.wfSentence` asks that the positions
be linearly ordered by `lt` and that the occupied argument slots of every atom form an initial
segment of the positions; every such structure reads as an instance, computed by
`Spec.decoding`.

Conventions on junk, none of which an encoded instance exhibits: elements may carry several
marks (an element marked both `atomS` and `atomB` is an atom of both queries); a slot carrying
several kinds reads as the first of variable, ordinary constant, ♂, ♀; bits and arguments at
elements that are not positions are not read, nor are the arguments and relation bits of
elements that are not atoms.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of encoded instances: atom occurrences of the two queries, positions with
their order, and the bits and kinds describing the atoms. -/
fo_language L with sp where
  /-- `atomS(e)`: `e` is an atom (occurrence) of `φ_s`. -/
  atomS : 1
  /-- `atomB(e)`: `e` is an atom (occurrence) of `φ_b`. -/
  atomB : 1
  /-- `pos(j)`: `j` is a position (an argument slot, and a bit weight). -/
  pos : 1
  /-- `lt(j, j')`: position `j` comes before position `j'`. -/
  lt : 2
  /-- `relBit(e, j)`: the bit of weight `2 ^ j` of the relation symbol of atom `e` is `1`. -/
  relBit : 2
  /-- `argVar(e, j)`: the argument of atom `e` in slot `j` is a variable. -/
  argVar : 2
  /-- `argConst(e, j)`: the argument of atom `e` in slot `j` is an ordinary constant. -/
  argConst : 2
  /-- `argMars(e, j)`: the argument of atom `e` in slot `j` is the constant ♂. -/
  argMars : 2
  /-- `argVenus(e, j)`: the argument of atom `e` in slot `j` is the constant ♀. -/
  argVenus : 2
  /-- `argBit(e, j, b)`: the bit of weight `2 ^ b` of the index of the argument of atom `e`
  in slot `j` is `1`. -/
  argBit : 3

/-! ### Reading a structure -/

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `e` is an atom of `φ_s`. -/
def AtomS (e : A) : Prop := RelMap spAtomS ![e]
/-- `e` is an atom of `φ_b`. -/
def AtomB (e : A) : Prop := RelMap spAtomB ![e]
/-- `j` is a position. -/
def Pos (j : A) : Prop := RelMap spPos ![j]
/-- Position order. -/
def Lt (j j' : A) : Prop := RelMap spLt ![j, j']
/-- Bit `j` of the relation symbol of `e`. -/
def RelBit (e j : A) : Prop := RelMap spRelBit ![e, j]
/-- The argument of `e` in slot `j` is a variable. -/
def ArgVar (e j : A) : Prop := RelMap spArgVar ![e, j]
/-- The argument of `e` in slot `j` is an ordinary constant. -/
def ArgConst (e j : A) : Prop := RelMap spArgConst ![e, j]
/-- The argument of `e` in slot `j` is ♂. -/
def ArgMars (e j : A) : Prop := RelMap spArgMars ![e, j]
/-- The argument of `e` in slot `j` is ♀. -/
def ArgVenus (e j : A) : Prop := RelMap spArgVenus ![e, j]
/-- Bit `b` of the index of the argument of `e` in slot `j`. -/
def ArgBit (e j b : A) : Prop := RelMap spArgBit ![e, j, b]

/-- Atom `e` has an argument in slot `j`. -/
def HasArg (e j : A) : Prop := ArgVar e j ∨ ArgConst e j ∨ ArgMars e j ∨ ArgVenus e j

/-- The rank of `j`: the number of positions before it. -/
noncomputable def rank (j : A) : ℕ := Set.ncard {z : A | Pos z ∧ Lt z j}

/-- The binary number whose `1`-bits are the positions satisfying `P`, read through their
ranks, is `x`. -/
def CodeIs (P : A → Prop) (x : ℕ) : Prop :=
  ∀ b, x.testBit b = true ↔ ∃ y, Pos y ∧ P y ∧ rank y = b

/-- The argument of atom `e` in slot `j` reads as the term `τ`. The kinds are tried in the
order variable, ordinary constant, ♂, ♀. -/
def TermAt (e j : A) : Problem.Term → Prop
  | .var x => ArgVar e j ∧ CodeIs (ArgBit e j) x
  | .const c => ¬ArgVar e j ∧ ArgConst e j ∧ CodeIs (ArgBit e j) c
  | .mars => ¬ArgVar e j ∧ ¬ArgConst e j ∧ ArgMars e j
  | .venus => ¬ArgVar e j ∧ ¬ArgConst e j ∧ ¬ArgMars e j ∧ ArgVenus e j

/-- The element `e` reads as the atom `a`: its relation symbol is `a.rel`, its occupied slots
have ranks below the arity of `a`, and for every `k` below the arity there is a position of
rank `k`, where `e` has the argument `a.args[k]`. -/
def AtomIs (e : A) (a : Problem.Atom) : Prop :=
  CodeIs (RelBit e) a.rel ∧
  (∀ j, Pos j → HasArg e j → rank j < a.args.length) ∧
  ∀ k (hk : k < a.args.length),
    (∃ j : A, Pos j ∧ rank j = k) ∧ ∀ j : A, Pos j → rank j = k → TermAt e j a.args[k]

end Predicates

/-- The structure `A` reads as the instance `i`: the atoms of `i.phiS` (resp. `i.phiB`) are
exactly those read off the elements marked `atomS` (resp. `atomB`). Only the sets of atoms
of the two lists are constrained, not their order or repetitions. -/
def Reads (A : Type) [Spec.L.Structure A] (i : Problem.Instance) : Prop :=
  (∀ a, a ∈ i.phiS ↔ ∃ e : A, AtomS e ∧ AtomIs e a) ∧
  (∀ a, a ∈ i.phiB ↔ ∃ e : A, AtomB e ∧ AtomIs e a)

/-- The yes-instances on structures: the structure reads as a yes-instance of
`Problem.IsYes`. -/
def Holds (A : Type) [Spec.L.Structure A] : Prop :=
  ∃ i, Reads A i ∧ Problem.IsYes i

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (f : A ≃[Spec.L] B)
include f

private theorem rel1_iso (R : Spec.L.Relations 1) (a : A) : RelMap R ![f a] ↔ RelMap R ![a] := by
  have h := StrongHomClass.map_rel f R ![a]
  have hv : f ∘ ![a] = ![f a] := by
    funext j; fin_cases j; rfl
  rwa [hv] at h

private theorem rel2_iso (R : Spec.L.Relations 2) (a b : A) :
    RelMap R ![f a, f b] ↔ RelMap R ![a, b] := by
  have h := StrongHomClass.map_rel f R ![a, b]
  have hv : f ∘ ![a, b] = ![f a, f b] := by
    funext j; fin_cases j <;> rfl
  rwa [hv] at h

private theorem rel3_iso (R : Spec.L.Relations 3) (a b c : A) :
    RelMap R ![f a, f b, f c] ↔ RelMap R ![a, b, c] := by
  have h := StrongHomClass.map_rel f R ![a, b, c]
  have hv : f ∘ ![a, b, c] = ![f a, f b, f c] := by
    funext j; fin_cases j <;> rfl
  rwa [hv] at h

private theorem exists_iso {Q : B → Prop} : (∃ y, Q y) ↔ ∃ y, Q (f y) :=
  ⟨fun ⟨y, h⟩ => ⟨f.symm y, by simpa using h⟩, fun ⟨y, h⟩ => ⟨_, h⟩⟩

private theorem forall_iso {Q : B → Prop} : (∀ y, Q y) ↔ ∀ y, Q (f y) :=
  ⟨fun h y => h _, fun h y => by simpa using h (f.symm y)⟩

private theorem rank_iso (j : A) : rank (f j) = rank j := by
  unfold rank
  have : {z : B | Pos z ∧ Lt z (f j)} = f '' {z : A | Pos z ∧ Lt z j} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨f.symm z, ⟨?_, ?_⟩, by simp⟩
      · have := (rel1_iso f spPos (f.symm z)).mp; rw [f.apply_symm_apply] at this
        exact this h1
      · have := (rel2_iso f spLt (f.symm z) j).mp; rw [f.apply_symm_apply] at this
        exact this h2
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(rel1_iso f spPos z).mpr h1, (rel2_iso f spLt z j).mpr h2⟩
  rw [this, Set.ncard_image_of_injective _ f.injective]

private theorem codeIs_iso {P : A → Prop} {Q : B → Prop} (h : ∀ y, Q (f y) ↔ P y) (x : ℕ) :
    CodeIs Q x ↔ CodeIs P x := by
  unfold CodeIs
  refine forall_congr' fun b => iff_congr Iff.rfl ?_
  rw [exists_iso f]
  refine exists_congr fun y => ?_
  rw [h, rank_iso f]
  exact and_congr (rel1_iso f spPos y) Iff.rfl

private theorem hasArg_iso (e j : A) : HasArg (f e) (f j) ↔ HasArg e j := by
  unfold HasArg ArgVar ArgConst ArgMars ArgVenus
  simp only [rel2_iso f]

private theorem termAt_iso (e j : A) (τ : Problem.Term) :
    TermAt (f e) (f j) τ ↔ TermAt e j τ := by
  have hb : ∀ y, ArgBit (f e) (f j) (f y) ↔ ArgBit e j y := fun y => rel3_iso f spArgBit e j y
  cases τ <;> simp only [TermAt, ArgVar, ArgConst, ArgMars, ArgVenus, rel2_iso f,
    codeIs_iso f hb]

private theorem atomIs_iso (e : A) (a : Problem.Atom) : AtomIs (f e) a ↔ AtomIs e a := by
  unfold AtomIs
  refine and_congr (codeIs_iso f (P := RelBit e) (Q := RelBit (f e))
    (fun y => rel2_iso f spRelBit e y) _) (and_congr ?_ ?_)
  · rw [forall_iso f]
    refine forall_congr' fun j => ?_
    rw [rank_iso f, hasArg_iso f]
    exact imp_congr (rel1_iso f spPos j) Iff.rfl
  · refine forall_congr' fun k => forall_congr' fun hk => and_congr ?_ ?_
    · rw [exists_iso f]
      refine exists_congr fun j => ?_
      rw [rank_iso f]
      exact and_congr (rel1_iso f spPos j) Iff.rfl
    · rw [forall_iso f]
      refine forall_congr' fun j => ?_
      rw [rank_iso f, termAt_iso f]
      exact imp_congr (rel1_iso f spPos j) Iff.rfl

private theorem reads_iso (i : Problem.Instance) : Reads B i ↔ Reads A i := by
  unfold Reads
  refine and_congr (forall_congr' fun a => iff_congr Iff.rfl ?_)
    (forall_congr' fun a => iff_congr Iff.rfl ?_)
  · rw [exists_iso f]
    exact exists_congr fun e => and_congr (rel1_iso f spAtomS e) (atomIs_iso f e a)
  · rw [exists_iso f]
    exact exists_congr fun e => and_congr (rel1_iso f spAtomB e) (atomIs_iso f e a)

end Iso

/-- The problem on finite structures: the structure reads as a yes-instance. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => Holds A
  iso_invariant := fun f => exists_congr fun i => and_congr (reads_iso f i).symm Iff.rfl

/-! ### The read instance is unique up to the order and repetitions of atoms -/

section Unique

private theorem mem_foldr_union {s : List (Finset ℕ)} {x : ℕ} :
    x ∈ s.foldr (· ∪ ·) ∅ ↔ ∃ t ∈ s, x ∈ t := by
  induction s with
  | nil => simp
  | cons t s ih => simp [ih]

private theorem mem_vars {φ : Problem.CQ} {x : ℕ} :
    x ∈ φ.vars ↔ ∃ a ∈ φ, ∃ t ∈ a.args, x ∈ t.vars := by
  unfold Problem.CQ.vars
  simp only [mem_foldr_union, List.mem_map, exists_exists_and_eq_and]

private theorem apply_congr {φ φ' : Problem.CQ} (h : ∀ a, a ∈ φ ↔ a ∈ φ') {V : Type}
    (D : Problem.Structure V) : φ.apply D = φ'.apply D := by
  have hv : φ.vars = φ'.vars := Finset.ext fun x => by
    simp only [mem_vars]
    exact exists_congr fun a => and_congr (h a) Iff.rfl
  have hs : ∀ g, Problem.Satisfies D g φ ↔ Problem.Satisfies D g φ' := fun g =>
    forall_congr' fun a => imp_congr (h a) Iff.rfl
  unfold Problem.CQ.apply Problem.Hom
  simp only [hs]
  rw [hv]

/-- `Problem.IsYes` only depends on the sets of atoms of the two queries. -/
theorem isYes_congr {i i' : Problem.Instance} (hs : ∀ a, a ∈ i.phiS ↔ a ∈ i'.phiS)
    (hb : ∀ a, a ∈ i.phiB ↔ a ∈ i'.phiB) : Problem.IsYes i ↔ Problem.IsYes i' := by
  unfold Problem.IsYes Problem.UCQ.apply
  simp only [List.map, apply_congr hs, apply_congr hb]

variable {A : Type} [Spec.L.Structure A]

theorem codeIs_unique {P : A → Prop} {x x' : ℕ} (h : CodeIs P x) (h' : CodeIs P x') :
    x = x' :=
  Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.mpr ((h b).trans (h' b).symm)

theorem termAt_hasArg {e j : A} {τ : Problem.Term} (h : TermAt e j τ) : HasArg e j := by
  unfold HasArg
  cases τ <;> simp only [TermAt] at h <;> tauto

theorem termAt_unique {e j : A} {τ τ' : Problem.Term} (h : TermAt e j τ)
    (h' : TermAt e j τ') : τ = τ' := by
  cases τ <;> cases τ' <;> simp only [TermAt] at h h'
  all_goals first
    | rfl
    | (exfalso; tauto)
    | (congr 1; exact codeIs_unique h.2 h'.2)
    | (congr 1; exact codeIs_unique h.2.2 h'.2.2)

theorem atomIs_unique {e : A} {a a' : Problem.Atom} (h : AtomIs e a) (h' : AtomIs e a') :
    a = a' := by
  obtain ⟨hr, hl, ha⟩ := h
  obtain ⟨hr', hl', ha'⟩ := h'
  have hlen : a.args.length = a'.args.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨⟨j, hj, hrk⟩, ht⟩ := ha' _ hlt
      have := hl j hj (termAt_hasArg (ht j hj hrk))
      omega
    · obtain ⟨⟨j, hj, hrk⟩, ht⟩ := ha _ hlt
      have := hl' j hj (termAt_hasArg (ht j hj hrk))
      omega
  obtain ⟨r, args⟩ := a
  obtain ⟨r', args'⟩ := a'
  simp only [Problem.Atom.mk.injEq]
  refine ⟨codeIs_unique hr hr', List.ext_getElem hlen fun k hk hk' => ?_⟩
  obtain ⟨⟨j, hj, hrk⟩, ht⟩ := ha k hk
  exact termAt_unique (ht j hj hrk) ((ha' k hk').2 j hj hrk)

/-- On a structure that reads as `i`, the problem is decided as `i` is. -/
theorem holds_iff_of_reads {i : Problem.Instance} (h : Reads A i) :
    Holds A ↔ Problem.IsYes i :=
  ⟨fun ⟨_, h', hy⟩ => (isYes_congr (fun a => (h'.1 a).trans (h.1 a).symm)
    (fun a => (h'.2 a).trans (h.2 a).symm)).mp hy, fun hy => ⟨i, h, hy⟩⟩

end Unique

/-! ### Well-formedness -/

/-- Well-formedness: `lt` is a strict linear order on the positions, and the slots in which
an atom has an argument form an initial segment of the positions. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  (fo% ∀ y, spPos(y) → ¬ spLt(y, y)) ⊓
  (fo% ∀ x y z, ((((spPos(x) ∧ spPos(y)) ∧ spPos(z)) ∧ spLt(x, y)) ∧ spLt(y, z)) →
    spLt(x, z)) ⊓
  (fo% ∀ x y, spPos(x) ∧ spPos(y) → spLt(x, y) ∨ x ≐ y ∨ spLt(y, x)) ⊓
  (fo% ∀ e y z, ((spPos(y) ∧ spPos(z)) ∧ spLt(y, z)) ∧
    (spArgVar(e, z) ∨ spArgConst(e, z) ∨ spArgMars(e, z) ∨ spArgVenus(e, z)) →
    spArgVar(e, y) ∨ spArgConst(e, y) ∨ spArgMars(e, y) ∨ spArgVenus(e, y))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-- The conditions of `wfSentence`, in Lean terms. -/
structure WF (A : Type) [Spec.L.Structure A] : Prop where
  irrefl : ∀ y : A, Pos y → ¬Lt y y
  trans : ∀ x y z : A, Pos x → Pos y → Pos z → Lt x y → Lt y z → Lt x z
  total : ∀ x y : A, Pos x → Pos y → Lt x y ∨ x = y ∨ Lt y x
  isPrefix : ∀ e y z : A, Pos y → Pos z → Lt y z → HasArg e z → HasArg e y

theorem realize_wfSentence {A : Type} [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨fun y hy => h1 ![y] hy,
      fun x y z hx hy hz hxy hyz => h2 ![x, y, z] ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩,
      fun x y hx hy => h3 ![x, y] ⟨hx, hy⟩,
      fun e y z hy hz hyz he => h4 ![e, y, z] ⟨⟨⟨hy, hz⟩, hyz⟩, he⟩⟩
  · intro w
    exact ⟨⟨⟨fun i => w.irrefl (i 0),
      fun i h => w.trans (i 0) (i 1) (i 2) h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2⟩,
      fun i h => w.total (i 0) (i 1) h.1 h.2⟩,
      fun i h => w.isPrefix (i 0) (i 1) (i 2) h.1.1.1 h.1.1.2 h.1.2 h.2⟩

/-! ### The encoding -/

section Encoding

open Problem

/-- The number of binary digits of the index of a term (`0` for ♂ and ♀). -/
def termWidth : Problem.Term → ℕ
  | .var x => Nat.size x
  | .const c => Nat.size c
  | .mars => 0
  | .venus => 0

/-- The number of positions an atom needs: its arity, the number of binary digits of its
relation symbol, and those of the indices of its arguments. -/
def atomWidth (a : Atom) : ℕ :=
  max a.args.length (max (Nat.size a.rel) ((a.args.map termWidth).foldr max 0))

/-- The number of positions of the encoding: the largest `atomWidth` of an atom of either
query. -/
def width (i : Instance) : ℕ := ((i.phiS ++ i.phiB).map atomWidth).foldr max 0

/-- The universe of the encoding: the atom occurrences of `φ_s`, those of `φ_b`, and the
positions `0, …, width i - 1`. -/
abbrev Univ (i : Instance) : Type := Fin i.phiS.length ⊕ Fin i.phiB.length ⊕ Fin (width i)

/-- The atom an element stands for, if it is an atom occurrence. -/
def atomOf (i : Instance) : Univ i → Option Atom
  | .inl k => some i.phiS[k]
  | .inr (.inl k) => some i.phiB[k]
  | .inr (.inr _) => none

/-- The number of a position. -/
def posOf (i : Instance) : Univ i → Option ℕ
  | .inr (.inr j) => some j.val
  | _ => none

/-- The argument of atom `e` in slot `j`, if any. -/
def argOf (i : Instance) (e j : Univ i) : Option Term :=
  match atomOf i e, posOf i j with
  | some a, some k => a.args[k]?
  | _, _ => none

/-- The index of a variable or of an ordinary constant. -/
def Term.index? : Term → Option ℕ
  | .var x => some x
  | .const c => some c
  | .mars => none
  | .venus => none

/-- `atomS`, computed. -/
def atomSB (i : Instance) (e : Univ i) : Bool :=
  match e with
  | .inl _ => true
  | _ => false

/-- `atomB`, computed. -/
def atomBB (i : Instance) (e : Univ i) : Bool :=
  match e with
  | .inr (.inl _) => true
  | _ => false

/-- `pos`, computed. -/
def posB (i : Instance) (j : Univ i) : Bool := (posOf i j).isSome

/-- `lt`, computed. -/
def ltB (i : Instance) (j j' : Univ i) : Bool :=
  match posOf i j, posOf i j' with
  | some k, some k' => decide (k < k')
  | _, _ => false

/-- `relBit`, computed. -/
def relBitB (i : Instance) (e j : Univ i) : Bool :=
  match atomOf i e, posOf i j with
  | some a, some k => a.rel.testBit k
  | _, _ => false

/-- `argVar`, computed. -/
def argVarB (i : Instance) (e j : Univ i) : Bool :=
  match argOf i e j with
  | some (.var _) => true
  | _ => false

/-- `argConst`, computed. -/
def argConstB (i : Instance) (e j : Univ i) : Bool :=
  match argOf i e j with
  | some (.const _) => true
  | _ => false

/-- `argMars`, computed. -/
def argMarsB (i : Instance) (e j : Univ i) : Bool :=
  match argOf i e j with
  | some .mars => true
  | _ => false

/-- `argVenus`, computed. -/
def argVenusB (i : Instance) (e j : Univ i) : Bool :=
  match argOf i e j with
  | some .venus => true
  | _ => false

/-- `argBit`, computed. -/
def argBitB (i : Instance) (e j b : Univ i) : Bool :=
  match (argOf i e j).bind Term.index?, posOf i b with
  | some x, some k => x.testBit k
  | _, _ => false

/-- The encoder: the relations of the encoded structure of an instance. -/
def relBool (i : Instance) : ∀ {n}, Spec.L.Relations n → (Fin n → Univ i) → Bool
  | _, .atomS => fun x => atomSB i (x 0)
  | _, .atomB => fun x => atomBB i (x 0)
  | _, .pos => fun x => posB i (x 0)
  | _, .lt => fun x => ltB i (x 0) (x 1)
  | _, .relBit => fun x => relBitB i (x 0) (x 1)
  | _, .argVar => fun x => argVarB i (x 0) (x 1)
  | _, .argConst => fun x => argConstB i (x 0) (x 1)
  | _, .argMars => fun x => argMarsB i (x 0) (x 1)
  | _, .argVenus => fun x => argVenusB i (x 0) (x 1)
  | _, .argBit => fun x => argBitB i (x 0) (x 1) (x 2)

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem termWidth_le_size (t : Term) : termWidth t + 1 ≤ t.size := by
  cases t <;> simp [termWidth, Term.size]

private theorem one_le_term_size (t : Term) : 1 ≤ t.size := by
  have := termWidth_le_size t; omega

private theorem atomWidth_le_size (a : Atom) : atomWidth a ≤ a.size := by
  have hlen : a.args.length ≤ (a.args.map Term.size).sum := by
    have := List.length_le_sum_of_one_le (a.args.map Term.size)
      (fun x hx => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact one_le_term_size t)
    simpa using this
  have hterm : (a.args.map termWidth).foldr max 0 ≤ (a.args.map Term.size).sum :=
    foldr_max_le fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact (Nat.le_of_succ_le (termWidth_le_size t)).trans
        (List.le_sum_of_mem (List.mem_map_of_mem ht))
  unfold atomWidth Atom.size
  omega

private theorem one_le_atom_size (a : Atom) : 1 ≤ a.size := by
  unfold Atom.size; omega

private theorem atom_size_le (a : Atom) : a.size ≤ 2 * (atomWidth a + 1) ^ 2 := by
  have hw1 : a.args.length ≤ atomWidth a := le_max_left _ _
  have hw2 : Nat.size a.rel ≤ atomWidth a := (le_max_left _ _).trans (le_max_right _ _)
  have hw3 : ∀ t ∈ a.args, Term.size t ≤ atomWidth a + 1 := fun t ht => by
    have h1 : termWidth t ≤ atomWidth a :=
      (le_foldr_max (List.mem_map_of_mem ht)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    cases t <;> simp only [Term.size, termWidth] at h1 ⊢ <;> omega
  have hsum : (a.args.map Term.size).sum ≤ a.args.length * (atomWidth a + 1) := by
    have := List.sum_le_length_nsmul (a.args.map Term.size) (atomWidth a + 1) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hw3 t ht)
    simpa using this
  have hm : a.args.length * (atomWidth a + 1) ≤ atomWidth a * (atomWidth a + 1) :=
    Nat.mul_le_mul_right _ hw1
  unfold Atom.size
  nlinarith

private theorem cq_size_le (φ : CQ) {W : ℕ} (h : ∀ a ∈ φ, atomWidth a ≤ W) :
    φ.size ≤ φ.length * (2 * (W + 1) ^ 2) := by
  have := List.sum_le_length_nsmul (φ.map Atom.size) (2 * (W + 1) ^ 2) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have := h a ha
    exact (atom_size_le a).trans (by gcongr))
  simpa [CQ.size] using this

private theorem length_le_cq_size (φ : CQ) : φ.length ≤ φ.size := by
  have := List.length_le_sum_of_one_le (φ.map Atom.size) (fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact one_le_atom_size a)
  simpa [CQ.size] using this

private theorem width_le_size (i : Instance) : width i ≤ size i :=
  foldr_max_le fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    refine (atomWidth_le_size a).trans ?_
    unfold size
    rcases List.mem_append.mp ha with ha | ha
    · exact (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans (Nat.le_add_right _ _)
    · exact (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans (Nat.le_add_left _ _)

private theorem atomWidth_le_width {i : Instance} {a : Atom}
    (h : a ∈ i.phiS ∨ a ∈ i.phiB) : atomWidth a ≤ width i :=
  le_foldr_max (List.mem_map_of_mem (List.mem_append.mpr h))

private theorem card_univ (i : Instance) :
    Nat.card (Univ i) = i.phiS.length + i.phiB.length + width i := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The encoding of instances: universe `Univ i`, relations computed by `relBool`. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => relBool i R
  card_le := Encoding.linear_bound (c := 3) fun i => by
    rw [card_univ]
    have h1 := length_le_cq_size i.phiS
    have h2 := length_le_cq_size i.phiB
    have h3 := width_le_size i
    unfold size at h3 ⊢
    omega
  le_card := ⟨2, 3, fun i => by
    rw [card_univ]
    have h1 := cq_size_le i.phiS (W := width i) fun a ha => atomWidth_le_width (Or.inl ha)
    have h2 := cq_size_le i.phiB (W := width i) fun a ha => atomWidth_le_width (Or.inr ha)
    unfold size
    set p := i.phiS.length
    set q := i.phiB.length
    set w := width i
    have : (p + q) * (2 * (w + 1) ^ 2) ≤ 2 * (p + q + w + 1) ^ 3 := by
      have hpq : p + q ≤ p + q + w + 1 := by omega
      have hw : w + 1 ≤ p + q + w + 1 := by omega
      calc (p + q) * (2 * (w + 1) ^ 2) = 2 * ((p + q) * (w + 1) ^ 2) := by ring
        _ ≤ 2 * ((p + q + w + 1) * (p + q + w + 1) ^ 2) := by gcongr
        _ = 2 * (p + q + w + 1) ^ 3 := by ring
    nlinarith⟩

theorem encoding_size : encoding.size = Problem.size := rfl

end Encoding

/-! ### Faithfulness -/

section Faithful

open Problem

variable {i : Instance}

/-- The encoded structure, on `Univ i`. -/
local instance encStr (i : Instance) : Spec.L.Structure (Univ i) := encoding.str i

private theorem atomS_enc (e : Univ i) : AtomS e ↔ atomSB i e = true := Iff.rfl
private theorem atomB_enc (e : Univ i) : AtomB e ↔ atomBB i e = true := Iff.rfl
private theorem pos_enc (y : Univ i) : Pos y ↔ posB i y = true := Iff.rfl
private theorem lt_enc (y z : Univ i) : Lt y z ↔ ltB i y z = true := Iff.rfl
private theorem relBit_enc (e y : Univ i) : RelBit e y ↔ relBitB i e y = true :=
  Iff.rfl
private theorem argVar_enc (e y : Univ i) : ArgVar e y ↔ argVarB i e y = true :=
  Iff.rfl
private theorem argConst_enc (e y : Univ i) :
    ArgConst e y ↔ argConstB i e y = true := Iff.rfl
private theorem argMars_enc (e y : Univ i) : ArgMars e y ↔ argMarsB i e y = true :=
  Iff.rfl
private theorem argVenus_enc (e y : Univ i) :
    ArgVenus e y ↔ argVenusB i e y = true := Iff.rfl
private theorem argBit_enc (e y b : Univ i) :
    ArgBit e y b ↔ argBitB i e y b = true := Iff.rfl

private theorem pos_iff (y : Univ i) :
    Pos y ↔ ∃ j : Fin (width i), y = .inr (.inr j) := by
  rw [pos_enc]
  rcases y with k | k | k <;> simp [posB, posOf]

private theorem rank_enc (j : Fin (width i)) :
    rank (A := Univ i) (.inr (.inr j)) = j := by
  unfold rank
  have : {z : Univ i | Pos z ∧ Lt z (.inr (.inr j))} =
      (fun k : Fin (width i) => (.inr (.inr k) : Univ i)) '' Set.Iio j := by
    ext z
    rcases z with k | k | k <;> simp [pos_enc, lt_enc, posB, ltB, posOf]
  rw [this, Set.ncard_image_of_injective _ (fun a b h => by simpa using h), ← Finset.coe_Iio,
    Set.ncard_coe_finset, Fin.card_Iio]

private theorem codeIs_enc {Q : Univ i → Prop} {x : ℕ} (hx : Nat.size x ≤ width i)
    (hQ : ∀ j : Fin (width i), Q (.inr (.inr j)) ↔ x.testBit j = true) : CodeIs Q x := by
  intro b
  constructor
  · intro hb
    have hlt : b < width i := lt_of_lt_of_le
      (Nat.lt_size.mpr (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hb))) hx
    exact ⟨.inr (.inr ⟨b, hlt⟩), (pos_iff _).mpr ⟨_, rfl⟩, (hQ _).mpr hb, rank_enc _⟩
  · rintro ⟨y, hy, hq, rfl⟩
    obtain ⟨j, rfl⟩ := (pos_iff y).mp hy
    rw [rank_enc]
    exact (hQ j).mp hq

private theorem hasArg_enc (e y : Univ i) :
    HasArg e y ↔ (argOf i e y).isSome = true := by
  simp only [HasArg, argVar_enc, argConst_enc, argMars_enc, argVenus_enc, argVarB, argConstB,
    argMarsB, argVenusB]
  rcases argOf i e y with _ | t
  · simp
  · cases t <;> simp

private theorem argOf_pos {e : Univ i} {a : Atom} (he : atomOf i e = some a)
    (j : Fin (width i)) : argOf i e (.inr (.inr j)) = a.args[j.val]? := by
  simp [argOf, he, posOf]

private theorem atomIs_enc {e : Univ i} {a : Atom} (he : atomOf i e = some a)
    (hw : atomWidth a ≤ width i) : AtomIs e a := by
  have hrel : Nat.size a.rel ≤ width i := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hlen : a.args.length ≤ width i := (le_max_left _ _).trans hw
  have hterm : ∀ t ∈ a.args, termWidth t ≤ width i := fun t ht =>
    ((le_foldr_max (List.mem_map_of_mem ht)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hw
  refine ⟨codeIs_enc hrel fun j => ?_, fun y hy hh => ?_, fun k hk => ⟨?_, fun y hy hr => ?_⟩⟩
  · simp [relBit_enc, relBitB, he, posOf]
  · obtain ⟨j, rfl⟩ := (pos_iff y).mp hy
    rw [rank_enc]
    rw [hasArg_enc, argOf_pos he] at hh
    simpa using hh
  · exact ⟨.inr (.inr ⟨k, lt_of_lt_of_le hk hlen⟩), (pos_iff _).mpr ⟨_, rfl⟩, rank_enc _⟩
  · obtain ⟨j, rfl⟩ := (pos_iff y).mp hy
    rw [rank_enc] at hr
    subst hr
    have hmem : a.args[j.val] ∈ a.args := List.getElem_mem _
    have hargs : argOf i e (.inr (.inr j)) = some a.args[j.val] := by
      rw [argOf_pos he, List.getElem?_eq_getElem hk]
    generalize a.args[j.val] = t at hmem hargs
    have htw := hterm t hmem
    cases t with
    | var x =>
      refine ⟨by simp [argVar_enc, argVarB, hargs], codeIs_enc htw fun b => ?_⟩
      simp [argBit_enc, argBitB, hargs, Term.index?, posOf]
    | const c =>
      refine ⟨by simp [argVar_enc, argVarB, hargs], by simp [argConst_enc, argConstB, hargs],
        codeIs_enc htw fun b => ?_⟩
      simp [argBit_enc, argBitB, hargs, Term.index?, posOf]
    | mars =>
      exact ⟨by simp [argVar_enc, argVarB, hargs], by simp [argConst_enc, argConstB, hargs],
        by simp [argMars_enc, argMarsB, hargs]⟩
    | venus =>
      exact ⟨by simp [argVar_enc, argVarB, hargs], by simp [argConst_enc, argConstB, hargs],
        by simp [argMars_enc, argMarsB, hargs], by simp [argVenus_enc, argVenusB, hargs]⟩

private theorem reads_enc : Reads (Univ i) i := by
  constructor
  · intro a
    constructor
    · intro ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      exact ⟨.inl ⟨k, hk⟩, rfl, atomIs_enc rfl (atomWidth_le_width (Or.inl ha))⟩
    · rintro ⟨e, hs, hat⟩
      rcases e with k | k | k
      · rw [atomIs_unique hat (atomIs_enc rfl (atomWidth_le_width (Or.inl (List.getElem_mem _))))]
        exact List.getElem_mem _
      · simp [atomS_enc, atomSB] at hs
      · simp [atomS_enc, atomSB] at hs
  · intro a
    constructor
    · intro ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      exact ⟨.inr (.inl ⟨k, hk⟩), rfl, atomIs_enc rfl (atomWidth_le_width (Or.inr ha))⟩
    · rintro ⟨e, hs, hat⟩
      rcases e with k | k | k
      · simp [atomB_enc, atomBB] at hs
      · rw [atomIs_unique hat (atomIs_enc rfl (atomWidth_le_width (Or.inr (List.getElem_mem _))))]
        exact List.getElem_mem _
      · simp [atomB_enc, atomBB] at hs

private theorem wf_enc : WF (Univ i) where
  irrefl y hy := by
    obtain ⟨j, rfl⟩ := (pos_iff y).mp hy
    simp [lt_enc, ltB, posOf]
  trans x y z hx hy hz := by
    obtain ⟨j, rfl⟩ := (pos_iff x).mp hx
    obtain ⟨j', rfl⟩ := (pos_iff y).mp hy
    obtain ⟨j'', rfl⟩ := (pos_iff z).mp hz
    simp only [lt_enc, ltB, posOf, decide_eq_true_eq]
    omega
  total x y hx hy := by
    obtain ⟨j, rfl⟩ := (pos_iff x).mp hx
    obtain ⟨j', rfl⟩ := (pos_iff y).mp hy
    simp only [lt_enc, ltB, posOf, decide_eq_true_eq, Sum.inr.injEq, Fin.ext_iff]
    omega
  isPrefix e y z hy hz hyz hh := by
    obtain ⟨j, rfl⟩ := (pos_iff y).mp hy
    obtain ⟨j', rfl⟩ := (pos_iff z).mp hz
    simp only [lt_enc, ltB, posOf, decide_eq_true_eq] at hyz
    rw [hasArg_enc] at hh ⊢
    rcases ha : atomOf i e with _ | a
    · simp [argOf, ha] at hh
    · rw [argOf_pos ha] at hh ⊢
      simp only [isSome_getElem?] at hh ⊢
      omega

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun i =>
  ⟨fun hy => ⟨realize_wfSentence.mpr (wf_enc (i := i)),
      (holds_iff_of_reads (reads_enc (i := i))).mpr hy⟩,
    fun h => (holds_iff_of_reads (reads_enc (i := i))).mp h.2⟩

end Faithful

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- `atomS`, read from a presentation. -/
def dAtomS (e : Fin S.card) : Bool := S.relBool spAtomS ![e]
/-- `atomB`, read from a presentation. -/
def dAtomB (e : Fin S.card) : Bool := S.relBool spAtomB ![e]
/-- `pos`, read from a presentation. -/
def dPos (y : Fin S.card) : Bool := S.relBool spPos ![y]
/-- `lt`, read from a presentation. -/
def dLt (y z : Fin S.card) : Bool := S.relBool spLt ![y, z]
/-- `relBit`, read from a presentation. -/
def dRelBit (e y : Fin S.card) : Bool := S.relBool spRelBit ![e, y]
/-- `argVar`, read from a presentation. -/
def dArgVar (e y : Fin S.card) : Bool := S.relBool spArgVar ![e, y]
/-- `argConst`, read from a presentation. -/
def dArgConst (e y : Fin S.card) : Bool := S.relBool spArgConst ![e, y]
/-- `argMars`, read from a presentation. -/
def dArgMars (e y : Fin S.card) : Bool := S.relBool spArgMars ![e, y]
/-- `argVenus`, read from a presentation. -/
def dArgVenus (e y : Fin S.card) : Bool := S.relBool spArgVenus ![e, y]
/-- `argBit`, read from a presentation. -/
def dArgBit (e y b : Fin S.card) : Bool := S.relBool spArgBit ![e, y, b]
/-- Atom `e` has an argument in slot `y`. -/
def dHasArg (e y : Fin S.card) : Bool :=
  dArgVar S e y || dArgConst S e y || dArgMars S e y || dArgVenus S e y

/-- The rank of a position: the number of positions before it. -/
def dRank (y : Fin S.card) : ℕ := (Finset.univ.filter fun z => dPos S z && dLt S z y).card

/-- The number whose `1`-bits are the ranks of the positions satisfying `P`. -/
def dCode (P : Fin S.card → Bool) : ℕ :=
  ∑ y ∈ Finset.univ.filter (fun y => dPos S y && P y), 2 ^ dRank S y

/-- The term in slot `y` of atom `e`. -/
def dTerm (e y : Fin S.card) : Problem.Term :=
  if dArgVar S e y then .var (dCode S (dArgBit S e y))
  else if dArgConst S e y then .const (dCode S (dArgBit S e y))
  else if dArgMars S e y then .mars
  else .venus

/-- The arity of atom `e`: the number of positions where it has an argument. -/
def dArity (e : Fin S.card) : ℕ := (Finset.univ.filter fun y => dPos S y && dHasArg S e y).card

/-- The (first) position of rank `k`. -/
def dPosOfRank (k : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun y => dPos S y && dRank S y == k

/-- The atom read off the element `e`. -/
def dAtom (e : Fin S.card) : Problem.Atom :=
  ⟨dCode S (dRelBit S e), List.ofFn fun k : Fin (dArity S e) =>
    match dPosOfRank S k with
    | some y => dTerm S e y
    | none => .mars⟩

/-- The well-formedness conditions, checked on a presentation. -/
def dWF : Bool :=
  decide (∀ y, dPos S y = true → dLt S y y = false) &&
  decide (∀ x y z, dPos S x = true → dPos S y = true → dPos S z = true → dLt S x y = true →
      dLt S y z = true → dLt S x z = true) &&
  decide (∀ x y, dPos S x = true → dPos S y = true →
      dLt S x y = true ∨ x = y ∨ dLt S y x = true) &&
  decide (∀ e y z, dPos S y = true → dPos S z = true → dLt S y z = true →
      dHasArg S e z = true → dHasArg S e y = true)

/-- The decoder: on a well-formed presentation, the instance whose `φ_s` (resp. `φ_b`) lists
the atoms read off the elements marked `atomS` (resp. `atomB`), in the order of the elements;
`none` otherwise. -/
def dec : Option Problem.Instance :=
  if dWF S then
    some ⟨((List.finRange S.card).filter (dAtomS S)).map (dAtom S),
      ((List.finRange S.card).filter (dAtomB S)).map (dAtom S)⟩
  else none

variable {S}

private theorem hasArg_d (e y : Fin S.card) : HasArg e y ↔ dHasArg S e y = true := by
  simp only [HasArg, dHasArg, Bool.or_eq_true, or_assoc]
  rfl

private theorem wf_iff_dWF : WF (Fin S.card) ↔ dWF S = true := by
  simp only [dWF, Bool.and_eq_true, decide_eq_true_eq, ← hasArg_d, Bool.eq_false_iff]
  constructor
  · intro w
    exact ⟨⟨⟨w.irrefl, w.trans⟩, w.total⟩, w.isPrefix⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩

private theorem rank_d (y : Fin S.card) : rank y = dRank S y := by
  unfold rank dRank
  have : {z : Fin S.card | Pos z ∧ Lt z y} =
      ↑(Finset.univ.filter fun z => dPos S z && dLt S z y) := by
    ext z
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    rfl
  rw [this, Set.ncard_coe_finset]

section WellFormed

variable (hw : WF (Fin S.card))
include hw

private theorem dRank_lt {y y' : Fin S.card} (hy : Pos y) (hy' : Pos y') (h : Lt y y') :
    dRank S y < dRank S y' := by
  unfold dRank
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
    exact ⟨hz.1, hw.trans z y y' hz.1 hy hy' hz.2 h⟩
  · have hy0 : y ∈ Finset.univ.filter fun z => dPos S z && dLt S z y' := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
      exact ⟨hy, h⟩
    have : y ∈ Finset.univ.filter fun z => dPos S z && dLt S z y := hsub hy0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at this
    exact hw.irrefl y hy this.2

private theorem dRank_inj {y y' : Fin S.card} (hy : Pos y) (hy' : Pos y')
    (h : dRank S y = dRank S y') : y = y' := by
  rcases hw.total y y' hy hy' with hl | he | hl
  · exact absurd h (dRank_lt hw hy hy' hl).ne
  · exact he
  · exact absurd h (dRank_lt hw hy' hy hl).ne'

private theorem codeIs_d {P : Fin S.card → Prop} {Pb : Fin S.card → Bool}
    (hP : ∀ y, P y ↔ Pb y = true) : CodeIs P (dCode S Pb) := by
  intro b
  set G := Finset.univ.filter (fun y => dPos S y && Pb y)
  have hsum : dCode S Pb = ∑ j ∈ G.image (dRank S), 2 ^ j := by
    unfold dCode
    rw [Finset.sum_image]
    intro y hy y' hy' h
    simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bool.and_eq_true] at hy hy'
    exact dRank_inj hw hy.1 hy'.1 h
  rw [hsum, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, rank_d, hP, and_assoc]
  rfl

private theorem dRank_lt_arity {e y : Fin S.card} (hy : Pos y) (h : HasArg e y) :
    dRank S y < dArity S e := by
  unfold dRank dArity
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      ← hasArg_d] at hz ⊢
    exact ⟨hz.1, hw.isPrefix e z y hz.1 hy hz.2 h⟩
  · have hy0 : y ∈ Finset.univ.filter fun z => dPos S z && dHasArg S e z := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, ← hasArg_d]
      exact ⟨hy, h⟩
    have : y ∈ Finset.univ.filter fun z => dPos S z && dLt S z y := hsub hy0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at this
    exact hw.irrefl y hy this.2

private theorem hasArg_of_lt {e y : Fin S.card} (hy : Pos y) (h : dRank S y < dArity S e) :
    HasArg e y := by
  by_contra hn
  refine absurd h (not_lt.mpr (Finset.card_le_card fun z hz => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    ← hasArg_d] at hz ⊢
  refine ⟨hz.1, ?_⟩
  rcases hw.total z y hz.1 hy with hl | rfl | hl
  · exact hl
  · exact absurd hz.2 hn
  · exact absurd (hw.isPrefix e y z hy hz.1 hl hz.2) hn

private theorem exists_rank {e : Fin S.card} {k : ℕ} (hk : k < dArity S e) :
    ∃ y, Pos y ∧ dRank S y = k := by
  set H := Finset.univ.filter fun y => dPos S y && dHasArg S e y
  have hinj : Set.InjOn (dRank S) H := fun y hy y' hy' h => by
    simp only [H, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bool.and_eq_true] at hy hy'
    exact dRank_inj hw hy.1 hy'.1 h
  have hsub : H.image (dRank S) ⊆ Finset.range (dArity S e) := fun j hj => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      ← hasArg_d] at hy
    exact Finset.mem_range.mpr (dRank_lt_arity hw hy.1 hy.2)
  have heq : H.image (dRank S) = Finset.range (dArity S e) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_range, Finset.card_image_of_injOn hinj]; rfl)
  obtain ⟨y, hy, hr⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hk)
  simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hy
  exact ⟨y, hy.1, hr⟩

private theorem dPosOfRank_eq {e : Fin S.card} {k : ℕ} (hk : k < dArity S e) :
    ∃ y, dPosOfRank S k = some y ∧ Pos y ∧ dRank S y = k := by
  unfold dPosOfRank
  rcases h : (List.finRange S.card).find? (fun y => dPos S y && dRank S y == k) with _ | y
  · obtain ⟨y, hy, hr⟩ := exists_rank hw hk
    have := List.find?_eq_none.mp h y (List.mem_finRange y)
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at this
    exact absurd hr (this hy)
  · have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨y, rfl, this⟩

private theorem termAt_dTerm {e y : Fin S.card} (h : HasArg e y) : TermAt e y (dTerm S e y) := by
  have hb : ∀ b, ArgBit e y b ↔ dArgBit S e y b = true := fun _ => Iff.rfl
  rw [hasArg_d] at h
  unfold dTerm
  simp only [dHasArg, Bool.or_eq_true] at h
  split_ifs with h1 h2 h3
  · exact ⟨h1, codeIs_d hw hb⟩
  · exact ⟨h1, h2, codeIs_d hw hb⟩
  · exact ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, h3, ?_⟩
    simp only [h1, h2, h3, Bool.false_eq_true, false_or] at h
    exact h

private theorem atomIs_dAtom (e : Fin S.card) : AtomIs e (dAtom S e) := by
  refine ⟨codeIs_d hw fun _ => Iff.rfl, fun y hy hh => ?_, fun k hk => ?_⟩
  · simp only [dAtom, List.length_ofFn, rank_d]
    exact dRank_lt_arity hw hy hh
  · simp only [dAtom, List.length_ofFn] at hk
    obtain ⟨y', hy', hpy', hry'⟩ := dPosOfRank_eq hw hk
    refine ⟨⟨y', hpy', by rw [rank_d]; exact hry'⟩, fun y hy hr => ?_⟩
    rw [rank_d] at hr
    have hyy : y = y' := dRank_inj hw hy hpy' (hr.trans hry'.symm)
    subst hyy
    simp only [dAtom, List.getElem_ofFn, hy']
    exact termAt_dTerm hw (hasArg_of_lt hw hy (hr ▸ hk))

end WellFormed

private theorem reads_dec {i : Problem.Instance} (hi : i ∈ dec S) : Reads (Fin S.card) i := by
  unfold dec at hi
  split at hi
  · next hwf =>
    have hw := wf_iff_dWF.mpr hwf
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    constructor
    · intro a
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, atomIs_dAtom hw e⟩
      · rintro ⟨e, he, ha⟩
        exact ⟨e, he, atomIs_unique (atomIs_dAtom hw e) ha⟩
    · intro a
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, atomIs_dAtom hw e⟩
      · rintro ⟨e, he, ha⟩
        exact ⟨e, he, atomIs_unique (atomIs_dAtom hw e) ha⟩
  · exact absurd hi (by simp)

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := dec
  sound := fun _ _ hi => (holds_iff_of_reads (reads_dec hi)).symm
  total := fun S _ hW => by
    have := wf_iff_dWF.mp (realize_wfSentence.mp hW)
    simp [dec, this]

end Decoder

end Spec

/-- Corollary 4: deciding `(φ_s ∨ φ_s) ≤^nt_∀ φ_b` for Boolean CQs `φ_s`, `φ_b` is
co-RE-hard, on well-formed encoded instances. -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
