import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Theorem 3.1 (Weitzman diversity), stated with `DescriptiveComplexity`

Instances of the decision variant of `DiversityComputation[δ_W]`
(`Problem.Instance`) are encoded as finite structures over the vocabulary
`Spec.L`: one element per element of `S`, one bit position per unit of
`Problem.size`, a linear order `le` (elements of `S` first, then the bit
positions, the place values of the bits being carried by the order), and the
binary digits of every numerator and denominator of the distance table and of
the threshold, with a nullary symbol for the sign of the threshold's numerator.

* `Spec.problem`: the structure, read along the increasing enumeration of its
  elements of `S`, carries a yes-instance (`Problem.IsYes`);
* `Spec.wfSentence` / `Spec.wellFormed`: the first-order well-formedness
  condition (sorts, linear order, typing of the bit relations);
* `Spec.encoding`, `Spec.faithful`: the encoding and its faithfulness;
* `Spec.decoding`: the computable decoding of well-formed structures;
* `MainStatement`: NP-hardness of `Spec.wellFormed ⊓ Spec.problem`.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of Weitzman-diversity instances. -/
fo_language L with wd where
  /-- `pt a`: `a` is an element of the set `S`. -/
  pt : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `le a b`: a linear order. -/
  le : 2
  /-- `num a b p`: the numerator of `d(a, b)` has bit 1 at position `p`. -/
  num : 3
  /-- `den a b p`: the denominator of `d(a, b)` has bit 1 at position `p`. -/
  den : 3
  /-- `thNum p`: the absolute value of the numerator of `th` has bit 1 at `p`. -/
  thNum : 1
  /-- `thDen p`: the denominator of `th` has bit 1 at `p`. -/
  thDen : 1
  /-- `neg`: the numerator of `th` is negative. -/
  neg : 0

section Predicates

variable {A : Type} [(Spec.L).Structure A]

/-- `a` is an element of `S`. -/
def WDPt (a : A) : Prop := RelMap wdPt ![a]
/-- `p` is a bit position. -/
def WDPos (p : A) : Prop := RelMap wdPos ![p]
/-- The order relation `le`. -/
def WDLe (a b : A) : Prop := RelMap wdLe ![a, b]
/-- The numerator of `d(a, b)` has bit 1 at position `p`. -/
def WDNum (a b p : A) : Prop := RelMap wdNum ![a, b, p]
/-- The denominator of `d(a, b)` has bit 1 at position `p`. -/
def WDDen (a b p : A) : Prop := RelMap wdDen ![a, b, p]
/-- The absolute value of the numerator of `th` has bit 1 at position `p`. -/
def WDThNum (p : A) : Prop := RelMap wdThNum ![p]
/-- The denominator of `th` has bit 1 at position `p`. -/
def WDThDen (p : A) : Prop := RelMap wdThDen ![p]

variable (A) in
/-- The numerator of `th` is negative. -/
def WDNeg : Prop := RelMap wdNeg (![] : Fin 0 → A)

end Predicates

/-! ### Well-formedness -/

/-- The well-formedness sentence: every element is either an element of `S`
or a bit position, and not both; `le` is a linear order that puts the
elements of `S` before the bit positions; the bits of the distances relate
two elements of `S` to a bit position; the bits of the threshold are at bit
positions. -/
noncomputable def wfSentence : (Spec.L).Sentence :=
  fo% (∀ x, (wdPt(x) ∨ wdPos(x)) ∧ ¬ (wdPt(x) ∧ wdPos(x))) ∧
    (∀ x, wdLe(x, x)) ∧
    (∀ x y z, wdLe(x, y) ∧ wdLe(y, z) → wdLe(x, z)) ∧
    (∀ x y, wdLe(x, y) ∧ wdLe(y, x) → x ≐ y) ∧
    (∀ x y, wdLe(x, y) ∨ wdLe(y, x)) ∧
    (∀ x y, wdPt(x) ∧ wdPos(y) → wdLe(x, y)) ∧
    (∀ x y z, wdNum(x, y, z) → wdPt(x) ∧ wdPt(y) ∧ wdPos(z)) ∧
    (∀ x y z, wdDen(x, y, z) → wdPt(x) ∧ wdPt(y) ∧ wdPos(z)) ∧
    (∀ x, wdThNum(x) → wdPos(x)) ∧
    (∀ x, wdThDen(x) → wdPos(x))

/-- The meaning of `wfSentence`, as a Lean proposition. -/
def WF (A : Type) [(Spec.L).Structure A] : Prop :=
  (∀ x : A, (WDPt x ∨ WDPos x) ∧ ¬ (WDPt x ∧ WDPos x)) ∧
    IsLinOrd (WDLe (A := A)) ∧
    (∀ x y : A, WDPt x → WDPos y → WDLe x y) ∧
    (∀ x y z : A, WDNum x y z → WDPt x ∧ WDPt y ∧ WDPos z) ∧
    (∀ x y z : A, WDDen x y z → WDPt x ∧ WDPt y ∧ WDPos z) ∧
    (∀ x : A, WDThNum x → WDPos x) ∧
    (∀ x : A, WDThDen x → WDPos x)

private theorem cons3_two {A : Type} (a b c : A) :
    (Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) : Fin 3 → A) 2 = c := rfl

theorem realize_wfSentence {A : Type} [(Spec.L).Structure A] :
    A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, WF, IsLinOrd, WDPt, WDPos, WDLe, WDNum, WDDen, WDThNum,
    WDThDen, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    cons3_two, and_imp, and_assoc]

/-- The structures representing instances. -/
noncomputable def wellFormed : DecisionProblem (Spec.L) := DecisionProblem.ofSentence wfSentence

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [(Spec.L).Structure A]

/-- The numerator of `d(a, b)`, read in binary off the bit positions. -/
noncomputable def numOf (a b : A) : ℕ := binNum WDLe WDPos (WDNum a b)

/-- The denominator of `d(a, b)`, read in binary off the bit positions. -/
noncomputable def denOf (a b : A) : ℕ := binNum WDLe WDPos (WDDen a b)

variable (A) in
open Classical in
/-- The numerator of the threshold: its absolute value read in binary, with
the sign given by `neg`. -/
noncomputable def thNumOf : ℤ :=
  if WDNeg A then -((binNum WDLe WDPos (WDThNum (A := A)) : ℕ) : ℤ)
  else ((binNum WDLe WDPos (WDThNum (A := A)) : ℕ) : ℤ)

variable (A) in
/-- The denominator of the threshold, read in binary. -/
noncomputable def thDenOf : ℕ := binNum WDLe WDPos (WDThDen (A := A))

/-- The concrete instance read off a structure along an enumeration `e` of
the elements of `S`: the distance table indexed by `e`, and the threshold. -/
noncomputable def readInstance {n : ℕ} (e : Fin n → A) : Problem.Instance where
  table := List.ofFn fun r => List.ofFn fun c => (numOf (e r) (e c), denOf (e r) (e c))
  thNum := thNumOf A
  thDen := thDenOf A

variable (A) in
/-- A structure is a yes-instance when its elements of `S` are enumerated in
increasing `le` order by some `e : Fin n → A` (injective, onto the elements
marked `pt`, with `le` agreeing with the order of the indices), and the
instance read along `e` is a yes-instance of `Problem.IsYes`: `S` is nonempty,
the denominators are positive, the table is a metric on `S`, and the Weitzman
diversity of `S` is at least the threshold. -/
def Holds : Prop :=
  ∃ (n : ℕ) (e : Fin n → A), BinEnum WDLe WDPt e ∧ Problem.IsYes (readInstance e)

end Semantics

section Iso

variable {A B : Type} [(Spec.L).Structure A] [(Spec.L).Structure B]

private theorem relMap_equiv₃' (f : A ≃[Spec.L] B) (r : (Spec.L).Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![f a, f b, f c] := by
  have h := StrongHomClass.map_rel f r ![a, b, c]
  have hv : f ∘ ![a, b, c] = ![f a, f b, f c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem readInstance_equiv (f : A ≃[Spec.L] B) {n : ℕ} (e : Fin n → A) :
    readInstance (fun j => f (e j)) = readInstance e := by
  have hle : ∀ a a' : A, WDLe a a' ↔ WDLe (f a) (f a') := fun a a' =>
    relMap_equiv₂ f wdLe a a'
  have hpos : ∀ a : A, WDPos a ↔ WDPos (f a) := fun a => relMap_equiv₁ f wdPos a
  have hnum : ∀ a b c : A, WDNum a b c ↔ WDNum (f a) (f b) (f c) := fun a b c =>
    relMap_equiv₃' f wdNum a b c
  have hden : ∀ a b c : A, WDDen a b c ↔ WDDen (f a) (f b) (f c) := fun a b c =>
    relMap_equiv₃' f wdDen a b c
  have htn : ∀ a : A, WDThNum a ↔ WDThNum (f a) := fun a => relMap_equiv₁ f wdThNum a
  have htd : ∀ a : A, WDThDen a ↔ WDThDen (f a) := fun a => relMap_equiv₁ f wdThDen a
  have hneg : WDNeg A ↔ WDNeg B := by
    have h := StrongHomClass.map_rel f wdNeg (![] : Fin 0 → A)
    have hv : f ∘ (![] : Fin 0 → A) = ![] := funext fun j => j.elim0
    rw [hv] at h
    exact h.symm
  have hnumv : ∀ a b : A, numOf (f a) (f b) = numOf a b := fun a b =>
    (binNum_equiv f.toEquiv hle hpos (hnum a b)).symm
  have hdenv : ∀ a b : A, denOf (f a) (f b) = denOf a b := fun a b =>
    (binNum_equiv f.toEquiv hle hpos (hden a b)).symm
  have htnv : binNum WDLe WDPos (WDThNum (A := B)) = binNum WDLe WDPos (WDThNum (A := A)) :=
    (binNum_equiv f.toEquiv hle hpos htn).symm
  have htdv : thDenOf B = thDenOf A := (binNum_equiv f.toEquiv hle hpos htd).symm
  simp only [readInstance, hnumv, hdenv, htdv, thNumOf]
  congr 1
  by_cases hA : WDNeg A
  · rw [ite_eq_left (hneg.mp hA), ite_eq_left hA, htnv]
  · rw [ite_eq_right (mt hneg.mpr hA), ite_eq_right hA, htnv]

private theorem binEnum_equiv (f : A ≃[Spec.L] B) {n : ℕ} {e : Fin n → A}
    (h : BinEnum WDLe WDPt e) : BinEnum WDLe WDPt (fun j => f (e j)) where
  injective := f.injective.comp h.injective
  posn_iff q := by
    have := (relMap_equiv₁ f wdPt (f.symm q))
    rw [show f (f.symm q) = q from f.apply_symm_apply q] at this
    change WDPt q ↔ _
    rw [← (show WDPt (f.symm q) ↔ WDPt q from this), h.posn_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, by rw [← hp, f.apply_symm_apply]⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, f.symm_apply_apply _⟩
  le_iff p p' := (relMap_equiv₂ f wdLe (e p) (e p')).symm.trans (h.le_iff p p')

private theorem holds_of_equiv (f : A ≃[Spec.L] B) (h : Holds A) : Holds B := by
  obtain ⟨n, e, he, hy⟩ := h
  exact ⟨n, fun j => f (e j), binEnum_equiv f he, by rwa [readInstance_equiv]⟩

end Iso

/-- The decision problem: the structure carries a yes-instance (`Holds`). -/
def problem : DecisionProblem (Spec.L) where
  Holds := fun A _ => Holds A
  iso_invariant := fun f => ⟨holds_of_equiv f, holds_of_equiv f.symm⟩

/-! ### The enumeration of `S` is unique -/

section Unique

variable {A : Type} [(Spec.L).Structure A]

private theorem binEnum_le {m m' : ℕ} {e : Fin m → A} {e' : Fin m' → A}
    (h : BinEnum WDLe WDPt e) (h' : BinEnum WDLe WDPt e') (j : Fin m) :
    ∃ hj : (j : ℕ) < m', e' ⟨j, hj⟩ = e j := by
  obtain ⟨j', hj'⟩ := (h'.posn_iff (e j)).mp ((h.posn_iff _).mpr ⟨j, rfl⟩)
  have hr : (j : ℕ) = j' := by rw [← h.bitRank_eq j, ← h'.bitRank_eq j', hj']
  refine ⟨hr ▸ j'.2, ?_⟩
  rw [hj']
  exact congrArg e' (Fin.ext hr)

/-- Two increasing enumerations of `S` coincide. -/
private theorem binEnum_unique {m m' : ℕ} {e : Fin m → A} {e' : Fin m' → A}
    (h : BinEnum WDLe WDPt e) (h' : BinEnum WDLe WDPt e') :
    readInstance e = readInstance e' := by
  have hmm : m = m' := by
    refine le_antisymm ?_ ?_
    · rcases Nat.eq_zero_or_pos m with h0 | hpos
      · omega
      · obtain ⟨hj, -⟩ := binEnum_le h h' ⟨m - 1, by omega⟩
        simp at hj
        omega
    · rcases Nat.eq_zero_or_pos m' with h0 | hpos
      · omega
      · obtain ⟨hj, -⟩ := binEnum_le h' h ⟨m' - 1, by omega⟩
        simp at hj
        omega
  subst hmm
  have : e' = e := funext fun j => by
    obtain ⟨_, hj⟩ := binEnum_le h h' j
    exact hj
  rw [this]

theorem holds_iff {m : ℕ} {e : Fin m → A} (h : BinEnum WDLe WDPt e) :
    Holds A ↔ Problem.IsYes (readInstance e) := by
  constructor
  · rintro ⟨n, e', he', hy⟩
    rwa [binEnum_unique h he']
  · intro hy
    exact ⟨m, e, h, hy⟩

end Unique

/-! ### The encoding -/

/-- The table is square: each of its `n` rows has length `n`. -/
def squareB (i : Problem.Instance) : Bool := i.table.all fun row => row.length == i.card

/-- The universe of an encoded instance: one element per element of `S`, and
one bit position per unit of the size of the instance. -/
abbrev Univ (i : Problem.Instance) : Type := Fin i.card ⊕ Fin (Problem.size i)

/-- The relations of an encoded instance. The elements of `S` are marked by
`pt` when the table is square, and are left unmarked otherwise. The order puts
the elements of `S` first, then the bit positions, each in index order. The
bit position of index `p` carries bit `p` of each number. -/
def relBool (i : Problem.Instance) {n : ℕ} (R : (Spec.L).Relations n) :
    (Fin n → Univ i) → Bool :=
  match n, R with
  | _, .pt => fun x =>
    match x 0 with
    | .inl _ => squareB i
    | .inr _ => false
  | _, .pos => fun x => (x 0).isRight
  | _, .le => fun x =>
    match x 0, x 1 with
    | .inl a, .inl b => decide (a ≤ b)
    | .inl _, .inr _ => true
    | .inr _, .inl _ => false
    | .inr p, .inr q => decide (p ≤ q)
  | _, .num => fun x =>
    match x 0, x 1, x 2 with
    | .inl a, .inl b, .inr p => (i.entry a b).1.testBit p
    | _, _, _ => false
  | _, .den => fun x =>
    match x 0, x 1, x 2 with
    | .inl a, .inl b, .inr p => (i.entry a b).2.testBit p
    | _, _, _ => false
  | _, .thNum => fun x =>
    match x 0 with
    | .inl _ => false
    | .inr p => i.thNum.natAbs.testBit p
  | _, .thDen => fun x =>
    match x 0 with
    | .inl _ => false
    | .inr p => i.thDen.testBit p
  | _, .neg => fun _ => decide (i.thNum < 0)

private theorem card_le_size (i : Problem.Instance) : i.card ≤ Problem.size i := by
  unfold Problem.size
  omega

/-- The encoding of instances. -/
def encoding : Encoding (Spec.L) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := relBool
  card_le := Encoding.linear_bound (c := 2) fun i => by
    have := card_le_size i
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Encoded instances -/

namespace Enc

variable {i : Problem.Instance}

/-- The universe element of the element `a` of `S`. -/
def ptE (i : Problem.Instance) (a : Fin i.card) : encoding.Univ i := Sum.inl a

/-- The universe element of the bit position `p`. -/
def posE (i : Problem.Instance) (p : Fin (Problem.size i)) : encoding.Univ i := Sum.inr p

theorem elt_cases (q : encoding.Univ i) : (∃ a, q = ptE i a) ∨ ∃ p, q = posE i p := by
  cases q with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr p => exact Or.inr ⟨p, rfl⟩

@[simp] theorem ptE_inj {a b : Fin i.card} : ptE i a = ptE i b ↔ a = b :=
  ⟨fun h => Sum.inl_injective h, fun h => h ▸ rfl⟩

@[simp] theorem posE_inj {p q : Fin (Problem.size i)} : posE i p = posE i q ↔ p = q :=
  ⟨fun h => Sum.inr_injective h, fun h => h ▸ rfl⟩

@[simp] theorem ptE_ne_posE (a : Fin i.card) (p : Fin (Problem.size i)) : ptE i a ≠ posE i p :=
  fun h => by simp [ptE, posE] at h

@[simp] theorem posE_ne_ptE (p : Fin (Problem.size i)) (a : Fin i.card) : posE i p ≠ ptE i a :=
  fun h => by simp [ptE, posE] at h

@[simp] theorem pt_ptE (a : Fin i.card) : WDPt (ptE i a) ↔ squareB i = true := Iff.rfl

@[simp] theorem pt_posE (p : Fin (Problem.size i)) : ¬ WDPt (posE i p) :=
  fun h => Bool.noConfusion h

@[simp] theorem pos_ptE (a : Fin i.card) : ¬ WDPos (ptE i a) := fun h => Bool.noConfusion h

@[simp] theorem pos_posE (p : Fin (Problem.size i)) : WDPos (posE i p) := rfl

@[simp] theorem le_ptE_ptE (a b : Fin i.card) : WDLe (ptE i a) (ptE i b) ↔ a ≤ b :=
  decide_eq_true_iff

@[simp] theorem le_ptE_posE (a : Fin i.card) (p : Fin (Problem.size i)) :
    WDLe (ptE i a) (posE i p) := rfl

@[simp] theorem le_posE_ptE (p : Fin (Problem.size i)) (a : Fin i.card) :
    ¬ WDLe (posE i p) (ptE i a) := fun h => Bool.noConfusion h

@[simp] theorem le_posE_posE (p q : Fin (Problem.size i)) :
    WDLe (posE i p) (posE i q) ↔ p ≤ q := decide_eq_true_iff

@[simp] theorem num_iff (a b : Fin i.card) (p : Fin (Problem.size i)) :
    WDNum (ptE i a) (ptE i b) (posE i p) ↔ (i.entry a b).1.testBit p := Iff.rfl

@[simp] theorem den_iff (a b : Fin i.card) (p : Fin (Problem.size i)) :
    WDDen (ptE i a) (ptE i b) (posE i p) ↔ (i.entry a b).2.testBit p := Iff.rfl

theorem num_typed (x y z : encoding.Univ i) (h : WDNum x y z) :
    (∃ a, x = ptE i a) ∧ (∃ b, y = ptE i b) ∧ ∃ p, z = posE i p := by
  rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases elt_cases z with ⟨c, rfl⟩ | ⟨r, rfl⟩ <;>
    first
    | exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨r, rfl⟩⟩
    | exact absurd h (fun h' => Bool.noConfusion h')

theorem den_typed (x y z : encoding.Univ i) (h : WDDen x y z) :
    (∃ a, x = ptE i a) ∧ (∃ b, y = ptE i b) ∧ ∃ p, z = posE i p := by
  rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases elt_cases z with ⟨c, rfl⟩ | ⟨r, rfl⟩ <;>
    first
    | exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨r, rfl⟩⟩
    | exact absurd h (fun h' => Bool.noConfusion h')

@[simp] theorem thNum_posE (p : Fin (Problem.size i)) :
    WDThNum (posE i p) ↔ i.thNum.natAbs.testBit p := Iff.rfl

@[simp] theorem thNum_ptE (a : Fin i.card) : ¬ WDThNum (ptE i a) := fun h => Bool.noConfusion h

@[simp] theorem thDen_posE (p : Fin (Problem.size i)) :
    WDThDen (posE i p) ↔ i.thDen.testBit p := Iff.rfl

@[simp] theorem thDen_ptE (a : Fin i.card) : ¬ WDThDen (ptE i a) := fun h => Bool.noConfusion h

theorem neg_iff : WDNeg (encoding.Univ i) ↔ i.thNum < 0 := decide_eq_true_iff

theorem posEnum : BinEnum (WDLe (A := encoding.Univ i)) WDPos (posE i) where
  injective _ _ h := posE_inj.mp h
  posn_iff q := by
    rcases elt_cases q with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · simp
    · simp
  le_iff _ _ := le_posE_posE _ _

theorem ptEnum (hsq : squareB i = true) : BinEnum (WDLe (A := encoding.Univ i)) WDPt (ptE i) where
  injective _ _ h := ptE_inj.mp h
  posn_iff q := by
    rcases elt_cases q with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · simp [hsq]
    · simp
  le_iff _ _ := le_ptE_ptE _ _

theorem two_le_size (i : Problem.Instance) : 2 ≤ Problem.size i := by
  unfold Problem.size
  omega

theorem entry_size (i : Problem.Instance) (a b : ℕ) :
    Nat.size (i.entry a b).1 ≤ Problem.size i ∧
      Nat.size (i.entry a b).2 ≤ Problem.size i := by
  have h2 := two_le_size i
  unfold Problem.Instance.entry
  by_cases ha : a < i.table.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < i.table[a].length
    · rw [List.getD_eq_getElem _ _ hb]
      have hrow := List.getElem_mem ha
      have he := List.getElem_mem hb
      have h1 := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun e : ℕ × ℕ => Nat.size e.1 + Nat.size e.2 + 2) he)
      have h3 := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun row : List (ℕ × ℕ) =>
          (row.map (fun e : ℕ × ℕ => Nat.size e.1 + Nat.size e.2 + 2)).sum) hrow)
      unfold Problem.size
      constructor <;> omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
      omega
  · rw [List.getD_eq_default i.table [] (n := a) (by omega)]
    simp
    omega

theorem numOf_ptE (a b : Fin i.card) : numOf (ptE i a) (ptE i b) = (i.entry a b).1 :=
  posEnum.binNum_eq_of_testBit _ (Nat.size_le.mp (entry_size i a b).1) _ fun p => num_iff a b p

theorem denOf_ptE (a b : Fin i.card) : denOf (ptE i a) (ptE i b) = (i.entry a b).2 :=
  posEnum.binNum_eq_of_testBit _ (Nat.size_le.mp (entry_size i a b).2) _ fun p => den_iff a b p

theorem thNumOf_eq : thNumOf (encoding.Univ i) = i.thNum := by
  have hb : Nat.size i.thNum.natAbs ≤ Problem.size i := by
    unfold Problem.size
    omega
  have hv : binNum WDLe WDPos (WDThNum (A := encoding.Univ i)) = i.thNum.natAbs :=
    posEnum.binNum_eq_of_testBit _ (Nat.size_le.mp hb) _ fun p => thNum_posE p
  unfold thNumOf
  rw [hv]
  by_cases hneg : i.thNum < 0
  · rw [ite_eq_left (neg_iff.mpr hneg)]
    omega
  · rw [ite_eq_right (mt neg_iff.mp hneg)]
    omega

theorem thDenOf_eq : thDenOf (encoding.Univ i) = i.thDen := by
  have hb : Nat.size i.thDen ≤ Problem.size i := by
    unfold Problem.size
    omega
  exact posEnum.binNum_eq_of_testBit _ (Nat.size_le.mp hb) _ fun p => thDen_posE p

theorem square_iff : squareB i = true ↔ ∀ row ∈ i.table, row.length = i.card := by
  simp [squareB, List.all_eq_true]

theorem readInstance_ptE (hsq : squareB i = true) : readInstance (ptE i) = i := by
  have hrows := square_iff.mp hsq
  simp only [readInstance, numOf_ptE, denOf_ptE, thNumOf_eq, thDenOf_eq]
  cases i with
  | mk table thNum thDen =>
  congr 1
  apply List.ext_getElem
  · simp [Problem.Instance.card]
  · intro r h1 h2
    rw [List.getElem_ofFn]
    have hlen : table[r].length = table.length := hrows _ (List.getElem_mem h2)
    apply List.ext_getElem
    · simp [Problem.Instance.card, hlen]
    · intro c h3 h4
      rw [List.getElem_ofFn]
      simp [Problem.Instance.entry, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h4]

theorem wf_of_square (hsq : squareB i = true) : WF (encoding.Univ i) := by
  refine ⟨fun x => ?_, ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_,
    fun x y => ?_⟩, fun x y hx hy => ?_, fun x y z h => ?_, fun x y z h => ?_,
    fun x h => ?_, fun x h => ?_⟩
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp [hsq]
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;>
      rcases elt_cases z with ⟨c, rfl⟩ | ⟨r, rfl⟩ <;>
      simp_all only [le_ptE_ptE, le_ptE_posE, le_posE_ptE, le_posE_posE] <;>
      exact le_trans hxy hyz
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;>
      simp_all only [le_ptE_ptE, le_ptE_posE, le_posE_ptE, le_posE_posE, ptE_inj, posE_inj] <;>
      exact le_antisymm hxy hyx
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;>
      simp only [le_ptE_ptE, le_ptE_posE, le_posE_ptE, le_posE_posE, or_true, true_or] <;>
      exact le_total _ _
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases elt_cases y with ⟨b, rfl⟩ | ⟨q, rfl⟩ <;> simp_all
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨p, rfl⟩⟩ := num_typed x y z h
    simp [hsq]
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨p, rfl⟩⟩ := den_typed x y z h
    simp [hsq]
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp_all
  · rcases elt_cases x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp_all

theorem not_wf_of_not_square (hsq : ¬ squareB i = true) : ¬ WF (encoding.Univ i) := by
  rintro ⟨h, -⟩
  have hpos : 0 < i.card := by
    by_contra h0
    have hnil : i.table = [] := List.eq_nil_of_length_eq_zero (by
      unfold Problem.Instance.card at h0
      omega)
    exact hsq (by simp [squareB, hnil])
  rcases (h (ptE i ⟨0, hpos⟩)).1 with h' | h'
  · exact hsq h'
  · exact pos_ptE _ h'

end Enc

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is well formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun i => by
  change Problem.IsYes i ↔ (encoding.Univ i ⊨ wfSentence) ∧ Holds (encoding.Univ i)
  rw [realize_wfSentence]
  by_cases hsq : squareB i = true
  · rw [holds_iff (Enc.ptEnum hsq), Enc.readInstance_ptE hsq]
    exact ⟨fun h => ⟨Enc.wf_of_square hsq, h⟩, And.right⟩
  · refine iff_of_false (fun h => hsq (Enc.square_iff.mpr h.1.2.1)) ?_
    exact fun h => Enc.not_wf_of_not_square hsq h.1

/-! ### The decoding -/

namespace Dec

variable (S : FinPresentation (Spec.L))

instance : DecidablePred (WDPt (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool wdPt ![a] = true))

instance : DecidablePred (WDPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool wdPos ![a] = true))

instance : DecidableRel (WDLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool wdLe ![a, b] = true))

instance (a b : Fin S.card) : DecidablePred (WDNum a b) :=
  fun p => inferInstanceAs (Decidable (S.relBool wdNum ![a, b, p] = true))

instance (a b : Fin S.card) : DecidablePred (WDDen a b) :=
  fun p => inferInstanceAs (Decidable (S.relBool wdDen ![a, b, p] = true))

instance : DecidablePred (WDThNum (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool wdThNum ![a] = true))

instance : DecidablePred (WDThDen (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool wdThDen ![a] = true))

instance : Decidable (WDNeg (Fin S.card)) :=
  inferInstanceAs (Decidable (S.relBool wdNeg ![] = true))

/-- Is the presented order a linear order? -/
def isLinOrdB : Bool :=
  decide (∀ a b c : Fin S.card, WDLe a a ∧ (WDLe a b → WDLe b c → WDLe a c) ∧
    (WDLe a b → WDLe b a → a = b) ∧ (WDLe a b ∨ WDLe b a))

theorem isLinOrdB_iff : isLinOrdB S = true ↔ IsLinOrd (WDLe (A := Fin S.card)) := by
  rw [isLinOrdB, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun a => (h a a a).1, fun a b c => (h a b c).2.1, fun a b => (h a b b).2.2.1,
      fun a b => (h a b b).2.2.2⟩
  · rintro ⟨hr, ht, ha, hto⟩ a b c
    exact ⟨hr a, ht a b c, ha a b, hto a b⟩

/-- The elements of `S`, sorted along the presented order. -/
def points : List (Fin S.card) :=
  ((List.finRange S.card).filter fun a => decide (WDPt a)).mergeSort
    fun a b => decide (WDLe a b)

/-- The rank of a bit position: the number of bit positions below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => WDPos q ∧ WDLe q p ∧ q ≠ p).card

/-- The number whose bits are the bit positions satisfying `b`. -/
def numB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => WDPos p ∧ b p), 2 ^ rankB S p

/-- The instance carried by a presentation, along the sorted elements of `S`. -/
def decInst : Problem.Instance where
  table := List.ofFn fun r => List.ofFn fun c =>
    (numB S (WDNum ((points S).get r) ((points S).get c)),
      numB S (WDDen ((points S).get r) ((points S).get c)))
  thNum :=
    if WDNeg (Fin S.card) then -((numB S WDThNum : ℕ) : ℤ) else ((numB S WDThNum : ℕ) : ℤ)
  thDen := numB S WDThDen

theorem numB_eq (b : Fin S.card → Prop) [DecidablePred b] :
    numB S b = binNum WDLe WDPos b := by
  rw [numB, binNum, show {p | WDPos p ∧ b p} = ↑(Finset.univ.filter fun p => WDPos p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rankB, bitRank, show {q | WDPos q ∧ WDLe q p ∧ q ≠ p}
    = ↑(Finset.univ.filter fun q => WDPos q ∧ WDLe q p ∧ q ≠ p) by ext q; simp,
    Set.ncard_coe_finset]

theorem decInst_eq : decInst S = readInstance (points S).get := by
  simp only [decInst, readInstance, numB_eq, numOf, denOf, thNumOf, thDenOf]
  congr 1
  by_cases h : WDNeg (Fin S.card)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem points_enum (hlin : IsLinOrd (WDLe (A := Fin S.card))) :
    BinEnum WDLe WDPt (points S).get := by
  obtain ⟨hr, ht, ha, hto⟩ := hlin
  have hnd : (points S).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have hsorted : (points S).Pairwise fun a b => decide (WDLe a b) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp_all only [decide_eq_true_eq]
        exact ht a b c hab hbc)
      (fun a b => by simpa using hto a b) _
  refine ⟨List.nodup_iff_injective_get.mp hnd, fun q => ?_, fun p p' => ?_⟩
  · rw [show (∃ p, q = (points S).get p) ↔ q ∈ points S by
      rw [List.mem_iff_get]
      exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩]
    simp [points]
  · constructor
    · intro hle
      by_contra hlt
      have hlt' : p' < p := lt_of_not_ge hlt
      have := hsorted.rel_get_of_lt hlt'
      simp only [decide_eq_true_eq] at this
      have heq := ha _ _ hle this
      exact absurd (List.nodup_iff_injective_get.mp hnd heq) (ne_of_gt hlt')
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · simpa using hsorted.rel_get_of_lt hlt
      · exact hr _

end Dec

/-- The decoder: on a presentation whose order is linear, read the instance
off it along the sorted elements of `S`; otherwise, nothing. -/
def decode (S : FinPresentation (Spec.L)) : Option Problem.Instance :=
  if Dec.isLinOrdB S then some (Dec.decInst S) else none

/-- The decoding of well-formed structures. -/
def decoding : Decoding (Spec.L) wellFormed Problem.IsYes problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split at hi
    · next hlin =>
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      rw [Dec.decInst_eq]
      exact (holds_iff (Dec.points_enum S ((Dec.isLinOrdB_iff S).mp hlin))).symm
    · exact absurd hi (by simp)
  total S _ hW := by
    have hlin := (realize_wfSentence.mp hW).2.1
    unfold decode
    rw [ite_eq_left ((Dec.isLinOrdB_iff S).mpr hlin)]
    rfl

end Spec

/-- Theorem 3.1: the decision variant of `DiversityComputation[δ_W]` is NP-hard. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
