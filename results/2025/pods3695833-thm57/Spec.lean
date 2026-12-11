import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# `DiversityExplicit[δ]` (decision variant) as a problem on finite structures

An instance `(S, k, th = thNum / thDen)` of the decision variant of
`DiversityExplicit[δ]` (`Problem.Instance`, `Problem.IsYes`) is encoded as a finite
structure over the vocabulary `Spec.diversityInst`:

* one `item` element per element of `S`, whose value is written in binary over the bit
  positions by `bit`;
* `Problem.size i` bit positions (`posn`), linearly ordered by `le`, which fixes the place
  values;
* the numerator and the denominator of the threshold, written in binary over the
  positions by `num` and `den`;
* `k`, capped at `|S| + 1`, written in unary as the number of positions marked by `mark`.

`Spec.problem q` reads the instance back from any structure (values of the items,
threshold, size of the marked set) and asks the question of `Problem.IsYes q`.
`Spec.wfSentence q` cuts out the structures that have the shape of an encoding.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- The relational vocabulary of encoded `DiversityExplicit[δ]` instances: the elements
of `S`, the bit positions and their order, the bits of the elements and of the threshold,
and the marked set whose size is `k`. -/
fo_language diversityInst with dv where
  /-- `item a`: `a` stands for an element of the set `S`. -/
  item : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le p p'`: the linear order of the bit positions, which fixes the place values. -/
  le : 2
  /-- `bit a p`: the element `a` of `S` has bit 1 at the position `p`. -/
  bit : 2
  /-- `num p`: the numerator of the threshold has bit 1 at the position `p`. -/
  num : 1
  /-- `den p`: the denominator of the threshold has bit 1 at the position `p`. -/
  den : 1
  /-- `mark p`: the position `p` belongs to the marked set, whose size is `k`. -/
  mark : 1

fo_predicates Spec.diversityInst dv

/-- The vocabulary of the problem for the fixed part `q`: it does not depend on `q`. -/
abbrev L (_q : Problem.Param) : Language := Spec.diversityInst

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Spec.diversityInst.IsRelational)

/-! ### Reading an instance off a structure -/

section Read

variable {A : Type} [Spec.diversityInst.Structure A]

/-- The number written in binary by the element `a` (meaningful when `a` is an item). -/
noncomputable def valueOf (a : A) : ℕ := binNum DVLe DVPosn (DVBit a)

variable (A)

/-- The set `S` read off a structure: the values of its items. -/
def values : Set ℕ := {n | ∃ a : A, DVItem a ∧ valueOf a = n}

/-- The number `k` read off a structure: the size of the marked set. -/
noncomputable def kOf : ℕ := {a : A | DVMark a}.ncard

/-- The numerator of the threshold read off a structure. -/
noncomputable def numOf : ℕ := binNum (DVLe (A := A)) DVPosn DVNum

/-- The denominator of the threshold read off a structure. -/
noncomputable def denOf : ℕ := binNum (DVLe (A := A)) DVPosn DVDen

/-- The question of `Problem.IsYes q`, asked of the instance read off a structure:
`k > 1`, the denominator is non-zero, and some `S' ⊆ S` with `|S'| = k` has
`δ(S') ≥ thNum / thDen`. -/
def Holds (q : Problem.Param) : Prop :=
  1 < kOf A ∧ denOf A ≠ 0 ∧
    ∃ S' : Finset ℕ, (↑S' : Set ℕ) ⊆ values A ∧ S'.card = kOf A ∧
      ((numOf A : ℚ≥0) / (denOf A : ℚ≥0)) ≤ q.δ S'

end Read

section Iso

variable {A B : Type} [Spec.diversityInst.Structure A] [Spec.diversityInst.Structure B]
  (e : A ≃[Spec.diversityInst] B)
include e

private theorem le_iff (a a' : A) : DVLe a a' ↔ DVLe (e a) (e a') :=
  relMap_equiv₂ e dvLe a a'

private theorem posn_iff (a : A) : DVPosn a ↔ DVPosn (e a) := relMap_equiv₁ e dvPosn a

private theorem valueOf_equiv (a : A) : valueOf a = valueOf (e a) :=
  binNum_equiv e.toEquiv (le_iff e) (posn_iff e) fun b => relMap_equiv₂ e dvBit a b

private theorem values_equiv : values A = values B := by
  ext n
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨e a, (relMap_equiv₁ e dvItem a).mp ha, (valueOf_equiv e a).symm⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨e.symm b, (relMap_equiv₁ e dvItem _).mpr (by simpa using (show RelMap dvItem ![b] from hb)), ?_⟩
    rw [valueOf_equiv e]
    simp

private theorem kOf_equiv : kOf A = kOf B :=
  ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₁ e dvMark a

private theorem numOf_equiv : numOf A = numOf B :=
  binNum_equiv e.toEquiv (le_iff e) (posn_iff e) fun a => relMap_equiv₁ e dvNum a

private theorem denOf_equiv : denOf A = denOf B :=
  binNum_equiv e.toEquiv (le_iff e) (posn_iff e) fun a => relMap_equiv₁ e dvDen a

private theorem holds_equiv (q : Problem.Param) : Holds A q ↔ Holds B q := by
  rw [Holds, Holds, values_equiv e, kOf_equiv e, numOf_equiv e, denOf_equiv e]

end Iso

/-! ### The problem -/

/-- `DiversityExplicit[δ]`, decision variant, on finite structures: the instance read off
the structure (`values`, `kOf`, `numOf`, `denOf`) is a yes-instance of `Problem.IsYes q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q
  iso_invariant := fun e => holds_equiv e q

/-! ### Well-formedness -/

/-- Well-formedness: every element is either an item or a position, not both; `le`
relates positions only and is a linear order on them; `bit` relates items to positions;
`num`, `den` and `mark` hold of positions only; and distinct items have distinct bits,
so that they stand for distinct numbers. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ x, (dvItem(x) ∨ dvPosn(x)) ∧ ¬ (dvItem(x) ∧ dvPosn(x))) ∧
      (∀ x y, dvLe(x, y) → dvPosn(x) ∧ dvPosn(y)) ∧
      (∀ x, dvPosn(x) → dvLe(x, x)) ∧
      (∀ x y z, dvLe(x, y) ∧ dvLe(y, z) → dvLe(x, z)) ∧
      (∀ x y, dvLe(x, y) ∧ dvLe(y, x) → x ≐ y) ∧
      (∀ x y, dvPosn(x) ∧ dvPosn(y) → dvLe(x, y) ∨ dvLe(y, x)) ∧
      (∀ x y, dvBit(x, y) → dvItem(x) ∧ dvPosn(y)) ∧
      (∀ x, (dvNum(x) → dvPosn(x)) ∧ (dvDen(x) → dvPosn(x)) ∧ (dvMark(x) → dvPosn(x))) ∧
      (∀ x y, dvItem(x) ∧ dvItem(y) ∧ ¬ x ≐ y → ∃ p, ¬ (dvBit(x, p) ↔ dvBit(y, p)))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The meaning of `wfSentence`, as a plain proposition. -/
def WF (A : Type) [Spec.diversityInst.Structure A] : Prop :=
  (∀ x : A, (DVItem x ∨ DVPosn x) ∧ ¬ (DVItem x ∧ DVPosn x)) ∧
    (∀ x y : A, DVLe x y → DVPosn x ∧ DVPosn y) ∧
    (∀ x : A, DVPosn x → DVLe x x) ∧
    (∀ x y z : A, DVLe x y ∧ DVLe y z → DVLe x z) ∧
    (∀ x y : A, DVLe x y ∧ DVLe y x → x = y) ∧
    (∀ x y : A, DVPosn x ∧ DVPosn y → DVLe x y ∨ DVLe y x) ∧
    (∀ x y : A, DVBit x y → DVItem x ∧ DVPosn y) ∧
    (∀ x : A, (DVNum x → DVPosn x) ∧ (DVDen x → DVPosn x) ∧ (DVMark x → DVPosn x)) ∧
    (∀ x y : A, DVItem x ∧ DVItem y ∧ ¬ x = y → ∃ p, ¬ (DVBit x p ↔ DVBit y p))

/-- `wfSentence` means `WF`. -/
theorem realize_wfSentence (q : Problem.Param) (A : Type) [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Formula.realize_sup, Formula.realize_iff,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun x => h1 ![x], fun x y => h2 ![x, y], fun x => h3 ![x],
      fun x y z => h4 ![x, y, z], fun x y => h5 ![x, y], fun x y => h6 ![x, y],
      fun x y => h7 ![x, y], fun x => h8 ![x], fun x y hxy => ?_⟩
    obtain ⟨p, hp⟩ := h9 ![x, y] hxy
    exact ⟨p 0, hp⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1), fun i => h3 (i 0),
      fun i => h4 (i 0) (i 1) (i 2), fun i => h5 (i 0) (i 1), fun i => h6 (i 0) (i 1),
      fun i => h7 (i 0) (i 1), fun i => h8 (i 0), fun i hi => ?_⟩
    obtain ⟨p, hp⟩ := h9 (i 0) (i 1) hi
    exact ⟨fun _ => p, hp⟩

/-! ### The encoding -/

/-- The universe of the encoding of an instance: one element per element of `S`, and
`Problem.size i` bit positions. -/
abbrev EncUniv (i : Problem.Instance) : Type := {x // x ∈ i.S} ⊕ Fin (Problem.size i)

/-- The number of marked positions: `k`, capped at `|S| + 1`. -/
def kCap (i : Problem.Instance) : ℕ := min i.k (i.S.card + 1)

/-- The relations of the encoding of an instance, as computations. -/
def encRel (i : Problem.Instance) :
    ∀ {n}, Spec.diversityInst.Relations n → (Fin n → EncUniv i) → Bool
  | _, .item, x => (x 0).isLeft
  | _, .posn, x => (x 0).isRight
  | _, .le, x =>
    match x 0, x 1 with
    | Sum.inr p, Sum.inr p' => decide (p ≤ p')
    | _, _ => false
  | _, .bit, x =>
    match x 0, x 1 with
    | Sum.inl a, Sum.inr p => a.1.testBit p.1
    | _, _ => false
  | _, .num, x =>
    match x 0 with
    | Sum.inr p => i.thNum.testBit p.1
    | _ => false
  | _, .den, x =>
    match x 0 with
    | Sum.inr p => i.thDen.testBit p.1
    | _ => false
  | _, .mark, x =>
    match x 0 with
    | Sum.inr p => decide (p.1 < kCap i)
    | _ => false

/-- `|S| + 1` is at most the size of the instance. -/
theorem card_succ_le_size (i : Problem.Instance) : i.S.card + 1 ≤ Problem.size i := by
  have h : i.S.card ≤ i.S.sum fun e => Nat.size e + 1 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
  unfold Problem.size
  omega

/-- Every element of `S` is below `2 ^ size`. -/
theorem lt_two_pow_of_mem {i : Problem.Instance} {e : ℕ} (he : e ∈ i.S) :
    e < 2 ^ Problem.size i := by
  refine Nat.size_le.mp ?_
  have h := Finset.single_le_sum (f := fun e => Nat.size e + 1) (fun _ _ => Nat.zero_le _) he
  unfold Problem.size
  omega

/-- The numerator of the threshold is below `2 ^ size`. -/
theorem thNum_lt (i : Problem.Instance) : i.thNum < 2 ^ Problem.size i := by
  refine Nat.size_le.mp ?_
  unfold Problem.size
  omega

/-- The denominator of the threshold is below `2 ^ size`. -/
theorem thDen_lt (i : Problem.Instance) : i.thDen < 2 ^ Problem.size i := by
  refine Nat.size_le.mp ?_
  unfold Problem.size
  omega

/-- The encoding of `DiversityExplicit[δ]` instances: the elements of `S` and the
threshold in binary over `size` ordered positions, and `min k (|S| + 1)` in unary as the
number of marked positions. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i => encRel i
  card_le := Encoding.linear_bound (c := 2) fun i => by
    have := card_succ_le_size i
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

/-- The declared size of the encoding is `Problem.size`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### The instance read off a structure, against `Problem.IsYes` -/

/-- Whenever a structure reads back as the instance `x`, the abstract question is the
concrete one. -/
theorem isYes_iff_holds (q : Problem.Param) (x : Problem.Instance) (A : Type)
    [Spec.diversityInst.Structure A] (hS : values A = ↑x.S) (hk : kOf A = x.k)
    (hn : numOf A = x.thNum) (hd : denOf A = x.thDen) :
    Problem.IsYes q x ↔ Holds A q := by
  rw [Holds, hS, hk, hn, hd, Problem.IsYes]
  simp only [Finset.coe_subset]

/-- Capping `k` at `|S| + 1` does not change the answer. -/
theorem isYes_kCap (q : Problem.Param) (i : Problem.Instance) :
    Problem.IsYes q i ↔ Problem.IsYes q { i with k := kCap i } := by
  rcases le_or_gt i.k (i.S.card + 1) with h | h
  · have hk : kCap i = i.k := min_eq_left h
    rw [hk]
  · have hk : kCap i = i.S.card + 1 := min_eq_right h.le
    rw [hk]
    refine iff_of_false ?_ ?_
    · rintro ⟨-, -, S', hS', hc, -⟩
      have := Finset.card_le_card hS'
      omega
    · rintro ⟨-, -, S', hS', hc, -⟩
      have := Finset.card_le_card (show S' ⊆ i.S from hS')
      have hc' : S'.card = i.S.card + 1 := hc
      omega

/-! ### The encoded structure -/

section Encoded

variable (q : Problem.Param) (i : Problem.Instance)

/-- The element of an encoded universe standing for an element of `S`. -/
def itemPt (a : {x // x ∈ i.S}) : (encoding q).Univ i := Sum.inl a

/-- The bit position of index `p` of an encoded universe. -/
def posnPt (p : Fin (Problem.size i)) : (encoding q).Univ i := Sum.inr p

/-- Every element of an encoded universe is an item or a position. -/
theorem pt_cases (x : (encoding q).Univ i) :
    (∃ a, x = itemPt q i a) ∨ ∃ p, x = posnPt q i p := by
  cases x with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr p => exact Or.inr ⟨p, rfl⟩

variable {q i}

/-- Distinct indices give distinct positions. -/
theorem posnPt_injective : Function.Injective (posnPt q i) :=
  fun _ _ h => Sum.inr_injective h

@[simp] theorem itemPt_inj {a b : {x // x ∈ i.S}} : itemPt q i a = itemPt q i b ↔ a = b :=
  ⟨fun h => Sum.inl_injective h, fun h => h ▸ rfl⟩

@[simp] theorem posnPt_inj {p p' : Fin (Problem.size i)} :
    posnPt q i p = posnPt q i p' ↔ p = p' :=
  ⟨fun h => Sum.inr_injective h, fun h => h ▸ rfl⟩

@[simp] theorem itemPt_ne_posnPt (a : {x // x ∈ i.S}) (p : Fin (Problem.size i)) :
    itemPt q i a ≠ posnPt q i p := fun h => by simp [itemPt, posnPt] at h

@[simp] theorem posnPt_ne_itemPt (p : Fin (Problem.size i)) (a : {x // x ∈ i.S}) :
    posnPt q i p ≠ itemPt q i a := fun h => by simp [itemPt, posnPt] at h

@[simp] theorem item_itemPt (a : {x // x ∈ i.S}) : DVItem (itemPt q i a) := rfl

@[simp] theorem item_posnPt (p : Fin (Problem.size i)) : ¬ DVItem (posnPt q i p) :=
  fun h => Bool.noConfusion h

@[simp] theorem posn_itemPt (a : {x // x ∈ i.S}) : ¬ DVPosn (itemPt q i a) :=
  fun h => Bool.noConfusion h

@[simp] theorem posn_posnPt (p : Fin (Problem.size i)) : DVPosn (posnPt q i p) := rfl

@[simp] theorem le_posnPt_posnPt (p p' : Fin (Problem.size i)) :
    DVLe (posnPt q i p) (posnPt q i p') ↔ p ≤ p' := decide_eq_true_iff

@[simp] theorem le_itemPt (a : {x // x ∈ i.S}) (y : (encoding q).Univ i) :
    ¬ DVLe (itemPt q i a) y := by
  rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p, rfl⟩ <;> exact fun h => Bool.noConfusion h

@[simp] theorem le_posnPt_itemPt (p : Fin (Problem.size i)) (a : {x // x ∈ i.S}) :
    ¬ DVLe (posnPt q i p) (itemPt q i a) := fun h => Bool.noConfusion h

@[simp] theorem bit_itemPt_posnPt (a : {x // x ∈ i.S}) (p : Fin (Problem.size i)) :
    DVBit (itemPt q i a) (posnPt q i p) ↔ a.1.testBit p.1 := Iff.rfl

@[simp] theorem bit_itemPt_itemPt (a b : {x // x ∈ i.S}) :
    ¬ DVBit (itemPt q i a) (itemPt q i b) := fun h => Bool.noConfusion h

@[simp] theorem bit_posnPt (p : Fin (Problem.size i)) (y : (encoding q).Univ i) :
    ¬ DVBit (posnPt q i p) y := by
  rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩ <;> exact fun h => Bool.noConfusion h

@[simp] theorem num_posnPt (p : Fin (Problem.size i)) :
    DVNum (posnPt q i p) ↔ i.thNum.testBit p.1 := Iff.rfl

@[simp] theorem num_itemPt (a : {x // x ∈ i.S}) : ¬ DVNum (itemPt q i a) :=
  fun h => Bool.noConfusion h

@[simp] theorem den_posnPt (p : Fin (Problem.size i)) :
    DVDen (posnPt q i p) ↔ i.thDen.testBit p.1 := Iff.rfl

@[simp] theorem den_itemPt (a : {x // x ∈ i.S}) : ¬ DVDen (itemPt q i a) :=
  fun h => Bool.noConfusion h

@[simp] theorem mark_posnPt (p : Fin (Problem.size i)) :
    DVMark (posnPt q i p) ↔ p.1 < kCap i := decide_eq_true_iff

@[simp] theorem mark_itemPt (a : {x // x ∈ i.S}) : ¬ DVMark (itemPt q i a) :=
  fun h => Bool.noConfusion h

/-- The bit positions of an encoded universe are enumerated in increasing order by
`posnPt`. -/
theorem binEnum : BinEnum (DVLe (A := (encoding q).Univ i)) DVPosn (posnPt q i) where
  injective := posnPt_injective
  posn_iff x := by
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · simp
    · simp
  le_iff _ _ := le_posnPt_posnPt _ _

/-- The value of an item is the element of `S` it stands for. -/
@[simp] theorem valueOf_itemPt (a : {x // x ∈ i.S}) : valueOf (itemPt q i a) = a.1 :=
  binEnum.binNum_eq_of_testBit a.1 (lt_two_pow_of_mem a.2) _ fun p => by simp

/-- The set read off an encoded structure is `S`. -/
theorem values_encoding : values ((encoding q).Univ i) = ↑i.S := by
  ext n
  simp only [values, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · rw [valueOf_itemPt]
      exact a.2
    · exact absurd hx (item_posnPt p)
  · intro hn
    exact ⟨itemPt q i ⟨n, hn⟩, item_itemPt _, valueOf_itemPt _⟩

/-- The size of the marked set of an encoded structure is `min k (|S| + 1)`. -/
theorem kOf_encoding : kOf ((encoding q).Univ i) = kCap i := by
  have hset : {x : (encoding q).Univ i | DVMark x} = posnPt q i '' initSeg _ (kCap i) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, initSeg]
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · simp
    · simp
  have hle : kCap i ≤ Problem.size i :=
    le_trans (min_le_right _ _) (card_succ_le_size i)
  rw [kOf, hset, Set.ncard_image_of_injective _ posnPt_injective, ncard_initSeg _ _ hle]

/-- The numerator read off an encoded structure is `thNum`. -/
theorem numOf_encoding : numOf ((encoding q).Univ i) = i.thNum :=
  binEnum.binNum_eq_of_testBit _ (thNum_lt i) _ fun p => by simp

/-- The denominator read off an encoded structure is `thDen`. -/
theorem denOf_encoding : denOf ((encoding q).Univ i) = i.thDen :=
  binEnum.binNum_eq_of_testBit _ (thDen_lt i) _ fun p => by simp

/-- Encoded structures are well-formed. -/
theorem wf_encoding : WF ((encoding q).Univ i) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun x h => ?_, fun x y z h => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_, fun x => ?_, fun x y h => ?_⟩
  · rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact absurd h (le_itemPt a y)
    · rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
      · exact absurd h (le_posnPt_itemPt p b)
      · simp
  · rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact absurd h (posn_itemPt a)
    · simp
  · obtain ⟨h1, h2⟩ := h
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact absurd h1 (le_itemPt a y)
    rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
    · exact absurd h1 (le_posnPt_itemPt p b)
    rcases pt_cases q i z with ⟨c, rfl⟩ | ⟨p'', rfl⟩
    · exact absurd h2 (le_posnPt_itemPt p' c)
    simp only [le_posnPt_posnPt] at h1 h2 ⊢
    exact le_trans h1 h2
  · obtain ⟨h1, h2⟩ := h
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact absurd h1 (le_itemPt a y)
    rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
    · exact absurd h1 (le_posnPt_itemPt p b)
    simp only [le_posnPt_posnPt, posnPt_inj] at h1 h2 ⊢
    exact le_antisymm h1 h2
  · obtain ⟨h1, h2⟩ := h
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact absurd h1 (posn_itemPt a)
    rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
    · exact absurd h2 (posn_itemPt b)
    simp only [le_posnPt_posnPt]
    exact le_total p p'
  · rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
      · exact absurd h (bit_itemPt_itemPt a b)
      · simp
    · exact absurd h (bit_posnPt p y)
  · rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · obtain ⟨h1, h2, h3⟩ := h
    rcases pt_cases q i x with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · rcases pt_cases q i y with ⟨b, rfl⟩ | ⟨p', rfl⟩
      · have hab : a.1 ≠ b.1 := fun hab => h3 (by rw [Subtype.ext hab])
        obtain ⟨j, hj⟩ : ∃ j, a.1.testBit j ≠ b.1.testBit j := by
          by_contra hne
          push Not at hne
          exact hab (Nat.eq_of_testBit_eq hne)
        have hjs : j < Problem.size i := by
          by_contra hjs
          push Not at hjs
          have ha := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (lt_two_pow_of_mem a.2) (Nat.pow_le_pow_right (by omega) hjs))
          have hb := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (lt_two_pow_of_mem b.2) (Nat.pow_le_pow_right (by omega) hjs))
          exact hj (ha.trans hb.symm)
        refine ⟨posnPt q i ⟨j, hjs⟩, ?_⟩
        simp only [bit_itemPt_posnPt]
        intro hiff
        exact hj (Bool.eq_iff_iff.mpr hiff)
      · exact absurd h2 (item_posnPt p')
    · exact absurd h1 (item_posnPt p)

end Encoded

/-- **The encoding is faithful**: an instance is a yes-instance exactly when its encoding
is well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun i => by
  rw [DecisionProblem.min_holds]
  have hW : wellFormed q ((encoding q).Univ i) :=
    (realize_wfSentence q _).mpr wf_encoding
  rw [and_iff_right hW, isYes_kCap]
  exact isYes_iff_holds q _ _ values_encoding kOf_encoding numOf_encoding denOf_encoding

/-! ### The decoding -/

section Decoder

variable {q : Problem.Param} (P : FinPresentation (L q))

/-- The rank of a position of a presentation, as a computation. -/
def rankB (p : Fin P.card) : ℕ :=
  (Finset.univ.filter fun r =>
    P.relBool dvPosn ![r] = true ∧ P.relBool dvLe ![r, p] = true ∧ r ≠ p).card

/-- The number written in binary by a set of positions of a presentation, as a
computation. -/
def numB (b : Fin P.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => P.relBool dvPosn ![p] = true ∧ b p = true),
    2 ^ rankB P p

/-- `rankB` is the library's `bitRank`. -/
theorem rankB_eq (p : Fin P.card) :
    rankB P p = bitRank (DVLe (A := Fin P.card)) DVPosn p := by
  rw [rankB, bitRank, ← Set.ncard_coe_finset]
  congr 1
  ext r
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

/-- `numB` is the library's `binNum`. -/
theorem numB_eq (b : Fin P.card → Bool) :
    numB P b = binNum (DVLe (A := Fin P.card)) DVPosn (fun p => b p = true) := by
  rw [numB, binNum, show {p : Fin P.card | DVPosn p ∧ b p = true}
    = ↑(Finset.univ.filter fun p => P.relBool dvPosn ![p] = true ∧ b p = true) by
      ext p; simp only [Finset.coe_filter, Finset.mem_univ, true_and]; rfl,
    finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [rankB_eq]

/-- The decoder: the values of the items, the size of the marked set, and the two
numbers of the threshold, read off a presentation. -/
def decode (P : FinPresentation (L q)) : Option Problem.Instance :=
  some
    { S := (Finset.univ.filter fun a => P.relBool dvItem ![a] = true).image
        fun a => numB P fun p => P.relBool dvBit ![a, p]
      k := (Finset.univ.filter fun a => P.relBool dvMark ![a] = true).card
      thNum := numB P fun p => P.relBool dvNum ![p]
      thDen := numB P fun p => P.relBool dvDen ![p] }

/-- The decoded instance is decided as the presented structure is. -/
theorem decode_sound (P : FinPresentation (L q)) (x : Problem.Instance) (hx : x ∈ decode P) :
    Problem.IsYes q x ↔ problem q (Fin P.card) := by
  rw [decode, Option.mem_def, Option.some.injEq] at hx
  subst hx
  refine isYes_iff_holds q _ _ ?_ ?_ (numB_eq P fun p => P.relBool dvNum ![p]).symm
    (numB_eq P fun p => P.relBool dvDen ![p]).symm
  · ext n
    simp only [values, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image]
    refine exists_congr fun a => and_congr Iff.rfl ?_
    rw [numB_eq]
    rfl
  · rw [kOf, ← Set.ncard_coe_finset]
    congr 1
    ext a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rfl

end Decoder

/-- **The computable decoding** of presented structures into concrete instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := fun _ _ _ => rfl

end Spec

/-- Theorem 5.7: for some monotone, efficiently computable diversity function `δ` extending
an ultrametric, the decision variant of `DiversityExplicit[δ]` is NP-hard. -/
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
