import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# `PREC⟨rSum⟩` under the uniform distribution on `{0,1}^m`, on finite structures

A two-row rational matrix `M` is encoded as a finite structure with one element per column
and one element per bit position. The universe is linearly ordered (by `le`), which fixes
the place values of the bit positions. Each column carries, for each of the two rows, the sign of its
entry (`neg1`, `neg2`), the binary digits of the absolute value of the numerator
(`num1`, `num2`) and the binary digits of the denominator (`den1`, `den2`).

The counting problem `Spec.problem` counts the sets `S` of columns such that the sum of the
first-row entries over `S` is at most the sum of the second-row entries over `S`: a set of
columns is a weight vector `u ∈ {0,1}^m`, and the first row precedes the second row in the
`rSum` ranking of `M ∘ u` exactly when its sum is at most that of the second row.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The relational vocabulary of encoded two-row matrices: columns, bit positions, a linear
order, and for each of the two rows the sign, the numerator bits and the
denominator bits of the entry of each column. -/
fo_language L with ps where
  /-- `col x`: `x` is a column of the matrix. -/
  col : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le p q`: a linear order; on the bit positions, it gives their place values. -/
  le : 2
  /-- `neg1 x`: the first-row entry of column `x` is negative. -/
  neg1 : 1
  /-- `num1 x p`: the absolute value of the numerator of the first-row entry of column `x`
  has bit 1 at position `p`. -/
  num1 : 2
  /-- `den1 x p`: the denominator of the first-row entry of column `x` has bit 1 at
  position `p`. -/
  den1 : 2
  /-- `neg2 x`: the second-row entry of column `x` is negative. -/
  neg2 : 1
  /-- `num2 x p`: the absolute value of the numerator of the second-row entry of column `x`
  has bit 1 at position `p`. -/
  num2 : 2
  /-- `den2 x p`: the denominator of the second-row entry of column `x` has bit 1 at
  position `p`. -/
  den2 : 2

fo_predicates Spec.L ps

/-! ### The semantics -/

section Semantics

variable {A : Type} [Spec.L.Structure A]

open Classical in
/-- The rational number written by a sign, a set of numerator bits and a set of
denominator bits: `± num / den`, the bits read in binary along the order of the positions.
A zero denominator gives `0`, as division by zero does in `ℚ`. -/
noncomputable def ratOf (neg : Prop) (num den : A → Prop) : ℚ :=
  (if neg then -1 else 1) * ((binNum (PSLe (A := A)) PSPosn num : ℕ) : ℚ) /
    ((binNum (PSLe (A := A)) PSPosn den : ℕ) : ℚ)

/-- The first-row entry of a column. -/
noncomputable def entry1 (x : A) : ℚ := ratOf (PSNeg1 x) (PSNum1 x) (PSDen1 x)

/-- The second-row entry of a column. -/
noncomputable def entry2 (x : A) : ℚ := ratOf (PSNeg2 x) (PSNum2 x) (PSDen2 x)

variable (A) in
/-- A set `S` of columns (a weight vector, the columns of weight `1`) is counted when the sum
of the first-row entries over `S` is at most the sum of the second-row entries over `S`, i.e.
when the first row precedes the second one in the `rSum` ranking of the weighted matrix. -/
def Counted (S : A → Prop) : Prop :=
  (∀ x, S x → PSCol x) ∧ (∑ᶠ x ∈ {x | S x}, entry1 x) ≤ ∑ᶠ x ∈ {x | S x}, entry2 x

end Semantics

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

theorem ratOf_equiv (e : A ≃[Spec.L] B) {neg neg' : Prop} {num den : A → Prop}
    {num' den' : B → Prop} (hneg : neg ↔ neg') (hnum : ∀ p, num p ↔ num' (e p))
    (hden : ∀ p, den p ↔ den' (e p)) : ratOf neg num den = ratOf neg' num' den' := by
  have hle : ∀ a a' : A, PSLe a a' ↔ PSLe (e a) (e a') := fun a a' =>
    relMap_equiv₂ e psLe a a'
  have hposn : ∀ a : A, PSPosn a ↔ PSPosn (e a) := fun a => relMap_equiv₁ e psPosn a
  unfold ratOf
  rw [binNum_equiv e.toEquiv hle hposn hnum, binNum_equiv e.toEquiv hle hposn hden,
    propext hneg]

theorem entry1_equiv (e : A ≃[Spec.L] B) (x : A) : entry1 (e x) = entry1 x :=
  (ratOf_equiv e (relMap_equiv₁ e psNeg1 x) (fun p => relMap_equiv₂ e psNum1 x p)
    (fun p => relMap_equiv₂ e psDen1 x p)).symm

theorem entry2_equiv (e : A ≃[Spec.L] B) (x : A) : entry2 (e x) = entry2 x :=
  (ratOf_equiv e (relMap_equiv₁ e psNeg2 x) (fun p => relMap_equiv₂ e psNum2 x p)
    (fun p => relMap_equiv₂ e psDen2 x p)).symm

theorem finsum_equiv (e : A ≃[Spec.L] B) (S : A → Prop) (g : A → ℚ) (g' : B → ℚ)
    (hg : ∀ x, g' (e x) = g x) :
    (∑ᶠ y ∈ {y | S (e.toEquiv.symm y)}, g' y) = ∑ᶠ x ∈ {x | S x}, g x := by
  refine (finsum_mem_eq_of_bijOn e.toEquiv ?_ fun a _ => (hg a).symm).symm
  refine ⟨fun a ha => ?_, e.toEquiv.injective.injOn,
    fun b hb => ⟨e.toEquiv.symm b, hb, e.toEquiv.apply_symm_apply b⟩⟩
  simpa using ha

theorem counted_equiv (e : A ≃[Spec.L] B) (S : A → Prop) :
    Counted A S ↔ Counted B (fun y => S (e.toEquiv.symm y)) := by
  unfold Counted
  rw [finsum_equiv e S entry1 entry1 (entry1_equiv e),
    finsum_equiv e S entry2 entry2 (entry2_equiv e)]
  refine and_congr ⟨fun h y hy => ?_, fun h x hx => ?_⟩ Iff.rfl
  · have := (relMap_equiv₁ e psCol (e.toEquiv.symm y)).mp (h _ hy)
    rwa [show e (e.toEquiv.symm y) = y from e.toEquiv.apply_symm_apply y] at this
  · have := h (e x) (show S (e.toEquiv.symm (e.toEquiv x)) by rwa [Equiv.symm_apply_apply])
    exact (relMap_equiv₁ e psCol x).mpr this

end Iso

/-- **The counting problem**: the number of sets `S` of columns such that the first-row
entries sum over `S` to at most the second-row entries. On an encoded matrix `M` with `m`
columns, this is the number of weight vectors `u ∈ {0,1}^m` such that the first row precedes
the second row in the `rSum` ranking of `M ∘ u`. -/
noncomputable def problem : CountingProblem Spec.L where
  Count := fun A _ => Nat.card {S : A → Prop // Counted A S}
  iso_invariant := fun {_ _} _ _ e =>
    Nat.card_congr ((e.toEquiv.arrowCongr (Equiv.refl Prop)).subtypeEquiv fun S =>
      counted_equiv e S)

/-! ### Well-formedness -/

/-- The well-formedness condition: `le` is a linear order; every element is either a column
or a bit position, and not both; signs are only attached to columns; numerator and
denominator bits only relate a column to a bit position; and every column has a nonzero
denominator in each row (some denominator bit is set). -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (((∀ x, psLe(x, x)) ∧ ∀ x y z, psLe(x, y) → psLe(y, z) → psLe(x, z)) ∧
      (∀ x y, psLe(x, y) → psLe(y, x) → x ≐ y) ∧ ∀ x y, psLe(x, y) ∨ psLe(y, x)) ∧
    (∀ x, psCol(x) ↔ ¬psPosn(x)) ∧
    (∀ x, (psNeg1(x) → psCol(x)) ∧ (psNeg2(x) → psCol(x))) ∧
    (∀ x p, (psNum1(x, p) → psCol(x) ∧ psPosn(p)) ∧ (psDen1(x, p) → psCol(x) ∧ psPosn(p)) ∧
      (psNum2(x, p) → psCol(x) ∧ psPosn(p)) ∧ (psDen2(x, p) → psCol(x) ∧ psPosn(p))) ∧
    (∀ x, psCol(x) → (∃ p, psDen1(x, p)) ∧ ∃ p, psDen2(x, p))

/-- Well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

section WF

variable (A : Type) [Spec.L.Structure A]

/-- The well-formedness condition, as a Lean proposition. -/
def WF : Prop :=
  IsLinOrd (PSLe (A := A)) ∧ (∀ x : A, PSCol x ↔ ¬PSPosn x) ∧
    (∀ x : A, (PSNeg1 x → PSCol x) ∧ (PSNeg2 x → PSCol x)) ∧
    (∀ x p : A, (PSNum1 x p → PSCol x ∧ PSPosn p) ∧ (PSDen1 x p → PSCol x ∧ PSPosn p) ∧
      (PSNum2 x p → PSCol x ∧ PSPosn p) ∧ (PSDen2 x p → PSCol x ∧ PSPosn p)) ∧
    (∀ x : A, PSCol x → (∃ p, PSDen1 x p) ∧ ∃ p, PSDen2 x p)

theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  rw [wfSentence, WF, IsLinOrd, Sentence.Realize]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_iff, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  refine and_congr ?_ (and_congr ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
    (and_congr ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
      (and_congr ⟨fun h x p => h ![x, p], fun h i => h (i 0) (i 1)⟩ ?_)))
  · rw [and_assoc]
    exact and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
      (and_congr ⟨fun h a b c => h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩
        (and_congr ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩
          ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩))
  · constructor
    · intro h x hx
      obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := h (fun _ => x) hx
      exact ⟨⟨f 0, hf⟩, ⟨g 0, hg⟩⟩
    · intro h i hi
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h (i 0) hi
      exact ⟨⟨fun _ => p, hp⟩, ⟨fun _ => q, hq⟩⟩

end WF

/-! ### The encoding -/

/-- The universe of an encoded instance: one element per column, then `size + 1` bit
positions, enough for the binary digits of every numerator and denominator. -/
abbrev EncUniv (I : Problem.Instance) : Type :=
  Fin (Problem.numCols I) ⊕ Fin (Problem.size I + 1)

/-- The encoded order: the columns in index order, then the bit positions in index order. -/
def leAt (I : Problem.Instance) : EncUniv I → EncUniv I → Bool
  | Sum.inl j, Sum.inl j' => decide (j ≤ j')
  | Sum.inl _, Sum.inr _ => true
  | Sum.inr _, Sum.inl _ => false
  | Sum.inr p, Sum.inr p' => decide (p ≤ p')

/-- The sign of the entry of row `r` of a column: is it negative? -/
def negAt (I : Problem.Instance) (r : Fin 2) : EncUniv I → Bool
  | Sum.inl j => decide (Problem.matrix I r j < 0)
  | Sum.inr _ => false

/-- The binary digit, at a bit position, of the absolute value of the numerator of the entry
of row `r` of a column. -/
def numAt (I : Problem.Instance) (r : Fin 2) : EncUniv I → EncUniv I → Bool
  | Sum.inl j, Sum.inr p => (Problem.matrix I r j).num.natAbs.testBit p
  | _, _ => false

/-- The binary digit, at a bit position, of the denominator of the entry of row `r` of a
column. -/
def denAt (I : Problem.Instance) (r : Fin 2) : EncUniv I → EncUniv I → Bool
  | Sum.inl j, Sum.inr p => (Problem.matrix I r j).den.testBit p
  | _, _ => false

theorem length_le_sum (l : List (ℚ × ℚ)) :
    l.length ≤ (l.map fun c => Problem.ratSize c.1 + Problem.ratSize c.2 + 1).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem numCols_le_size (I : Problem.Instance) : Problem.numCols I ≤ Problem.size I :=
  length_le_sum I

/-- **The encoding** of a two-row matrix: one element per column, `size + 1` bit positions,
the order putting the columns first; each column carries the sign, the binary digits of the
absolute value of the numerator and the binary digits of the denominator of its two
entries. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {n} R =>
    match n, R with
    | _, .col => fun x => (x 0).isLeft
    | _, .posn => fun x => (x 0).isRight
    | _, .le => fun x => leAt I (x 0) (x 1)
    | _, .neg1 => fun x => negAt I 0 (x 0)
    | _, .num1 => fun x => numAt I 0 (x 0) (x 1)
    | _, .den1 => fun x => denAt I 0 (x 0) (x 1)
    | _, .neg2 => fun x => negAt I 1 (x 0)
    | _, .num2 => fun x => numAt I 1 (x 0) (x 1)
    | _, .den2 => fun x => denAt I 1 (x 0) (x 1)
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := numCols_le_size I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structure -/

namespace Enc

variable {I : Problem.Instance}

/-- The element of an encoded instance carrying the column `j`. -/
def colPt (I : Problem.Instance) (j : Fin (Problem.numCols I)) : encoding.Univ I := Sum.inl j

/-- The element of an encoded instance carrying the bit position `p`. -/
def posPt (I : Problem.Instance) (p : Fin (Problem.size I + 1)) : encoding.Univ I := Sum.inr p

theorem pt_cases (q : encoding.Univ I) : (∃ j, q = colPt I j) ∨ ∃ p, q = posPt I p := by
  cases q with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr p => exact Or.inr ⟨p, rfl⟩

theorem colPt_injective : Function.Injective (colPt I) := fun _ _ h => Sum.inl_injective h

theorem posPt_injective : Function.Injective (posPt I) := fun _ _ h => Sum.inr_injective h

@[simp] theorem colPt_inj {j j'} : colPt I j = colPt I j' ↔ j = j' := colPt_injective.eq_iff
@[simp] theorem posPt_inj {p p'} : posPt I p = posPt I p' ↔ p = p' := posPt_injective.eq_iff
@[simp] theorem colPt_ne_posPt (j p) : colPt I j ≠ posPt I p := fun h => Sum.inl_ne_inr h
@[simp] theorem posPt_ne_colPt (p j) : posPt I p ≠ colPt I j := fun h => Sum.inr_ne_inl h

@[simp] theorem col_colPt (j) : PSCol (colPt I j) := rfl
@[simp] theorem col_posPt (p) : ¬PSCol (posPt I p) := fun h => Bool.noConfusion h
@[simp] theorem posn_colPt (j) : ¬PSPosn (colPt I j) := fun h => Bool.noConfusion h
@[simp] theorem posn_posPt (p) : PSPosn (posPt I p) := rfl

@[simp] theorem le_colPt_colPt (j j') : PSLe (colPt I j) (colPt I j') ↔ j ≤ j' :=
  decide_eq_true_iff
@[simp] theorem le_colPt_posPt (j p) : PSLe (colPt I j) (posPt I p) := rfl
@[simp] theorem le_posPt_colPt (p j) : ¬PSLe (posPt I p) (colPt I j) :=
  fun h => Bool.noConfusion h
@[simp] theorem le_posPt_posPt (p p') : PSLe (posPt I p) (posPt I p') ↔ p ≤ p' :=
  decide_eq_true_iff

theorem neg1_iff (q : encoding.Univ I) : PSNeg1 q ↔ negAt I 0 q = true := Iff.rfl
theorem neg2_iff (q : encoding.Univ I) : PSNeg2 q ↔ negAt I 1 q = true := Iff.rfl
theorem num1_iff (q q' : encoding.Univ I) : PSNum1 q q' ↔ numAt I 0 q q' = true := Iff.rfl
theorem num2_iff (q q' : encoding.Univ I) : PSNum2 q q' ↔ numAt I 1 q q' = true := Iff.rfl
theorem den1_iff (q q' : encoding.Univ I) : PSDen1 q q' ↔ denAt I 0 q q' = true := Iff.rfl
theorem den2_iff (q q' : encoding.Univ I) : PSDen2 q q' ↔ denAt I 1 q q' = true := Iff.rfl

theorem negAt_colPt (r j) : negAt I r (colPt I j) = true ↔ Problem.matrix I r j < 0 :=
  decide_eq_true_iff
@[simp] theorem negAt_posPt (r p) : negAt I r (posPt I p) = false := rfl
theorem numAt_colPt_posPt (r j p) :
    numAt I r (colPt I j) (posPt I p) = (Problem.matrix I r j).num.natAbs.testBit p := rfl
theorem denAt_colPt_posPt (r j p) :
    denAt I r (colPt I j) (posPt I p) = (Problem.matrix I r j).den.testBit p := rfl
@[simp] theorem numAt_posPt_colPt (r p j) : numAt I r (posPt I p) (colPt I j) = false := rfl
@[simp] theorem denAt_posPt_colPt (r p j) : denAt I r (posPt I p) (colPt I j) = false := rfl
@[simp] theorem numAt_posPt_posPt (r p p') : numAt I r (posPt I p) (posPt I p') = false := rfl
@[simp] theorem denAt_posPt_posPt (r p p') : denAt I r (posPt I p) (posPt I p') = false := rfl
@[simp] theorem numAt_colPt_colPt (r j j') : numAt I r (colPt I j) (colPt I j') = false := rfl
@[simp] theorem denAt_colPt_colPt (r j j') : denAt I r (colPt I j) (colPt I j') = false := rfl

/-- The bit positions of an encoded instance, enumerated in increasing order. -/
theorem binEnum : BinEnum (PSLe (A := encoding.Univ I)) PSPosn (posPt I) where
  injective := posPt_injective
  posn_iff q := by
    rcases pt_cases q with ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp
    · simp
  le_iff _ _ := le_posPt_posPt _ _

/-- The encoded order is linear. -/
theorem isLinOrd : IsLinOrd (PSLe (A := encoding.Univ I)) := by
  refine ⟨fun q => ?_, fun q r s hqr hrs => ?_, fun q r hqr hrq => ?_, fun q r => ?_⟩
  · rcases pt_cases q with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · rcases pt_cases q with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases r with ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases pt_cases s with ⟨j'', rfl⟩ | ⟨p'', rfl⟩ <;>
      simp_all only [le_colPt_colPt, le_colPt_posPt, le_posPt_colPt, le_posPt_posPt] <;>
      exact le_trans hqr hrs
  · rcases pt_cases q with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases r with ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      simp_all only [le_colPt_colPt, le_colPt_posPt, le_posPt_colPt, le_posPt_posPt,
        colPt_inj, posPt_inj] <;>
      exact le_antisymm hqr hrq
  · rcases pt_cases q with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases r with ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      simp only [le_colPt_colPt, le_colPt_posPt, le_posPt_colPt, le_posPt_posPt,
        or_true, true_or] <;>
      exact le_total _ _

/-- The entry of row `r` and column `j` takes part in the size of the instance. -/
theorem ratSize_le (r : Fin 2) (j : Fin (Problem.numCols I)) :
    Problem.ratSize (Problem.matrix I r j) ≤ Problem.size I := by
  have hmem : (fun c : ℚ × ℚ => Problem.ratSize c.1 + Problem.ratSize c.2 + 1) (I.get j) ∈
      (I.map fun c : ℚ × ℚ => Problem.ratSize c.1 + Problem.ratSize c.2 + 1) :=
    List.mem_map_of_mem (List.get_mem _ _)
  have hle : Problem.ratSize (I.get j).1 + Problem.ratSize (I.get j).2 + 1 ≤
      (I.map fun c : ℚ × ℚ => Problem.ratSize c.1 + Problem.ratSize c.2 + 1).sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
  have : Problem.ratSize (Problem.matrix I r j) ≤
      Problem.ratSize (I.get j).1 + Problem.ratSize (I.get j).2 := by
    unfold Problem.matrix
    split_ifs <;> omega
  unfold Problem.size
  omega

theorem lt_two_pow_of_bitLength_le {n N : ℕ} (h : Problem.bitLength n ≤ N) : n < 2 ^ N :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
    (Nat.pow_le_pow_right (by norm_num) h)

theorem num_lt (r : Fin 2) (j : Fin (Problem.numCols I)) :
    (Problem.matrix I r j).num.natAbs < 2 ^ (Problem.size I + 1) := by
  refine lt_two_pow_of_bitLength_le ?_
  have := ratSize_le r j
  unfold Problem.ratSize at this
  omega

theorem den_lt (r : Fin 2) (j : Fin (Problem.numCols I)) :
    (Problem.matrix I r j).den < 2 ^ (Problem.size I + 1) := by
  refine lt_two_pow_of_bitLength_le ?_
  have := ratSize_le r j
  unfold Problem.ratSize at this
  omega

/-- A nonzero number below `2 ^ N` has a bit set below `N`. -/
theorem exists_testBit {n N : ℕ} (hn : n ≠ 0) (hN : n < 2 ^ N) :
    ∃ p : Fin N, n.testBit p = true := by
  by_contra hcon
  push Not at hcon
  apply hn
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.zero_testBit]
  by_cases hk : k < N
  · simpa using hcon ⟨k, hk⟩
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)))

/-- Encoded instances are well-formed. -/
theorem wf : WF (encoding.Univ I) := by
  refine ⟨isLinOrd, fun x => ?_, fun x => ?_, fun x p => ?_, fun x hx => ?_⟩
  · rcases pt_cases x with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · rcases pt_cases x with ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp [neg1_iff, neg2_iff]
  · rcases pt_cases x with ⟨j, rfl⟩ | ⟨q, rfl⟩ <;>
      rcases pt_cases p with ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      simp [num1_iff, num2_iff, den1_iff, den2_iff]
  · rcases pt_cases x with ⟨j, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨p1, h1⟩ := exists_testBit (Problem.matrix I 0 j).den_nz (den_lt 0 j)
      obtain ⟨p2, h2⟩ := exists_testBit (Problem.matrix I 1 j).den_nz (den_lt 1 j)
      exact ⟨⟨posPt I p1, h1⟩, ⟨posPt I p2, h2⟩⟩
    · exact absurd hx (col_posPt q)

end Enc

/-! ### Counting along an enumeration of the columns -/

/-- With two rows, the first row precedes the second one in the `rSum` ranking exactly when
its Sum score is at most that of the second row. -/
theorem rSum_lt_iff {m : ℕ} (M : Fin 2 → Fin m → ℚ) :
    Problem.rSum M 0 < Problem.rSum M 1 ↔ Problem.sumScore M 0 ≤ Problem.sumScore M 1 := by
  unfold Problem.rSum
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : ¬ (1 : Fin 2) < 0 := by decide
  have h01 : (0 : Fin 2) < 1 := by decide
  simp only [lt_irrefl, and_false, or_false, h10, h01, and_true, or_self, ite_false,
    Fin.isValue, Nat.add_zero, Nat.zero_add]
  by_cases h : Problem.sumScore M 0 ≤ Problem.sumScore M 1
  · have h' : ¬ Problem.sumScore M 1 < Problem.sumScore M 0 := not_lt.mpr h
    simp only [h', ite_false, h, iff_true, lt_or_eq_of_le h, ite_true]
    exact Nat.zero_lt_one
  · have h' : Problem.sumScore M 1 < Problem.sumScore M 0 := not_le.mp h
    simp only [h', ite_true, h, iff_false]
    split_ifs <;> omega

/-- The Sum score of a row of `M ∘ u` is the sum of the entries of the columns of weight
`1`. -/
theorem sumScore_weighted {m : ℕ} (M : Fin 2 → Fin m → ℚ) (u : Fin m → Fin 2) (r : Fin 2) :
    Problem.sumScore (Problem.weighted M (Problem.weightVector u)) r =
      ∑ j, if u j = 1 then M r j else 0 := by
  unfold Problem.sumScore Problem.weighted Problem.weightVector
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize u j = b
  fin_cases b <;> simp

section CountEq

variable {A : Type} [Spec.L.Structure A] (I : Problem.Instance)
  (f : Fin (Problem.numCols I) → A)

/-- The set of columns of weight `1` of a weight vector, along an enumeration of the
columns. -/
def toSet (u : Fin (Problem.numCols I) → Fin 2) : A → Prop := fun a => ∃ j, f j = a ∧ u j = 1

variable {I f}

omit [Spec.L.Structure A] in
open Classical in
theorem finsum_toSet (hf : Function.Injective f) (g : A → ℚ)
    (u : Fin (Problem.numCols I) → Fin 2) :
    (∑ᶠ a ∈ {a | toSet I f u a}, g a) = ∑ j, if u j = 1 then g (f j) else 0 := by
  have hset : {a | toSet I f u a} = f '' ↑(Finset.univ.filter fun j => u j = 1) := by
    ext a
    simp only [toSet, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨j, hj, hu⟩ => ⟨j, hu, hj⟩, fun ⟨j, hu, hj⟩ => ⟨j, hj, hu⟩⟩
  rw [hset, finsum_mem_image hf.injOn, finsum_mem_coe_finset, Finset.sum_filter]

theorem fin2_eq_zero_of_ne_one : ∀ b : Fin 2, b ≠ 1 → b = 0 := by decide

open Classical in
/-- Weight vectors are the sets of columns, along an enumeration of the columns. -/
noncomputable def vecEquiv (hf : Function.Injective f) (hcol : ∀ a, PSCol a ↔ ∃ j, f j = a) :
    (Fin (Problem.numCols I) → Fin 2) ≃ {S : A → Prop // ∀ a, S a → PSCol a} where
  toFun u := ⟨toSet I f u, fun a ⟨j, hj, _⟩ => (hcol a).mpr ⟨j, hj⟩⟩
  invFun S := fun j => if S.1 (f j) then 1 else 0
  left_inv u := by
    funext j
    have hiff : toSet I f u (f j) ↔ u j = 1 := by
      simp only [toSet, hf.eq_iff]
      exact ⟨fun ⟨_, h, hu⟩ => h ▸ hu, fun hu => ⟨j, rfl, hu⟩⟩
    by_cases hu : u j = 1
    · simp only [hiff.mpr hu, hu, ite_true]
    · simp only [mt hiff.mp hu, fin2_eq_zero_of_ne_one _ hu, ite_false]
  right_inv S := by
    refine Subtype.ext (funext fun a => propext ⟨?_, fun h => ?_⟩)
    · rintro ⟨j, rfl, hj⟩
      by_contra hS
      simp only [hS] at hj
      exact absurd hj (by decide)
    · obtain ⟨j, rfl⟩ := (hcol a).mp (S.2 a h)
      exact ⟨j, rfl, by simp only [h, ite_true]⟩

/-- **Counting along an enumeration of the columns**: if `f` enumerates the columns of a
finite structure without repetition, and the entries it reads at `f j` are the entries of
column `j` of `I`, then the structure has the count of `I`. -/
theorem count_eq (hf : Function.Injective f) (hcol : ∀ a, PSCol a ↔ ∃ j, f j = a)
    (h1 : ∀ j, entry1 (f j) = Problem.matrix I 0 j)
    (h2 : ∀ j, entry2 (f j) = Problem.matrix I 1 j) :
    Problem.count I = problem A := by
  classical
  let Q : {S : A → Prop // ∀ a, S a → PSCol a} → Prop := fun S =>
    (∑ᶠ x ∈ {x | S.1 x}, entry1 x) ≤ ∑ᶠ x ∈ {x | S.1 x}, entry2 x
  have hP : ∀ u, (Problem.rSum (Problem.weighted (Problem.matrix I) (Problem.weightVector u)) 0 <
      Problem.rSum (Problem.weighted (Problem.matrix I) (Problem.weightVector u)) 1) ↔
      Q (vecEquiv hf hcol u) := fun u => by
    rw [rSum_lt_iff, sumScore_weighted, sumScore_weighted]
    change _ ↔ (∑ᶠ x ∈ {x | toSet I f u x}, entry1 x) ≤ ∑ᶠ x ∈ {x | toSet I f u x}, entry2 x
    rw [finsum_toSet hf, finsum_toSet hf]
    simp only [h1, h2]
  unfold Problem.count
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (((vecEquiv hf hcol).subtypeEquiv hP).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun S : A → Prop => ∀ a, S a → PSCol a)
      fun S => (∑ᶠ x ∈ {x | S x}, entry1 x) ≤ ∑ᶠ x ∈ {x | S x}, entry2 x))

end CountEq

/-! ### Faithfulness -/

/-- A sign, an absolute numerator and a denominator that are those of a rational `q` write
`q`. -/
theorem ratOf_eq {A : Type} [Spec.L.Structure A] {neg : Prop} {num den : A → Prop} (q : ℚ)
    (hneg : neg ↔ q < 0) (hnum : binNum (PSLe (A := A)) PSPosn num = q.num.natAbs)
    (hden : binNum (PSLe (A := A)) PSPosn den = q.den) : ratOf neg num den = q := by
  unfold ratOf
  rw [hnum, hden]
  have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  by_cases h : q < 0
  · have hn : q.num < 0 := Rat.num_neg.mpr h
    have habs : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact abs_of_neg (by exact_mod_cast hn)
    simp only [hneg.mpr h, ite_true, habs]
    rw [show (-1 : ℚ) * -(q.num : ℚ) / q.den = q.num / q.den by ring]
    exact hq
  · have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp h)
    have habs : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact abs_of_nonneg (by exact_mod_cast hn)
    simp only [mt hneg.mp h, ite_false, habs]
    rw [show (1 : ℚ) * (q.num : ℚ) / q.den = q.num / q.den by ring]
    exact hq

namespace Enc

variable {I : Problem.Instance}

theorem entry1_colPt (j : Fin (Problem.numCols I)) :
    entry1 (colPt I j) = Problem.matrix I 0 j :=
  ratOf_eq _ (negAt_colPt 0 j)
    (binEnum.binNum_eq_of_testBit _ (num_lt 0 j) _ fun _ => Iff.rfl)
    (binEnum.binNum_eq_of_testBit _ (den_lt 0 j) _ fun _ => Iff.rfl)

theorem entry2_colPt (j : Fin (Problem.numCols I)) :
    entry2 (colPt I j) = Problem.matrix I 1 j :=
  ratOf_eq _ (negAt_colPt 1 j)
    (binEnum.binNum_eq_of_testBit _ (num_lt 1 j) _ fun _ => Iff.rfl)
    (binEnum.binNum_eq_of_testBit _ (den_lt 1 j) _ fun _ => Iff.rfl)

theorem col_iff (a : encoding.Univ I) : PSCol a ↔ ∃ j, colPt I j = a := by
  rcases pt_cases a with ⟨j, rfl⟩ | ⟨p, rfl⟩
  · exact iff_of_true (col_colPt j) ⟨j, rfl⟩
  · exact iff_of_false (col_posPt p) fun ⟨j, hj⟩ => colPt_ne_posPt j p hj

end Enc

/-- **The encoding is faithful**: every encoded instance is well-formed, and its count is the
number of weight vectors `u ∈ {0,1}^m` for which the first row precedes the second one in the
`rSum` ranking of `M ∘ u`. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) :=
  fun I => by
    rw [CountingProblem.restrict_of_realize _ _ _ ((realize_wfSentence _).mpr Enc.wf)]
    exact count_eq Enc.colPt_injective Enc.col_iff Enc.entry1_colPt Enc.entry2_colPt

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The columns of a presentation, listed without repetition, in index order. -/
def colsB : List (Fin S.card) := (List.finRange S.card).filter fun a => S.relBool psCol ![a]

/-- The rank of a bit position of a presentation, as a computation: the number of bit
positions strictly below it in the presented order. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q =>
    S.relBool psPosn ![q] = true ∧ S.relBool psLe ![q, p] = true ∧ q ≠ p).card

/-- The number written by a set of bit positions of a presentation, as a computation: the
sum of `2 ^ rank` over the bit positions of the set. -/
def natB (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool psPosn ![p] = true ∧ b p = true), 2 ^ rankB S p

/-- The rational number `± num / den` written by a sign and two sets of bit positions of a
presentation, as a computation. -/
def ratB (neg : Bool) (num den : Fin S.card → Bool) : ℚ :=
  (if neg then -1 else 1) * (natB S num : ℚ) / (natB S den : ℚ)

/-- The first-row entry of a column of a presentation, as a computation. -/
def entryB1 (x : Fin S.card) : ℚ :=
  ratB S (S.relBool psNeg1 ![x]) (fun p => S.relBool psNum1 ![x, p])
    (fun p => S.relBool psDen1 ![x, p])

/-- The second-row entry of a column of a presentation, as a computation. -/
def entryB2 (x : Fin S.card) : ℚ :=
  ratB S (S.relBool psNeg2 ![x]) (fun p => S.relBool psNum2 ![x, p])
    (fun p => S.relBool psDen2 ![x, p])

/-- The matrix whose columns are the columns of the presentation, in index order, with the
entries read off the presentation. -/
def decodeList : Problem.Instance := (colsB S).map fun x => (entryB1 S x, entryB2 S x)

/-- **The decoder**: the matrix whose columns are the columns of the presentation, in index
order, with the entries read off the presentation. -/
def decode : Option Problem.Instance :=
  some (decodeList S)

theorem natB_eq (b : Fin S.card → Bool) :
    natB S b = binNum (PSLe (A := Fin S.card)) PSPosn (fun p => b p = true) := by
  classical
  unfold binNum natB
  rw [show {p : Fin S.card | PSPosn p ∧ b p = true} =
      ↑(Finset.univ.filter fun p => S.relBool psPosn ![p] = true ∧ b p = true) by
    ext p; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; rfl,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bitRank rankB
  rw [show {q : Fin S.card | PSPosn q ∧ PSLe q p ∧ q ≠ p} =
      ↑(Finset.univ.filter fun q =>
        S.relBool psPosn ![q] = true ∧ S.relBool psLe ![q, p] = true ∧ q ≠ p) by
    ext q; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; rfl,
    Set.ncard_coe_finset]

theorem ratB_eq {neg : Bool} {num den : Fin S.card → Bool} :
    ratB S neg num den = ratOf (neg = true) (fun p => num p = true) (fun p => den p = true) := by
  unfold ratB ratOf
  rw [natB_eq, natB_eq]
  cases neg <;> simp

theorem entryB1_eq (x : Fin S.card) : entryB1 S x = entry1 x := ratB_eq S

theorem entryB2_eq (x : Fin S.card) : entryB2 S x = entry2 x := ratB_eq S

variable {S}

theorem mem_colsB {a : Fin S.card} : a ∈ colsB S ↔ PSCol a := by
  simp [colsB, List.mem_filter]
  rfl

theorem colsB_nodup : (colsB S).Nodup := (List.nodup_finRange _).filter _

theorem get_map_cast {α β : Type} (g : α → β) (l : List α) (j : Fin (l.map g).length)
    (h : (l.map g).length = l.length) : (l.map g).get j = g (l.get (Fin.cast h j)) := by
  simp [List.get_eq_getElem]

variable (S) in
theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.count I = problem (Fin S.card) := by
  obtain rfl : decodeList S = I := Option.some.inj hI
  have hlen : List.length (decodeList S) = (colsB S).length := List.length_map _
  have key : ∀ j : Fin (List.length (decodeList S)), (decodeList S).get j =
      (entryB1 S ((colsB S).get (Fin.cast hlen j)), entryB2 S ((colsB S).get (Fin.cast hlen j))) :=
    fun j => get_map_cast _ _ j hlen
  refine count_eq (f := fun j => (colsB S).get (Fin.cast hlen j)) ?_ ?_ ?_ ?_
  · exact (List.nodup_iff_injective_get.mp colsB_nodup).comp (Fin.cast_injective hlen)
  · intro a
    rw [← mem_colsB, List.mem_iff_get]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hlen.symm j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hlen j, rfl⟩
  · intro j
    simp only [Problem.matrix, Fin.isValue, ite_true]
    exact (entryB1_eq S _).symm.trans (congrArg Prod.fst (key j)).symm
  · intro j
    simp only [Problem.matrix, Fin.isValue, one_ne_zero, ite_false]
    exact (entryB2_eq S _).symm.trans (congrArg Prod.snd (key j)).symm

end Decoder

/-- **The decoding**: every presentation decodes to the matrix whose columns are its columns,
with the same count. -/
def decoding : CountDecoding Spec.L wellFormed Problem.count problem where
  dec := decode
  sound := decode_sound
  total := fun _ _ _ => rfl

end Spec

/-- **Theorem 9** (`PREC⟨rSum⟩` is `FP^#P`-hard when the matrix is encoded in binary), for the
uniform distribution on `{0,1}^m`: the number of weight vectors `u ∈ {0,1}^m` for which the
first row precedes the second one in the `rSum` ranking of `M ∘ u`, on well-formed
structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
