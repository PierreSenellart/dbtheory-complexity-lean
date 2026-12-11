import Spec
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Ordered
import DescriptiveComplexity.Problems.Sat
import DescriptiveComplexity.Numbers.BinEnum

/-!
# Hardness: an ordered first-order reduction from SAT

The paper reduces from Hitting Set, whose threshold `k` the library writes in unary; the
entries `1/(k+1)` would then have to be written in binary, which a first-order
interpretation cannot do (it would have to count). We use instead a reduction from SAT in the
same spirit (unit-ish weights on the constraints `(∅, {e})`, large weights `m` on the
constraints `(X, [n])` that must never be cut), where the weights are powers of two laid out
along the order:

* for every element `a` of the CNF structure, two variables `P_a` (“`a` is true”) and `N_a`
  (“`a` is false”), and two constraints `(∅, {P_a})`, `(∅, {N_a})` with numerator `2 ^ r(a)`,
  `r(a)` being the rank of `a` in the order;
* for every `a`, a constraint `({P_a, N_a}, [n])` with numerator `2 ^ |A|`;
* for every clause `c`, a constraint `(X_c, [n])` with numerator `2 ^ |A|`, where `X_c`
  contains `N_a` for every positive occurrence of `a` and `P_a` for every negative one;
* the common denominator is `2 ^ |A|`.

A set `V` violating the constraint of `Δ(DC)` must then pick exactly one of `P_a`, `N_a` for
every `a` (the cost of the unit constraints is `Σ_a 2^{r(a)} = 2^{|A|} - 1` exactly in that
case) and cut no clause constraint, i.e. it is a satisfying assignment.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Formula builders over the ordered expansion of CNF structures -/

/-- The ordered expansion of the language of CNF instances. -/
abbrev satOrd : Language := Language.sat.sum Language.order

/-- The clause symbol in the ordered expansion. -/
abbrev isClSym : satOrd.Relations 1 := Sum.inl satIsClause

/-- The positive-occurrence symbol in the ordered expansion. -/
abbrev posInSym : satOrd.Relations 2 := Sum.inl satPosIn

/-- The negative-occurrence symbol in the ordered expansion. -/
abbrev negInSym : satOrd.Relations 2 := Sum.inl satNegIn

section Builders

variable {α : Type}

/-- `x` is a clause. -/
def clF (x : α) : satOrd.Formula α :=
  Relations.formula₁ isClSym (Term.var x)

/-- `x` occurs positively in the clause `c`. -/
def posInF (c x : α) : satOrd.Formula α :=
  Relations.formula₂ posInSym (Term.var c) (Term.var x)

/-- `x` occurs negatively in the clause `c`. -/
def negInF (c x : α) : satOrd.Formula α :=
  Relations.formula₂ negInSym (Term.var c) (Term.var x)

/-- `x ≤ y`. -/
def sleF (x y : α) : satOrd.Formula α :=
  Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x = y`. -/
def seqF (x y : α) : satOrd.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` is the maximum. -/
noncomputable def maxF (x : α) : satOrd.Formula α := fo%[x] ∀ y, sleF⟨y, x⟩

end Builders

section RealizeBuilders

variable {α A : Type} [Language.sat.Structure A] [LinearOrder A] {v : α → A}

/-- `a` is a clause. -/
def IsCl (a : A) : Prop := RelMap satIsClause ![a]

/-- `x` occurs positively in `c`. -/
def PosIn (c x : A) : Prop := RelMap satPosIn ![c, x]

/-- `x` occurs negatively in `c`. -/
def NegIn (c x : A) : Prop := RelMap satNegIn ![c, x]

@[simp] theorem realize_clF {x : α} : (clF x).Realize v ↔ IsCl (v x) := by
  rw [clF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_posInF {c x : α} : (posInF c x).Realize v ↔ PosIn (v c) (v x) := by
  rw [posInF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_negInF {c x : α} : (negInF c x).Realize v ↔ NegIn (v c) (v x) := by
  rw [negInF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_sleF {x y : α} : (sleF x y).Realize v ↔ v x ≤ v y := by
  simp [sleF, Formula.realize_rel₂]

@[simp] theorem realize_seqF {x y : α} : (seqF x y).Realize v ↔ v x = v y := by
  simp [seqF]

@[simp] theorem realize_maxF {x : α} : (maxF x).Realize v ↔ ∀ b, b ≤ v x := by
  simp only [maxF, Formula.realize_iAlls, realize_sleF, Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun h b => h (fun _ => b), fun h y => h (y 0)⟩

end RealizeBuilders

/-! ### The interpretation -/

/-- Tags of the reduction. -/
inductive RTag : Type
  /-- The constraint `(∅, {P_a})`. -/
  | lp
  /-- The constraint `(∅, {N_a})`. -/
  | ln
  /-- The constraint `({P_a, N_a}, [n])`. -/
  | bb
  /-- The constraint `(X_c, [n])` of a clause `c` (junk variable if `c` is not a clause). -/
  | cl
  /-- The variable `P_a`. -/
  | pv
  /-- The variable `N_a`. -/
  | nv
  /-- The bit position of `a`. -/
  | ps
  /-- The top bit position (junk variable except over the maximum). -/
  | tp
  deriving DecidableEq

instance : Fintype RTag where
  elems := {.lp, .ln, .bb, .cl, .pv, .nv, .ps, .tp}
  complete := by intro t; cases t <;> decide

instance : Nonempty RTag := ⟨.lp⟩

/-- The place of a tag in the order. -/
def RTag.rank : RTag → ℕ
  | .lp => 0 | .ln => 1 | .bb => 2 | .cl => 3 | .pv => 4 | .nv => 5 | .ps => 6 | .tp => 7

theorem RTag.rank_injective : Function.Injective RTag.rank := by
  intro t t' h; cases t <;> cases t' <;> simp_all [RTag.rank]

/-- The argument `k` of a defining formula (dimension 1). -/
abbrev ar {n : ℕ} (k : Fin n) : Fin n × Fin 1 := (k, 0)

/-- Slots. -/
def slotRF : RTag → satOrd.Formula (Fin 1 × Fin 1)
  | .lp | .ln | .bb => ⊤
  | .cl => clF (ar 0)
  | _ => ⊥

/-- Variables. -/
noncomputable def varRF : RTag → satOrd.Formula (Fin 1 × Fin 1)
  | .pv | .nv => ⊤
  | .cl => ∼(clF (ar 0))
  | .tp => ∼(maxF (ar 0))
  | _ => ⊥

/-- Variables of `[n]`. -/
def inNRF : RTag → satOrd.Formula (Fin 1 × Fin 1)
  | .pv | .nv => ⊤
  | _ => ⊥

/-- Bit positions. -/
noncomputable def posRF : RTag → satOrd.Formula (Fin 1 × Fin 1)
  | .ps => ⊤
  | .tp => maxF (ar 0)
  | _ => ⊥

/-- The order: by tag rank, then by the order of the input. -/
def leRF (t t' : RTag) : satOrd.Formula (Fin 2 × Fin 1) :=
  if t = t' then sleF (ar 0) (ar 1) else if t.rank < t'.rank then ⊤ else ⊥

/-- The sets `X`. -/
def inXRF : RTag → RTag → satOrd.Formula (Fin 2 × Fin 1)
  | .bb, .pv | .bb, .nv => seqF (ar 0) (ar 1)
  | .cl, .nv => clF (ar 0) ⊓ posInF (ar 0) (ar 1)
  | .cl, .pv => clF (ar 0) ⊓ negInF (ar 0) (ar 1)
  | _, _ => ⊥

/-- The sets `Y`. -/
def inYRF : RTag → RTag → satOrd.Formula (Fin 2 × Fin 1)
  | .lp, .pv | .ln, .nv => seqF (ar 0) (ar 1)
  | .bb, .pv | .bb, .nv => ⊤
  | .cl, .pv | .cl, .nv => clF (ar 0)
  | _, _ => ⊥

/-- The numerators. -/
noncomputable def numRF : RTag → RTag → satOrd.Formula (Fin 2 × Fin 1)
  | .lp, .ps | .ln, .ps => seqF (ar 0) (ar 1)
  | .bb, .tp => maxF (ar 1)
  | .cl, .tp => clF (ar 0) ⊓ maxF (ar 1)
  | _, _ => ⊥

/-- The denominator. -/
noncomputable def denRF : RTag → satOrd.Formula (Fin 1 × Fin 1)
  | .tp => maxF (ar 0)
  | _ => ⊥

/-- The interpretation of an instance of the membership problem in a CNF structure. -/
noncomputable def rInterp : FOInterpretation satOrd Spec.L RTag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .slot => fun t => slotRF (t 0)
    | _, .hasC => fun t => slotRF (t 0)
    | _, .hasD => fun t => slotRF (t 0)
    | _, .var => fun t => varRF (t 0)
    | _, .inN => fun t => inNRF (t 0)
    | _, .pos => fun t => posRF (t 0)
    | _, .le => fun t => leRF (t 0) (t 1)
    | _, .inX => fun t => inXRF (t 0) (t 1)
    | _, .inY => fun t => inYRF (t 0) (t 1)
    | _, .num => fun t => numRF (t 0) (t 1)
    | _, .den => fun t => denRF (t 0)

/-! ### Points and the interpreted relations -/

section Points

variable {A : Type}

/-- The point of tag `t` over `a`. -/
def mk (t : RTag) (a : A) : rInterp.Map A := (t, fun _ => a)

theorem mk_surj (q : rInterp.Map A) : q = mk q.1 (q.2 0) := by
  obtain ⟨t, f⟩ := q
  simp only [mk]
  congr 1
  funext j
  rw [Subsingleton.elim j 0]

theorem mk_inj {t t' : RTag} {a a' : A} : mk t a = mk t' a' ↔ t = t' ∧ a = a' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) 0⟩
  · rintro ⟨rfl, rfl⟩; rfl

end Points

section Rel

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The maximum. -/
def IsMax' (a : A) : Prop := ∀ b, b ≤ a

theorem slot_mk (t : RTag) (a : A) :
    DCSlot (mk t a) ↔ (t = .lp ∨ t = .ln ∨ t = .bb ∨ (t = .cl ∧ IsCl a)) := by
  rw [DCSlot, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, slotRF, mk]

theorem hasC_mk (t : RTag) (a : A) :
    DCHasC (mk t a) ↔ (t = .lp ∨ t = .ln ∨ t = .bb ∨ (t = .cl ∧ IsCl a)) := by
  rw [DCHasC, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, slotRF, mk]

theorem hasD_mk (t : RTag) (a : A) :
    DCHasD (mk t a) ↔ (t = .lp ∨ t = .ln ∨ t = .bb ∨ (t = .cl ∧ IsCl a)) := by
  rw [DCHasD, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, slotRF, mk]

theorem var_mk (t : RTag) (a : A) :
    DCVar (mk t a) ↔
      (t = .pv ∨ t = .nv ∨ (t = .cl ∧ ¬IsCl a) ∨ (t = .tp ∧ ¬IsMax' a)) := by
  rw [DCVar, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, varRF, mk, IsMax']

theorem inN_mk (t : RTag) (a : A) : DCInN (mk t a) ↔ (t = .pv ∨ t = .nv) := by
  rw [DCInN, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, inNRF, mk]

theorem pos_mk (t : RTag) (a : A) : DCPos (mk t a) ↔ (t = .ps ∨ (t = .tp ∧ IsMax' a)) := by
  rw [DCPos, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, posRF, mk, IsMax']

theorem den_mk (t : RTag) (a : A) : DCDen (mk t a) ↔ (t = .tp ∧ IsMax' a) := by
  rw [DCDen, FOInterpretation.relMap_map]
  cases t <;> simp [rInterp, denRF, mk, IsMax']

theorem le_mk (t t' : RTag) (a b : A) :
    DCLe (mk t a) (mk t' b) ↔ (if t = t' then a ≤ b else t.rank < t'.rank) := by
  rw [DCLe, FOInterpretation.relMap_map]
  by_cases h : t = t'
  · subst h; simp [rInterp, leRF, mk]
  · by_cases h' : t.rank < t'.rank <;> simp [rInterp, leRF, mk, h, h']

theorem inX_mk (t t' : RTag) (a b : A) :
    DCInX (mk t a) (mk t' b) ↔
      ((t = .bb ∧ (t' = .pv ∨ t' = .nv) ∧ a = b) ∨ (t = .cl ∧ t' = .nv ∧ IsCl a ∧ PosIn a b) ∨
        (t = .cl ∧ t' = .pv ∧ IsCl a ∧ NegIn a b)) := by
  rw [DCInX, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [rInterp, inXRF, mk]

theorem inY_mk (t t' : RTag) (a b : A) :
    DCInY (mk t a) (mk t' b) ↔
      ((t = .lp ∧ t' = .pv ∧ a = b) ∨ (t = .ln ∧ t' = .nv ∧ a = b) ∨
        (t = .bb ∧ (t' = .pv ∨ t' = .nv)) ∨ (t = .cl ∧ (t' = .pv ∨ t' = .nv) ∧ IsCl a)) := by
  rw [DCInY, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [rInterp, inYRF, mk]

theorem num_mk (t t' : RTag) (a b : A) :
    DCNum (mk t a) (mk t' b) ↔
      (((t = .lp ∨ t = .ln) ∧ t' = .ps ∧ a = b) ∨ (t = .bb ∧ t' = .tp ∧ IsMax' b) ∨
        (t = .cl ∧ t' = .tp ∧ IsCl a ∧ IsMax' b)) := by
  rw [DCNum, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [rInterp, numRF, mk, IsMax']

omit [Language.sat.Structure A] [LinearOrder A] in
theorem forall_mk {P : rInterp.Map A → Prop} : (∀ q, P q) ↔ ∀ t a, P (mk t a) :=
  ⟨fun h t a => h _, fun h q => by rw [mk_surj q]; exact h _ _⟩

omit [Language.sat.Structure A] [LinearOrder A] in
theorem exists_mk {P : rInterp.Map A → Prop} : (∃ q, P q) ↔ ∃ t a, P (mk t a) :=
  ⟨fun ⟨q, h⟩ => ⟨q.1, q.2 0, by rw [← mk_surj q]; exact h⟩, fun ⟨t, a, h⟩ => ⟨_, h⟩⟩

theorem isLinOrd_image : IsLinOrd (DCLe (A := rInterp.Map A)) := by
  have hK : IsLinOrd (lexRel (fun x y : ℕ => x ≤ y) (fun x y : A => x ≤ y)) :=
    isLinOrd_lexRel ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩
      ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩
  refine isLinOrd_of_key hK (fun q => (q.1.rank, q.2 0)) ?_ ?_
  · intro q q' h
    rw [mk_surj q, mk_surj q']
    simp only [Prod.mk.injEq] at h
    exact mk_inj.mpr ⟨RTag.rank_injective h.1, h.2⟩
  · intro q q'
    rw [mk_surj q, mk_surj q', le_mk]
    simp only [mk, lexRel]
    by_cases h : q.1 = q'.1
    · simp [h]
    · have hr : q.1.rank ≠ q'.1.rank := fun hr => h (RTag.rank_injective hr)
      simp [h, hr, lt_iff_le_and_ne]

theorem wf_image [Finite A] [Nonempty A] : WF (rInterp.Map A) := by
  obtain ⟨m, hm⟩ := Finite.exists_max (id : A → A)
  obtain ⟨hrefl, htrans, hanti, htot⟩ := isLinOrd_image (A := A)
  refine ⟨?_, ?_, ?_, ?_, hrefl, htrans, hanti, htot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨mk .tp m, (den_mk _ _).mpr ⟨rfl, hm⟩⟩⟩ <;>
  simp only [forall_mk, slot_mk, var_mk, pos_mk, hasC_mk, hasD_mk, inN_mk, inX_mk, inY_mk,
    num_mk, den_mk] <;>
  intro t a <;> cases t <;> simp <;> tauto

end Rel

/-! ### The binary numbers of the image -/

section Values

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]
variable (m : A) (hm : IsMax' m)

/-- The enumeration of the elements of `A` in increasing order. -/
noncomputable def σ : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl

/-- The rank of an element of `A`. -/
noncomputable def rk (a : A) : ℕ := ((σ (A := A)).symm a : ℕ)

theorem rk_lt (a : A) : rk a < Fintype.card A := ((σ (A := A)).symm a).2

/-- The bit positions of the image, in increasing order: the positions of the elements of
`A`, then the top position. -/
noncomputable def posEnum (i : Fin (Fintype.card A + 1)) : rInterp.Map A :=
  if h : (i : ℕ) < Fintype.card A then mk .ps (σ ⟨i, h⟩) else mk .tp m

include hm in
theorem isMax_iff (a : A) : IsMax' a ↔ a = m :=
  ⟨fun ha => le_antisymm (hm a) (ha m), fun h => h ▸ hm⟩

include hm in
theorem binEnum_image : BinEnum DCLe DCPos (posEnum (A := A) m) where
  injective := by
    intro i j h
    unfold posEnum at h
    split_ifs at h with hi hj hj
    · obtain ⟨-, h⟩ := mk_inj.mp h
      exact Fin.ext (by simpa using congrArg Fin.val ((σ (A := A)).injective h))
    · exact absurd (mk_inj.mp h).1 (by decide)
    · exact absurd (mk_inj.mp h).1 (by decide)
    · exact Fin.ext (by omega)
  posn_iff := by
    intro q
    rw [mk_surj q, pos_mk]
    constructor
    · rintro (h | ⟨h, hmax⟩)
      · refine ⟨((σ (A := A)).symm (q.2 0)).castSucc, ?_⟩
        simp [posEnum, h]
      · refine ⟨Fin.last _, ?_⟩
        simp [posEnum, h, (isMax_iff m hm _).mp hmax]
    · rintro ⟨i, hi⟩
      unfold posEnum at hi
      split_ifs at hi with h
      · exact Or.inl (mk_inj.mp hi).1
      · obtain ⟨h1, h2⟩ := mk_inj.mp hi
        exact Or.inr ⟨h1, h2 ▸ hm⟩
  le_iff := by
    intro i j
    unfold posEnum
    split_ifs with hi hj hj
    · rw [le_mk]
      simp only [ite_true]
      rw [OrderIso.le_iff_le, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
    · rw [le_mk]
      simp only [show RTag.ps ≠ RTag.tp by decide, ite_false, RTag.rank]
      simp only [Fin.le_iff_val_le_val]
      omega
    · rw [le_mk]
      simp only [show RTag.tp ≠ RTag.ps by decide, ite_false, RTag.rank]
      simp only [Fin.le_iff_val_le_val]
      omega
    · rw [le_mk]
      simp only [ite_true, le_refl, true_iff, Fin.le_iff_val_le_val]
      omega

include hm in
theorem value_eq_pow (b : rInterp.Map A → Prop) (k : ℕ) (hk : k ≤ Fintype.card A)
    (hb : ∀ i : Fin (Fintype.card A + 1), b (posEnum m i) ↔ (i : ℕ) = k) :
    value b = 2 ^ k := by
  refine (binEnum_image m hm).binNum_eq_of_testBit _
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) b fun i => ?_
  rw [hb i, Nat.testBit_two_pow]
  simp [eq_comm]

include hm in
theorem denValue_image : denValue (rInterp.Map A) = 2 ^ Fintype.card A := by
  refine value_eq_pow m hm _ _ le_rfl fun i => ?_
  unfold posEnum
  split_ifs with h
  · simp [den_mk]; omega
  · simp [den_mk, hm]; omega

include hm in
theorem numValue_lp (a : A) : numValue (mk .lp a) = 2 ^ rk a := by
  refine value_eq_pow m hm _ _ (rk_lt a).le fun i => ?_
  unfold posEnum
  split_ifs with h
  · simp only [num_mk]
    simp only [reduceCtorEq, true_or, true_and, false_and, or_false, rk]
    constructor
    · rintro rfl; simp
    · intro hi
      have : (σ (A := A)).symm a = ⟨i, h⟩ := Fin.ext hi.symm
      rw [← this]; simp
  · simp only [num_mk]
    simp only [reduceCtorEq, false_and, and_false, or_false, false_iff]
    have := rk_lt a
    omega

include hm in
theorem numValue_ln (a : A) : numValue (mk .ln a) = 2 ^ rk a := by
  refine value_eq_pow m hm _ _ (rk_lt a).le fun i => ?_
  unfold posEnum
  split_ifs with h
  · simp only [num_mk]
    simp only [reduceCtorEq, or_true, true_and, false_and, or_false, rk]
    constructor
    · rintro rfl; simp
    · intro hi
      have : (σ (A := A)).symm a = ⟨i, h⟩ := Fin.ext hi.symm
      rw [← this]; simp
  · simp only [num_mk]
    simp only [reduceCtorEq, false_and, and_false, or_false, false_iff]
    have := rk_lt a
    omega

include hm in
theorem numValue_bb (a : A) : numValue (mk .bb a) = 2 ^ Fintype.card A := by
  refine value_eq_pow m hm _ _ le_rfl fun i => ?_
  unfold posEnum
  split_ifs with h
  · simp [num_mk]; omega
  · simp [num_mk, hm]; omega

include hm in
theorem numValue_cl (a : A) (ha : IsCl a) : numValue (mk .cl a) = 2 ^ Fintype.card A := by
  refine value_eq_pow m hm _ _ le_rfl fun i => ?_
  unfold posEnum
  split_ifs with h
  · simp [num_mk]; omega
  · simp [num_mk, hm, ha]; omega

end Values

/-! ### The cuts of the image -/

section Cuts

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]
variable (W : rInterp.Map A → Prop)

theorem cut_lp (a : A) : Cut W (mk .lp a) ↔ ¬ W (mk .pv a) := by
  unfold Cut
  simp only [forall_mk, exists_mk, inX_mk, inY_mk]
  simp

theorem cut_ln (a : A) : Cut W (mk .ln a) ↔ ¬ W (mk .nv a) := by
  unfold Cut
  simp only [forall_mk, exists_mk, inX_mk, inY_mk]
  simp

/-- `W` misses a variable of `[n]`. -/
def Proper : Prop := ∃ v, DCInN v ∧ ¬ W v

theorem proper_iff : Proper W ↔ ∃ a, ¬ W (mk .pv a) ∨ ¬ W (mk .nv a) := by
  unfold Proper
  simp only [exists_mk, inN_mk]
  constructor
  · rintro ⟨t, a, ht, h⟩
    rcases ht with rfl | rfl
    · exact ⟨a, Or.inl h⟩
    · exact ⟨a, Or.inr h⟩
  · rintro ⟨a, h | h⟩
    · exact ⟨_, a, Or.inl rfl, h⟩
    · exact ⟨_, a, Or.inr rfl, h⟩

theorem cut_bb (hp : Proper W) (a : A) :
    Cut W (mk .bb a) ↔ W (mk .pv a) ∧ W (mk .nv a) := by
  rw [proper_iff] at hp
  obtain ⟨b, hb⟩ := hp
  unfold Cut
  simp only [forall_mk, exists_mk, inX_mk, inY_mk]
  simp only [reduceCtorEq, true_and, false_and, or_false, false_or, and_imp]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨h _ _ (Or.inl rfl) rfl, h _ _ (Or.inr rfl) rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t b ht hab => ?_, ?_⟩
    · subst hab
      rcases ht with rfl | rfl
      · exact h1
      · exact h2
    · rcases hb with hb | hb
      · exact ⟨_, b, Or.inl rfl, hb⟩
      · exact ⟨_, b, Or.inr rfl, hb⟩

theorem cut_cl (hp : Proper W) (c : A) (hc : IsCl c) :
    Cut W (mk .cl c) ↔
      (∀ b, PosIn c b → W (mk .nv b)) ∧ (∀ b, NegIn c b → W (mk .pv b)) := by
  rw [proper_iff] at hp
  obtain ⟨b, hb⟩ := hp
  unfold Cut
  simp only [forall_mk, exists_mk, inX_mk, inY_mk]
  simp only [reduceCtorEq, true_and, false_and, or_false, false_or, and_imp, hc, and_true]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨fun b hb => h _ _ (Or.inl ⟨rfl, hb⟩), fun b hb => h _ _ (Or.inr ⟨rfl, hb⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t b ht => ?_, ?_⟩
    · rcases ht with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact h1 b h
      · exact h2 b h
    · rcases hb with hb | hb
      · exact ⟨_, b, Or.inl rfl, hb⟩
      · exact ⟨_, b, Or.inr rfl, hb⟩

end Cuts

/-! ### The cut sum of the image -/

section Sum

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

noncomputable instance : Fintype (rInterp.Map A) :=
  inferInstanceAs (Fintype (RTag × (Fin 1 → A)))

theorem sum_map (G : rInterp.Map A → ℕ) :
    ∑ q, G q = ∑ t : RTag, ∑ a : A, G (mk t a) := by
  refine (Fintype.sum_prod_type (G : RTag × (Fin 1 → A) → ℕ)).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) A) _ _ fun f => ?_
  rw [mk_surj (t, f)]
  rfl

theorem sum_tags (F : RTag → ℕ) :
    ∑ t, F t = F .lp + F .ln + F .bb + F .cl + F .pv + F .nv + F .ps + F .tp := by
  rw [show (Finset.univ : Finset RTag) = {.lp, .ln, .bb, .cl, .pv, .nv, .ps, .tp} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_false, not_false_eq_true, Finset.sum_singleton]
  ring

open Classical in
theorem cutSum_eq (m : A) (hm : IsMax' m) (W : rInterp.Map A → Prop) (hp : Proper W) :
    cutSum (rInterp.Map A) W =
      (∑ a, if W (mk .pv a) then 0 else 2 ^ rk a) + (∑ a, if W (mk .nv a) then 0 else 2 ^ rk a) +
      (∑ a, if W (mk .pv a) ∧ W (mk .nv a) then 2 ^ Fintype.card A else 0) +
      (∑ a, if IsCl a ∧ (∀ b, PosIn a b → W (mk .nv b)) ∧ (∀ b, NegIn a b → W (mk .pv b))
        then 2 ^ Fintype.card A else 0) := by
  unfold cutSum
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, sum_map, sum_tags]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, slot_mk, reduceCtorEq, false_or, or_false,
    true_or, or_true, false_and, and_false, ite_false, Finset.sum_const_zero, add_zero, true_and,
    cut_lp, cut_ln, cut_bb W hp, numValue_lp m hm, numValue_ln m hm, numValue_bb m hm]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => by by_cases h : W (mk .pv a) <;> simp [h]
      · exact Finset.sum_congr rfl fun a _ => by by_cases h : W (mk .nv a) <;> simp [h]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : IsCl a
    · simp only [hc, true_and, cut_cl W hp a hc, numValue_cl m hm a hc]
    · simp [hc]

theorem sum_pow_rk : (∑ a : A, 2 ^ rk a) + 1 = 2 ^ Fintype.card A := by
  have h1 : (∑ a : A, 2 ^ rk a) = ∑ i : Fin (Fintype.card A), 2 ^ (i : ℕ) := by
    refine Fintype.sum_equiv (σ (A := A)).symm.toEquiv _ _ fun a => rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
  generalize Fintype.card A = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

end Sum

/-! ### Correctness -/

section Correct

variable (A : Type) [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem sat_iff_notInDelta : Satisfiable A ↔ NotInDelta (rInterp.Map A) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨m, hm⟩ := Finite.exists_max (id : A → A)
  have hm' : IsMax' m := hm
  have hsum := sum_pow_rk (A := A)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  constructor
  · rintro ⟨ν, hν⟩
    obtain ⟨W, hWP, hWN, hWsub⟩ : ∃ W : rInterp.Map A → Prop, (∀ a, W (mk .pv a) ↔ ν a) ∧
        (∀ a, W (mk .nv a) ↔ ¬ ν a) ∧ (∀ v, W v → DCInN v) := by
      refine ⟨fun v => ∃ a, (v = mk .pv a ∧ ν a) ∨ (v = mk .nv a ∧ ¬ ν a), fun a => ?_,
        fun a => ?_, fun v hv => ?_⟩
      · simp only [mk_inj]; simp
      · simp only [mk_inj]; simp
      · obtain ⟨a, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hv <;> simp [inN_mk]
    have hp : Proper W := by
      rw [proper_iff]
      refine ⟨a₀, ?_⟩
      rw [hWP, hWN]
      tauto
    refine ⟨W, hWsub, hp, ?_⟩
    rw [cutSum_eq m hm' W hp, denValue_image m hm']
    have h3 : (∑ a, if W (mk .pv a) ∧ W (mk .nv a) then 2 ^ Fintype.card A else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp only [hWP, hWN]; simp
    have h4 : (∑ a, if IsCl a ∧ (∀ b, PosIn a b → W (mk .nv b)) ∧
        (∀ b, NegIn a b → W (mk .pv b)) then 2 ^ Fintype.card A else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      refine ite_eq_right ?_
      rintro ⟨hc, h1, h2⟩
      obtain ⟨x, hx⟩ := hν c hc
      rcases hx with ⟨hpx, hx⟩ | ⟨hnx, hx⟩
      · exact (hWN x).mp (h1 x hpx) hx
      · exact hx ((hWP x).mp (h2 x hnx))
    have h12 : (∑ a, if W (mk .pv a) then 0 else 2 ^ rk a) +
        (∑ a, if W (mk .nv a) then 0 else 2 ^ rk a) = ∑ a : A, 2 ^ rk a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hWP, hWN]
      by_cases h : ν a <;> simp [h]
    omega
  · rintro ⟨W, -, hp, hlt⟩
    rw [cutSum_eq m hm' W hp, denValue_image m hm'] at hlt
    set S1 := ∑ a, if W (mk .pv a) then 0 else 2 ^ rk a
    set S2 := ∑ a, if W (mk .nv a) then 0 else 2 ^ rk a
    set S3 := ∑ a, if W (mk .pv a) ∧ W (mk .nv a) then 2 ^ Fintype.card A else 0 with hS3
    set S4 := ∑ a, if IsCl a ∧ (∀ b, PosIn a b → W (mk .nv b)) ∧
      (∀ b, NegIn a b → W (mk .pv b)) then 2 ^ Fintype.card A else 0 with hS4
    -- no constraint of weight `2 ^ |A|` is cut
    have hnb : ∀ a, ¬ (W (mk .pv a) ∧ W (mk .nv a)) := by
      intro a ha
      have : 2 ^ Fintype.card A ≤ S3 := by
        have := Finset.single_le_sum (f := fun a => if W (mk .pv a) ∧ W (mk .nv a) then
          2 ^ Fintype.card A else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simpa [ha] using this
      omega
    have hnc : ∀ c, IsCl c → ¬ ((∀ b, PosIn c b → W (mk .nv b)) ∧
        (∀ b, NegIn c b → W (mk .pv b))) := by
      intro c hc h
      have : 2 ^ Fintype.card A ≤ S4 := by
        have := Finset.single_le_sum (f := fun a => if IsCl a ∧
          (∀ b, PosIn a b → W (mk .nv b)) ∧ (∀ b, NegIn a b → W (mk .pv b)) then
          2 ^ Fintype.card A else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        rwa [ite_eq_left ⟨hc, h⟩] at this
      omega
    -- every element has exactly one of its two variables in `W`
    have hone : ∀ a, W (mk .pv a) ∨ W (mk .nv a) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, hpa, hna⟩ := hcon
      let g : A → ℕ := fun a => (if W (mk .pv a) then 0 else 2 ^ rk a) +
        (if W (mk .nv a) then 0 else 2 ^ rk a)
      have hg : ∀ b, 2 ^ rk b ≤ g b := fun b => by
        have := hnb b
        by_cases h1 : W (mk .pv b) <;> by_cases h2 : W (mk .nv b) <;> simp_all [g]
      have hga : g a = 2 ^ rk a + 2 ^ rk a := by simp [g, hpa, hna]
      have h12 : S1 + S2 = ∑ b, g b := by rw [← Finset.sum_add_distrib]
      have hle : (∑ b : A, 2 ^ rk b) + 2 ^ rk a ≤ ∑ b, g b := by
        rw [← Finset.add_sum_erase Finset.univ (fun b => 2 ^ rk b) (Finset.mem_univ a),
          ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a), hga]
        have := Finset.sum_le_sum (s := Finset.univ.erase a) fun b _ => hg b
        omega
      have hpos : 1 ≤ 2 ^ rk a := Nat.one_le_two_pow
      omega
    refine ⟨fun a => W (mk .pv a), fun c hc => ?_⟩
    by_contra hcon
    push Not at hcon
    refine hnc c hc ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have := (hcon b).1 hb
      exact (hone b).resolve_left this
    · exact (hcon b).2 hb

end Correct

/-- **The reduction**: SAT reduces to the membership problem, by an ordered first-order
interpretation whose images are all well-formed. -/
noncomputable def satReduction : SAT ≤ᶠᵒ[≤] (wellFormed ⊓ problem) :=
  OrderedFOReduction.withInvariant
    { Tag := RTag
      dim := 1
      toInterpretation := rInterp
      correct := fun A _ _ _ _ => sat_iff_notInDelta A }
    wellFormed (fun _ _ _ _ _ => realize_wfSentence.mpr wf_image)

end Proof
