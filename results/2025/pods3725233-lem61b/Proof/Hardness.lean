import Proof.Sem

/-!
# NP-hardness: an ordered first-order reduction from SAT

The paper reduces from Hitting Set with the coordinate `1/(k+1)` on every element.
With the threshold `k` given in unary (as in the library's Hitting Set), writing
`k + 1` in binary is counting, which a first-order reduction cannot do. We reduce from
SAT instead, with the same shape of constraints, and replace the uniform coordinate
by powers of two along the input order, which a first-order reduction can write.

For a CNF instance on the universe `A` (`N = |A|` elements, `r a` the rank of `a`):

* variables `p_a` (tag `vP`) and `n_a` (tag `vN`) for every `a`;
* entries `(∅, {p_a})` and `(∅, {n_a})` with coordinate `2^{r a} / 2^N` (tags `e1`, `e2`),
  `({p_a, n_a}, all)` with coordinate `1` (tag `e3`), and, for every clause `c`,
  `(literals of c, all)` with coordinate `1` (tag `e4`, coordinate `0` for non-clauses);
* bit positions: two copies of `A` (tags `p1`, `p2`), the first below the second.

A set `V` with sum below `1` must leave out one of `p_a`, `n_a` for each `a`, a literal
of each clause, and, since the coordinates of the `e1`/`e2` entries sum to
`1 - 2^{-N}`, it must leave out exactly one of `p_a`, `n_a`: a satisfying assignment.
Every `V` has a positive sum, so `2^N δ̂ ∈ Δ(DC)`: the promise holds.
-/

namespace DCProof

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The tags of the reduction. -/
inductive HTag : Type
  | vP | vN | e1 | e2 | e3 | e4 | p1 | p2
  deriving DecidableEq

instance : Fintype HTag where
  elems := {HTag.vP, HTag.vN, HTag.e1, HTag.e2, HTag.e3, HTag.e4, HTag.p1, HTag.p2}
  complete := by
    intro t
    cases t <;> decide

instance : Nonempty HTag := ⟨HTag.vP⟩

/-- The order of the tags. -/
def tagRank : HTag → ℕ
  | .vP => 0 | .vN => 1 | .e1 => 2 | .e2 => 3 | .e3 => 4 | .e4 => 5 | .p1 => 6 | .p2 => 7

theorem tagRank_injective : Function.Injective tagRank := by
  intro t t' h
  cases t <;> cases t' <;> simp_all [tagRank]

/-- The ordered expansion of the language of CNF instances. -/
abbrev satOrd : Language := Language.sat.sum Language.order

section Builders

variable {α : Type}

abbrev isClSym : satOrd.Relations 1 := Sum.inl satIsClause
abbrev posInSym : satOrd.Relations 2 := Sum.inl satPosIn
abbrev negInSym : satOrd.Relations 2 := Sum.inl satNegIn

def isClF (x : α) : satOrd.Formula α := Relations.formula₁ isClSym (Term.var x)
def posInF (c x : α) : satOrd.Formula α :=
  Relations.formula₂ posInSym (Term.var c) (Term.var x)
def negInF (c x : α) : satOrd.Formula α :=
  Relations.formula₂ negInSym (Term.var c) (Term.var x)
def leAF (x y : α) : satOrd.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)
def eqAF (x y : α) : satOrd.Formula α := Term.equal (Term.var x) (Term.var y)
noncomputable def minAF (x : α) : satOrd.Formula α := fo%[x] ∀ y, leAF⟨x, y⟩

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_isClF {x : α} : (isClF x).Realize v ↔ RelMap satIsClause ![v x] := by
  rw [isClF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_posInF {c x : α} :
    (posInF c x).Realize v ↔ RelMap satPosIn ![v c, v x] := by
  rw [posInF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_negInF {c x : α} :
    (negInF c x).Realize v ↔ RelMap satNegIn ![v c, v x] := by
  rw [negInF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_leAF {x y : α} : (leAF x y).Realize v ↔ v x ≤ v y := by
  simp [leAF, Formula.realize_rel₂]
@[simp] theorem realize_eqAF {x y : α} : (eqAF x y).Realize v ↔ v x = v y := by
  simp [eqAF]
@[simp] theorem realize_minAF {x : α} : (minAF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp [minAF, Fin.forall_fin_succ_pi]

end Builders

/-! ### The interpretation -/

def varTF : HTag → satOrd.Formula (Fin 1 × Fin 1)
  | .vP => ⊤ | .vN => ⊤ | _ => ⊥
def entTF : HTag → satOrd.Formula (Fin 1 × Fin 1)
  | .e1 => ⊤ | .e2 => ⊤ | .e3 => ⊤ | .e4 => ⊤ | _ => ⊥
def posTF : HTag → satOrd.Formula (Fin 1 × Fin 1)
  | .p1 => ⊤ | .p2 => ⊤ | _ => ⊥
noncomputable def leTF (t t' : HTag) : satOrd.Formula (Fin 2 × Fin 1) :=
  if tagRank t < tagRank t' then ⊤ else if t = t' then leAF (0, 0) (1, 0) else ⊥
def inXTF : HTag → HTag → satOrd.Formula (Fin 2 × Fin 1)
  | .e3, .vP => eqAF (0, 0) (1, 0)
  | .e3, .vN => eqAF (0, 0) (1, 0)
  | .e4, .vP => posInF (0, 0) (1, 0)
  | .e4, .vN => negInF (0, 0) (1, 0)
  | _, _ => ⊥
def inYTF : HTag → HTag → satOrd.Formula (Fin 2 × Fin 1)
  | .e1, .vP => eqAF (0, 0) (1, 0)
  | .e2, .vN => eqAF (0, 0) (1, 0)
  | .e3, .vP => ⊤ | .e3, .vN => ⊤
  | .e4, .vP => ⊤ | .e4, .vN => ⊤
  | _, _ => ⊥
def bitCTF : HTag → HTag → satOrd.Formula (Fin 2 × Fin 1)
  | .e1, .p1 => eqAF (0, 0) (1, 0)
  | .e2, .p1 => eqAF (0, 0) (1, 0)
  | .e3, .p1 => eqAF (0, 0) (1, 0)
  | .e4, .p2 => eqAF (0, 0) (1, 0)
  | _, _ => ⊥
def bitNTF : HTag → HTag → satOrd.Formula (Fin 2 × Fin 1)
  | .e1, .p1 => eqAF (0, 0) (1, 0)
  | .e2, .p1 => eqAF (0, 0) (1, 0)
  | .e3, .p1 => eqAF (0, 0) (1, 0)
  | .e4, .p1 => isClF (0, 0) ⊓ eqAF (0, 0) (1, 0)
  | _, _ => ⊥
noncomputable def bitDTF : HTag → HTag → satOrd.Formula (Fin 2 × Fin 1)
  | .e1, .p2 => minAF (1, 0)
  | .e2, .p2 => minAF (1, 0)
  | .e3, .p1 => eqAF (0, 0) (1, 0)
  | .e4, .p1 => eqAF (0, 0) (1, 0)
  | _, _ => ⊥

/-- The interpretation of a degree-constraint instance in a CNF instance. -/
noncomputable def hInterp : FOInterpretation satOrd Spec.L HTag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .var => fun t => varTF (t 0)
    | _, .entry => fun t => entTF (t 0)
    | _, .posn => fun t => posTF (t 0)
    | _, .le => fun t => leTF (t 0) (t 1)
    | _, .inX => fun t => inXTF (t 0) (t 1)
    | _, .inY => fun t => inYTF (t 0) (t 1)
    | _, .bitC => fun t => bitCTF (t 0) (t 1)
    | _, .bitN => fun t => bitNTF (t 0) (t 1)
    | _, .bitD => fun t => bitDTF (t 0) (t 1)

/-! ### The points and the relations -/

section Points

variable {A : Type}

/-- The point of tag `t` over `a`. -/
def pt (t : HTag) (a : A) : hInterp.Map A := (t, fun _ => a)

theorem pt_surj (u : hInterp.Map A) : ∃ t a, u = pt t a :=
  ⟨u.1, u.2 0, Prod.ext rfl (funext fun i => congrArg u.2 (Subsingleton.elim i 0))⟩

theorem pt_eq_iff {t t' : HTag} {a a' : A} : pt t a = pt t' a' ↔ t = t' ∧ a = a' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) 0⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pt_injective (t : HTag) : Function.Injective (pt (A := A) t) :=
  fun _ _ h => (pt_eq_iff.mp h).2

end Points

section Rel

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- Clause and literal predicates of the input. -/
def SCl (c : A) : Prop := RelMap satIsClause ![c]
def SPos (c x : A) : Prop := RelMap satPosIn ![c, x]
def SNeg (c x : A) : Prop := RelMap satNegIn ![c, x]

@[simp] theorem h_var (t : HTag) (a : A) : DCVar (pt t a) ↔ t = .vP ∨ t = .vN := by
  rw [DCVar, pt, FOInterpretation.relMap_map]
  cases t <;> simp [hInterp, varTF]

@[simp] theorem h_ent (t : HTag) (a : A) :
    DCEntry (pt t a) ↔ t = .e1 ∨ t = .e2 ∨ t = .e3 ∨ t = .e4 := by
  rw [DCEntry, pt, FOInterpretation.relMap_map]
  cases t <;> simp [hInterp, entTF]

@[simp] theorem h_pos (t : HTag) (a : A) : DCPosn (pt t a) ↔ t = .p1 ∨ t = .p2 := by
  rw [DCPosn, pt, FOInterpretation.relMap_map]
  cases t <;> simp [hInterp, posTF]

theorem h_le (t t' : HTag) (a a' : A) :
    DCLe (pt t a) (pt t' a') ↔ tagRank t < tagRank t' ∨ (t = t' ∧ a ≤ a') := by
  rw [DCLe, pt, pt, FOInterpretation.relMap_map]
  by_cases h1 : tagRank t < tagRank t'
  · simp [hInterp, leTF, h1]
  · by_cases h2 : t = t'
    · subst h2; simp [hInterp, leTF]
    · simp [hInterp, leTF, h1, h2]

@[simp] theorem h_inX (t t' : HTag) (a a' : A) :
    DCInX (pt t a) (pt t' a') ↔ (t = .e3 ∧ (t' = .vP ∨ t' = .vN) ∧ a = a') ∨
      (t = .e4 ∧ t' = .vP ∧ SPos a a') ∨ (t = .e4 ∧ t' = .vN ∧ SNeg a a') := by
  rw [DCInX, pt, pt, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [hInterp, inXTF, SPos, SNeg]

@[simp] theorem h_inY (t t' : HTag) (a a' : A) :
    DCInY (pt t a) (pt t' a') ↔ (t = .e1 ∧ t' = .vP ∧ a = a') ∨ (t = .e2 ∧ t' = .vN ∧ a = a') ∨
      ((t = .e3 ∨ t = .e4) ∧ (t' = .vP ∨ t' = .vN)) := by
  rw [DCInY, pt, pt, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [hInterp, inYTF]

@[simp] theorem h_bitC (t t' : HTag) (a a' : A) :
    DCBitC (pt t a) (pt t' a') ↔ ((t = .e1 ∨ t = .e2 ∨ t = .e3) ∧ t' = .p1 ∧ a = a') ∨
      (t = .e4 ∧ t' = .p2 ∧ a = a') := by
  rw [DCBitC, pt, pt, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [hInterp, bitCTF]

@[simp] theorem h_bitN (t t' : HTag) (a a' : A) :
    DCBitN (pt t a) (pt t' a') ↔ ((t = .e1 ∨ t = .e2 ∨ t = .e3) ∧ t' = .p1 ∧ a = a') ∨
      (t = .e4 ∧ t' = .p1 ∧ SCl a ∧ a = a') := by
  rw [DCBitN, pt, pt, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [hInterp, bitNTF, SCl]

@[simp] theorem h_bitD (t t' : HTag) (a a' : A) :
    DCBitD (pt t a) (pt t' a') ↔ ((t = .e1 ∨ t = .e2) ∧ t' = .p2 ∧ ∀ y, a' ≤ y) ∨
      ((t = .e3 ∨ t = .e4) ∧ t' = .p1 ∧ a = a') := by
  rw [DCBitD, pt, pt, FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [hInterp, bitDTF]

end Rel

/-! ### Well-formedness of the image -/

theorem wfSentence_of' {B : Type} [Spec.L.Structure B] (hlin : IsLinOrd (DCLe (A := B)))
    (hsort : ∀ x : B, (DCVar x ∨ DCEntry x ∨ DCPosn x) ∧ ¬ (DCVar x ∧ DCEntry x) ∧
      ¬ (DCVar x ∧ DCPosn x) ∧ ¬ (DCEntry x ∧ DCPosn x))
    (hX : ∀ x y : B, DCInX x y → DCEntry x ∧ DCVar y)
    (hY : ∀ x y : B, DCInY x y → DCEntry x ∧ DCVar y)
    (hC : ∀ x y : B, DCBitC x y → DCEntry x ∧ DCPosn y)
    (hN : ∀ x y : B, DCBitN x y → DCEntry x ∧ DCPosn y)
    (hD : ∀ x y : B, DCBitD x y → DCEntry x ∧ DCPosn y) : B ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  exact ⟨fun _ => hlin.1 _, fun _ => hlin.2.1 _ _ _, fun _ => hlin.2.2.1 _ _,
    fun _ => hlin.2.2.2 _ _, fun _ => (hsort _).1, fun _ => (hsort _).2, fun _ => hX _ _,
    fun _ => hY _ _, fun _ => hC _ _, fun _ => hN _ _, fun _ => hD _ _⟩

theorem isLinOrd_le' {B : Type} [LinearOrder B] : IsLinOrd (fun x y : B => x ≤ y) :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

section Image

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

theorem h_isLinOrd : IsLinOrd (DCLe (A := hInterp.Map A)) := by
  refine isLinOrd_of_key (isLinOrd_lexRel isLinOrd_le' isLinOrd_le')
    (fun u : hInterp.Map A => (tagRank u.1, u.2 0)) ?_ ?_
  · intro u u' h
    obtain ⟨t, a, rfl⟩ := pt_surj u
    obtain ⟨t', a', rfl⟩ := pt_surj u'
    simp only [pt, Prod.mk.injEq] at h
    rw [pt_eq_iff]
    exact ⟨tagRank_injective h.1, h.2⟩
  · intro u u'
    obtain ⟨t, a, rfl⟩ := pt_surj u
    obtain ⟨t', a', rfl⟩ := pt_surj u'
    rw [h_le]
    simp only [pt, lexRel]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl ⟨h.le, h.ne⟩
      · exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (lt_of_le_of_ne h1 h2)
      · exact Or.inr ⟨tagRank_injective h1, h2⟩

theorem h_wf : hInterp.Map A ⊨ wfSentence := by
  refine wfSentence_of' h_isLinOrd (fun x => ?_) (fun x y => ?_) (fun x y => ?_)
    (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
  · obtain ⟨t, a, rfl⟩ := pt_surj x
    cases t <;> simp
  all_goals
    obtain ⟨t, a, rfl⟩ := pt_surj x
    obtain ⟨t', a', rfl⟩ := pt_surj y
    cases t <;> cases t' <;> simp

end Image

/-! ### The positions and the numbers of the image -/

section Numbers

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

/-- The order isomorphism with `Fin K`. -/
noncomputable def hσ (A : Type) [LinearOrder A] [Fintype A] : Fin (Fintype.card A) ≃o A :=
  Fintype.orderIsoFinOfCardEq A rfl

/-- The rank of an element of the input. -/
noncomputable def hr (a : A) : ℕ := ((hσ A).symm a : ℕ)

/-- The positions of the image, in increasing order. -/
noncomputable def posEnum : Fin (Fintype.card A + Fintype.card A) → hInterp.Map A :=
  Fin.append (fun i => pt .p1 (hσ A i)) (fun i => pt .p2 (hσ A i))

theorem h_binEnum : BinEnum (DCLe (A := hInterp.Map A)) DCPosn (posEnum (A := A)) where
  injective := by
    intro i j h
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [posEnum, Fin.append_left, Fin.append_right] at h <;>
      simp_all [pt_eq_iff]
  posn_iff := by
    intro q
    obtain ⟨t, a, rfl⟩ := pt_surj q
    rw [h_pos]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Fin.castAdd _ ((hσ A).symm a), by simp only [posEnum, Fin.append_left]; simp⟩
      · exact ⟨Fin.natAdd _ ((hσ A).symm a), by simp only [posEnum, Fin.append_right]; simp⟩
    · rintro ⟨p, hp⟩
      induction p using Fin.addCases <;>
        simp only [posEnum, Fin.append_left, Fin.append_right] at hp <;>
        simp_all [pt_eq_iff]
  le_iff := by
    intro p p'
    have hK : ∀ i : Fin (Fintype.card A), (i : ℕ) < Fintype.card A := fun i => i.isLt
    induction p using Fin.addCases <;> induction p' using Fin.addCases <;>
      simp only [posEnum, Fin.append_left, Fin.append_right, h_le, tagRank] <;>
      simp only [Fin.le_iff_val_le_val, Fin.coe_castAdd, Fin.coe_natAdd, (hσ A).le_iff_le] <;>
      norm_num
    · rename_i i j; have := hK i; omega
    · rename_i i j; have := hK j; omega

theorem bitRank_p1 (a : A) : bitRank DCLe DCPosn (pt (A := A) .p1 a) = hr a := by
  have : pt (A := A) .p1 a = posEnum (Fin.castAdd _ ((hσ A).symm a)) := by
    simp only [posEnum, Fin.append_left]; simp
  rw [this, h_binEnum.bitRank_eq]
  rfl

theorem bitRank_p2 (a : A) :
    bitRank DCLe DCPosn (pt (A := A) .p2 a) = Fintype.card A + hr a := by
  have : pt (A := A) .p2 a = posEnum (Fin.natAdd _ ((hσ A).symm a)) := by
    simp only [posEnum, Fin.append_right]; simp
  rw [this, h_binEnum.bitRank_eq]
  rfl

theorem binNum_single {B : Type} {Le : B → B → Prop} {Posn b : B → Prop} {u : B} (hu : Posn u)
    (hb : ∀ q, b q ↔ q = u) : binNum Le Posn b = 2 ^ bitRank Le Posn u := by
  have : {p | Posn p ∧ b p} = ({u} : Set B) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hb]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
  rw [binNum, this, finsum_mem_singleton]

/-- The least element of the input. -/
noncomputable def hmin [Nonempty A] : A := hσ A ⟨0, Fintype.card_pos⟩

theorem hmin_le [Nonempty A] (y : A) : hmin ≤ y := by
  rw [hmin, ← (hσ A).apply_symm_apply y, (hσ A).le_iff_le]
  exact Fin.zero_le _

theorem le_all_iff [Nonempty A] (a : A) : (∀ y, a ≤ y) ↔ a = hmin :=
  ⟨fun h => le_antisymm (h _) (hmin_le a), fun h y => h ▸ hmin_le y⟩

theorem hr_min [Nonempty A] : hr (hmin : A) = 0 := by
  simp [hr, hmin]

variable [Nonempty A]

theorem num_e12 (t : HTag) (ht : t = .e1 ∨ t = .e2) (a : A) :
    Spec.numOf (pt t a) = 2 ^ hr a := by
  rw [Spec.numOf, binNum_single (u := pt .p1 a) (by simp) (fun q => ?_), bitRank_p1]
  obtain ⟨t', a', rfl⟩ := pt_surj q
  rcases ht with rfl | rfl <;> simp [pt_eq_iff, eq_comm]

theorem den_e12 (t : HTag) (ht : t = .e1 ∨ t = .e2) (a : A) :
    Spec.denOf (pt t a) = 2 ^ Fintype.card A := by
  rw [Spec.denOf, binNum_single (u := pt .p2 (hmin : A)) (by simp) (fun q => ?_), bitRank_p2,
    hr_min, add_zero]
  obtain ⟨t', a', rfl⟩ := pt_surj q
  rcases ht with rfl | rfl <;> simp [pt_eq_iff, le_all_iff]

theorem num_e3 (a : A) : Spec.numOf (pt .e3 a) = 2 ^ hr a := by
  rw [Spec.numOf, binNum_single (u := pt .p1 a) (by simp) (fun q => ?_), bitRank_p1]
  obtain ⟨t', a', rfl⟩ := pt_surj q
  simp [pt_eq_iff, eq_comm]

theorem den_e34 (t : HTag) (ht : t = .e3 ∨ t = .e4) (a : A) : Spec.denOf (pt t a) = 2 ^ hr a := by
  rw [Spec.denOf, binNum_single (u := pt .p1 a) (by simp) (fun q => ?_), bitRank_p1]
  obtain ⟨t', a', rfl⟩ := pt_surj q
  rcases ht with rfl | rfl <;> simp [pt_eq_iff, eq_comm]

open Classical in
theorem num_e4 (c : A) : Spec.numOf (pt .e4 c) = if SCl c then 2 ^ hr c else 0 := by
  by_cases hc : SCl c
  · rw [if_pos hc, Spec.numOf, binNum_single (u := pt .p1 c) (by simp) (fun q => ?_), bitRank_p1]
    obtain ⟨t', a', rfl⟩ := pt_surj q
    simp [pt_eq_iff, eq_comm, hc]
  · rw [if_neg hc, Spec.numOf]
    rw [binNum_congr (b' := fun _ => False) (fun q => ?_), binNum_bot]
    obtain ⟨t', a', rfl⟩ := pt_surj q
    simp [hc]

/-- The coordinate of the `e1`/`e2` entries. -/
noncomputable def hw (a : A) : ℝ := (2 : ℝ) ^ hr a / 2 ^ Fintype.card A

theorem delta_e12 (t : HTag) (ht : t = .e1 ∨ t = .e2) (a : A) : Spec.deltaOf (pt t a) = hw a := by
  rw [Spec.deltaOf, num_e12 t ht, den_e12 t ht, hw]
  push_cast; rfl

theorem delta_e3 (a : A) : Spec.deltaOf (pt .e3 a) = 1 := by
  rw [Spec.deltaOf, num_e3, den_e34 _ (Or.inl rfl)]
  have : ((2 ^ hr a : ℕ) : ℝ) ≠ 0 := by positivity
  exact div_self this

open Classical in
theorem delta_e4 (c : A) : Spec.deltaOf (pt .e4 c) = if SCl c then 1 else 0 := by
  rw [Spec.deltaOf, num_e4, den_e34 _ (Or.inr rfl)]
  have : ((2 ^ hr c : ℕ) : ℝ) ≠ 0 := by positivity
  split_ifs
  · exact div_self this
  · simp

theorem hw_pos (a : A) : 0 < hw a := by unfold hw; positivity

theorem hw_ge (a : A) : 1 / 2 ^ Fintype.card A ≤ hw a := by
  unfold hw
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_pow₀ (by norm_num)

theorem sum_hw : ∑ a : A, hw a = 1 - 1 / 2 ^ Fintype.card A := by
  have h1 : ∑ a : A, hw a = (∑ i : Fin (Fintype.card A), (2 : ℝ) ^ (i : ℕ)) /
      2 ^ Fintype.card A := by
    rw [Finset.sum_div]
    exact Fintype.sum_equiv (hσ A).symm.toEquiv _ _ (fun a => rfl)
  have h2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i), h2]
  field_simp

end Numbers

/-! ### Which entries a set of variables cuts -/

theorem HTag.forall_iff {P : HTag → Prop} :
    (∀ t, P t) ↔ P .vP ∧ P .vN ∧ P .e1 ∧ P .e2 ∧ P .e3 ∧ P .e4 ∧ P .p1 ∧ P .p2 := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ t
    cases t <;> assumption

theorem forall_pt {A : Type} {P : hInterp.Map A → Prop} :
    (∀ u, P u) ↔ ∀ t a, P (pt t a) := by
  constructor
  · intro h t a; exact h _
  · intro h u
    obtain ⟨t, a, rfl⟩ := pt_surj u
    exact h t a

theorem exists_pt {A : Type} {P : hInterp.Map A → Prop} :
    (∃ u, P u) ↔ ∃ t a, P (pt t a) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, a, rfl⟩ := pt_surj u
    exact ⟨t, a, hu⟩
  · rintro ⟨t, a, h⟩; exact ⟨_, h⟩

section Cut

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]
  (V : hInterp.Map A → Prop)

theorem cut_e1 (a : A) : CutV V (pt .e1 a) ↔ ¬ V (pt .vP a) := by
  unfold CutV
  simp only [forall_pt (P := fun v => DCVar v → DCInX _ v → V v),
    forall_pt (P := fun v => DCVar v → DCInY _ v → V v), HTag.forall_iff]
  simp

theorem cut_e2 (a : A) : CutV V (pt .e2 a) ↔ ¬ V (pt .vN a) := by
  unfold CutV
  simp only [forall_pt (P := fun v => DCVar v → DCInX _ v → V v),
    forall_pt (P := fun v => DCVar v → DCInY _ v → V v), HTag.forall_iff]
  simp

variable {V}

theorem cut_e3 (hmiss : ∃ v, DCVar v ∧ ¬ V v) (a : A) :
    CutV V (pt .e3 a) ↔ V (pt .vP a) ∧ V (pt .vN a) := by
  have hm : ¬ ∀ v, DCVar v → V v := fun h => let ⟨v, hv, hn⟩ := hmiss; hn (h v hv)
  unfold CutV
  have hY : (∀ v, DCVar v → DCInY (pt .e3 a) v → V v) ↔ ∀ v, DCVar v → V v := by
    refine forall_congr' fun v => ?_
    obtain ⟨t, b, rfl⟩ := pt_surj v
    cases t <;> simp
  rw [hY]
  simp only [forall_pt (P := fun v => DCVar v → DCInX _ v → V v), HTag.forall_iff]
  simp only [h_ent, h_var, h_inX]
  simp [hm]

theorem cut_e4 (hmiss : ∃ v, DCVar v ∧ ¬ V v) (c : A) :
    CutV V (pt .e4 c) ↔ (∀ x, SPos c x → V (pt .vP x)) ∧ (∀ x, SNeg c x → V (pt .vN x)) := by
  have hm : ¬ ∀ v, DCVar v → V v := fun h => let ⟨v, hv, hn⟩ := hmiss; hn (h v hv)
  unfold CutV
  have hY : (∀ v, DCVar v → DCInY (pt .e4 c) v → V v) ↔ ∀ v, DCVar v → V v := by
    refine forall_congr' fun v => ?_
    obtain ⟨t, b, rfl⟩ := pt_surj v
    cases t <;> simp
  rw [hY]
  simp only [forall_pt (P := fun v => DCVar v → DCInX _ v → V v), HTag.forall_iff]
  simp only [h_ent, h_var, h_inX]
  simp [hm]

theorem not_cut_other (t : HTag) (ht : t = .vP ∨ t = .vN ∨ t = .p1 ∨ t = .p2) (a : A) :
    ¬ CutV V (pt t a) := by
  rintro ⟨he, -⟩
  rw [h_ent] at he
  rcases ht with rfl | rfl | rfl | rfl <;> simp at he

end Cut

/-! ### Sums over the cut entries -/

section Sums

variable {B : Type} [Fintype B]

theorem finsum_eq_sum (S : Set B) (f : B → ℝ) :
    ∑ᶠ u ∈ S, f u = ∑ u ∈ (Set.toFinite S).toFinset, f u :=
  finsum_mem_eq_finite_toFinset_sum f _

theorem single_le_fsum {S : Set B} {f : B → ℝ} (hf : ∀ u, u ∈ S → 0 ≤ f u) {u : B}
    (hu : u ∈ S) : f u ≤ ∑ᶠ v ∈ S, f v := by
  rw [finsum_eq_sum]
  exact Finset.single_le_sum (fun v hv => hf v ((Set.Finite.mem_toFinset _).mp hv))
    ((Set.Finite.mem_toFinset _).mpr hu)

theorem subset_le_fsum [DecidableEq B] {S : Set B} {f : B → ℝ} (hf : ∀ u, u ∈ S → 0 ≤ f u)
    {T : Finset B} (hT : ∀ u ∈ T, u ∈ S) : ∑ u ∈ T, f u ≤ ∑ᶠ v ∈ S, f v := by
  rw [finsum_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun u hu => (Set.Finite.mem_toFinset _).mpr (hT u hu))
    (fun v hv _ => hf v ((Set.Finite.mem_toFinset _).mp hv))

end Sums

section Correct

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

instance : Finite (hInterp.Map A) := FOInterpretation.map_finite _ _
noncomputable instance : Fintype (hInterp.Map A) :=
  inferInstanceAs (Fintype (HTag × (Fin 1 → A)))
noncomputable instance : DecidableEq (hInterp.Map A) := Classical.decEq _

theorem delta_nonneg (u : hInterp.Map A) : 0 ≤ Spec.deltaOf u := by
  unfold Spec.deltaOf; positivity

theorem h_swf : SWellFormed (hInterp.Map A) := by
  rw [swf_iff h_isLinOrd]
  refine ⟨fun u hu v hv => ?_, fun u hu => ?_, fun u hu => ?_, fun u u' hu hu' hX hY hC => ?_⟩
  · obtain ⟨t, a, rfl⟩ := pt_surj u
    obtain ⟨t', b, rfl⟩ := pt_surj v
    cases t <;> cases t' <;> simp_all
  · obtain ⟨t, a, rfl⟩ := pt_surj u
    cases t <;> simp at hu
    · exact ⟨pt .p1 a, by simp, by simp⟩
    · exact ⟨pt .p1 a, by simp, by simp⟩
    · exact ⟨pt .p1 a, by simp, by simp⟩
    · exact ⟨pt .p2 a, by simp, by simp⟩
  · obtain ⟨t, a, rfl⟩ := pt_surj u
    cases t <;> simp at hu
    · exact ⟨pt .p2 hmin, by simp, by simp [le_all_iff]⟩
    · exact ⟨pt .p2 hmin, by simp, by simp [le_all_iff]⟩
    · exact ⟨pt .p1 a, by simp, by simp⟩
    · exact ⟨pt .p1 a, by simp, by simp⟩
  · obtain ⟨t, a, rfl⟩ := pt_surj u
    obtain ⟨t', a', rfl⟩ := pt_surj u'
    have c1 := hC (pt .p1 a) (by simp)
    have c2 := hC (pt .p2 a) (by simp)
    have y1 := hY (pt .vP a) (by simp)
    have y2 := hY (pt .vN a) (by simp)
    rw [pt_eq_iff]
    cases t <;> cases t' <;> simp at hu hu' c1 c2 y1 y2 ⊢ <;> simp_all [eq_comm]

/-- The coordinates of the `e1`/`e2` entries, summed over a set of elements. -/
theorem sum_e12 (t : HTag) (ht : t = .e1 ∨ t = .e2) (T : Finset A) :
    ∑ u ∈ T.image (pt t), Spec.deltaOf u = ∑ a ∈ T, hw a := by
  rw [Finset.sum_image (fun x _ y _ h => pt_injective t h)]
  exact Finset.sum_congr rfl fun a _ => delta_e12 t ht a

theorem yes_of_sat (h : Satisfiable A) :
    ∃ V : hInterp.Map A → Prop, (∀ v, V v → DCVar v) ∧ (∃ v, DCVar v ∧ ¬ V v) ∧
      ∑ᶠ u ∈ {u | CutV V u}, Spec.deltaOf u < 1 := by
  classical
  obtain ⟨ν, hν⟩ := h
  let V : hInterp.Map A → Prop := fun u => ∃ a, (u = pt .vP a ∧ ¬ ν a) ∨ (u = pt .vN a ∧ ν a)
  have hVP : ∀ a, V (pt .vP a) ↔ ¬ ν a := fun a => by simp [V, pt_eq_iff]
  have hVN : ∀ a, V (pt .vN a) ↔ ν a := fun a => by simp [V, pt_eq_iff]
  have hV1 : ∀ v, V v → DCVar v := by
    rintro v ⟨a, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ <;> simp
  have hmiss : ∃ v, DCVar v ∧ ¬ V v := by
    obtain ⟨a⟩ := ‹Nonempty A›
    by_cases ha : ν a
    · exact ⟨pt .vP a, by simp, by rw [hVP]; exact not_not.mpr ha⟩
    · exact ⟨pt .vN a, by simp, by rw [hVN]; exact ha⟩
  refine ⟨V, hV1, hmiss, ?_⟩
  let f : A → hInterp.Map A := fun a => if ν a then pt .e1 a else pt .e2 a
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    split_ifs at hab <;> exact (pt_eq_iff.mp hab).2
  have himg : ∀ u ∈ Finset.univ.image f, u ∈ {u | CutV V u} := by
    intro u hu
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
    simp only [f, Set.mem_setOf_eq]
    split_ifs with ha
    · rw [cut_e1, hVP]; exact not_not.mpr ha
    · rw [cut_e2, hVN]; exact ha
  have hzero : ∀ u ∈ (Set.toFinite {u | CutV V u}).toFinset, u ∉ Finset.univ.image f →
      Spec.deltaOf u = 0 := by
    intro u hu hnot
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨t, a, rfl⟩ := pt_surj u
    have hfa : f a ∉ ({pt t a} : Set _) → True := fun _ => trivial
    cases t
    · exact absurd hu (not_cut_other _ (by simp) a)
    · exact absurd hu (not_cut_other _ (by simp) a)
    · exfalso
      rw [Set.mem_setOf_eq, cut_e1, hVP, not_not] at hu
      exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [f, hu]⟩)
    · exfalso
      rw [Set.mem_setOf_eq, cut_e2, hVN] at hu
      exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [f, hu]⟩)
    · exfalso
      rw [Set.mem_setOf_eq, cut_e3 hmiss, hVP, hVN] at hu
      exact hu.1 hu.2
    · rw [delta_e4]
      split_ifs with hc
      · exfalso
        rw [Set.mem_setOf_eq, cut_e4 hmiss] at hu
        obtain ⟨x, hx⟩ := hν a hc
        rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
        · exact (hVP x).mp (hu.1 x hp) hx
        · exact hx ((hVN x).mp (hu.2 x hn))
      · rfl
    · exact absurd hu (not_cut_other _ (by simp) a)
    · exact absurd hu (not_cut_other _ (by simp) a)
  rw [finsum_eq_sum, ← Finset.sum_subset (fun u hu => (Set.Finite.mem_toFinset _).mpr
    (himg u hu)) hzero, Finset.sum_image (fun x _ y _ h => hf h)]
  have : ∀ a, Spec.deltaOf (f a) = hw a := fun a => by
    simp only [f]; split_ifs
    · exact delta_e12 _ (Or.inl rfl) a
    · exact delta_e12 _ (Or.inr rfl) a
  simp only [this, sum_hw]
  have : (0 : ℝ) < 1 / 2 ^ Fintype.card A := by positivity
  linarith

theorem sat_of_yes (V : hInterp.Map A → Prop) (hmiss : ∃ v, DCVar v ∧ ¬ V v)
    (hsum : ∑ᶠ u ∈ {u | CutV V u}, Spec.deltaOf u < 1) : Satisfiable A := by
  classical
  have hnn : ∀ u, u ∈ {u | CutV V u} → 0 ≤ Spec.deltaOf u := fun u _ => delta_nonneg u
  have h3 : ∀ a, ¬ (V (pt .vP a) ∧ V (pt .vN a)) := by
    intro a h
    have := single_le_fsum hnn (show pt .e3 a ∈ {u | CutV V u} from (cut_e3 hmiss a).mpr h)
    rw [delta_e3] at this
    linarith
  have h4 : ∀ c, SCl c → ¬ CutV V (pt .e4 c) := by
    intro c hc h
    have := single_le_fsum hnn (show pt .e4 c ∈ {u | CutV V u} from h)
    rw [delta_e4, if_pos hc] at this
    linarith
  have hboth : ∀ a, V (pt .vP a) ∨ V (pt .vN a) := by
    intro a₀
    by_contra hno
    push Not at hno
    set S1 := Finset.univ.filter fun a : A => ¬ V (pt .vP a)
    set S2 := Finset.univ.filter fun a : A => ¬ V (pt .vN a)
    have hsub : ∀ u ∈ S1.image (pt .e1) ∪ S2.image (pt .e2), u ∈ {u | CutV V u} := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu | hu <;>
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      · exact (cut_e1 V a).mpr (Finset.mem_filter.mp ha).2
      · exact (cut_e2 V a).mpr (Finset.mem_filter.mp ha).2
    have hle := subset_le_fsum hnn hsub
    have hdisj : Disjoint (S1.image (pt .e1)) (S2.image (pt .e2)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hu2
      exact absurd (pt_eq_iff.mp hb).1 (by decide)
    rw [Finset.sum_union hdisj, sum_e12 _ (Or.inl rfl), sum_e12 _ (Or.inr rfl)] at hle
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext a
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_contra hc
      push Not at hc
      exact h3 a hc
    have hinter : a₀ ∈ S1 ∩ S2 := by simp [S1, S2, hno.1, hno.2]
    have h1 := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := hw)
    rw [hunion, sum_hw] at h1
    have h2 : hw a₀ ≤ ∑ a ∈ S1 ∩ S2, hw a :=
      Finset.single_le_sum (fun a _ => (hw_pos a).le) hinter
    have h5 := hw_ge a₀
    linarith
  refine ⟨fun a => ¬ V (pt .vP a), fun c hc => ?_⟩
  have hcut := h4 c hc
  rw [cut_e4 hmiss] at hcut
  by_contra hno
  push Not at hno
  refine hcut ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (hno x).1 hx
  · exact (hboth x).resolve_left ((hno x).2 hx)

theorem h_isYes_iff : Satisfiable A ↔ SIsYes (hInterp.Map A) := by
  unfold SIsYes
  rw [not_sdelta_iff]
  constructor
  · intro h
    exact ⟨h_swf, yes_of_sat h⟩
  · rintro ⟨-, V, -, hmiss, hsum⟩
    exact sat_of_yes V hmiss hsum

theorem h_promise : SPromise (hInterp.Map A) := by
  classical
  refine ⟨2 ^ Fintype.card A, ?_, fun u _ => ?_, fun V hV1 hmiss => ?_⟩
  · exact one_lt_pow₀ (by norm_num) Fintype.card_ne_zero
  · exact mul_nonneg (by positivity) (delta_nonneg u)
  · have hnn : ∀ u, u ∈ {u | CutV V u} → 0 ≤ Spec.deltaOf u := fun u _ => delta_nonneg u
    have hmul : ∑ᶠ u ∈ {u | CutV V u}, (2 : ℝ) ^ Fintype.card A * Spec.deltaOf u =
        2 ^ Fintype.card A * ∑ᶠ u ∈ {u | CutV V u}, Spec.deltaOf u := by
      rw [finsum_eq_sum, finsum_eq_sum, Finset.mul_sum]
    show 1 ≤ ∑ᶠ u ∈ {u | CutV V u}, (2 : ℝ) ^ Fintype.card A * Spec.deltaOf u
    rw [hmul]
    have hK : (1 : ℝ) ≤ 2 ^ Fintype.card A := one_le_pow₀ (by norm_num)
    by_cases h : ∃ a, V (pt .vP a) ∧ V (pt .vN a)
    · obtain ⟨a, ha⟩ := h
      have := single_le_fsum hnn (show pt .e3 a ∈ {u | CutV V u} from (cut_e3 hmiss a).mpr ha)
      rw [delta_e3] at this
      nlinarith
    · push Not at h
      have a₀ : A := hmin
      have hw0 : hw a₀ ≤ ∑ᶠ u ∈ {u | CutV V u}, Spec.deltaOf u := by
        by_cases hp : V (pt .vP a₀)
        · have := single_le_fsum hnn
            (show pt .e2 a₀ ∈ {u | CutV V u} from (cut_e2 V a₀).mpr (h a₀ hp))
          rwa [delta_e12 _ (Or.inr rfl)] at this
        · have := single_le_fsum hnn
            (show pt .e1 a₀ ∈ {u | CutV V u} from (cut_e1 V a₀).mpr hp)
          rwa [delta_e12 _ (Or.inl rfl)] at this
      have h1 := hw_ge a₀
      have hpos : (0 : ℝ) < 2 ^ Fintype.card A := by positivity
      have : (2 : ℝ) ^ Fintype.card A * (1 / 2 ^ Fintype.card A) = 1 := by field_simp
      nlinarith

end Correct

/-! ### The reduction -/

/-- SAT reduces to every problem that agrees with `Spec.problem` on the well-formed
structures satisfying the promise: the images are well-formed and satisfy the promise. -/
noncomputable def hReduction (P : DecisionProblem Spec.L)
    (heq : Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) :
    SAT ≤ᶠᵒ[≤] P where
  Tag := HTag
  dim := 1
  toInterpretation := hInterp
  correct := by
    intro A _ _ _ _
    letI := Fintype.ofFinite A
    have hiff : (Spec.wellFormed ⊓ Spec.promise ⊓ P) (hInterp.Map A) ↔
        (Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) (hInterp.Map A) := by rw [heq]
    simp only [DecisionProblem.min_holds] at hiff
    have hwf : Spec.wellFormed (hInterp.Map A) := h_wf
    have hpr : Spec.promise (hInterp.Map A) := h_promise
    have hP : P (hInterp.Map A) ↔ SIsYes (hInterp.Map A) :=
      ⟨fun h => (hiff.mp ⟨⟨hwf, hpr⟩, h⟩).2, fun h => (hiff.mpr ⟨⟨hwf, hpr⟩, h⟩).2⟩
    exact h_isYes_iff.trans hP.symm

theorem hardness (P : DecisionProblem Spec.L)
    (heq : Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) :
    NP.Hard P :=
  NP.hard_of_orderedReduction (hReduction P heq) sat_NP_hard

end DCProof
