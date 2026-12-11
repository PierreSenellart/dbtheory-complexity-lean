import Proof.Clean
import DescriptiveComplexity.Relativized

/-!
# The first-order interpretation of the reduction

The relativized ordered first-order interpretation `GM.interp` of the vocabulary `Spec.L` in
the ordered CNF structures: it builds the graph of `Proof.Clean` (tags `posA … cl`, carried by
pairs `(x, c)` of input elements, the clause gadgets on the diagonal `x = c`), and two bit
positions `p0 < p1` (on the tuple `(min, min)`), on which it writes the common denominator
`2`, the weight numerators `1` and `2`, and the threshold `2/3`.
-/

open FirstOrder Language Structure DescriptiveComplexity SatOcc Spec

namespace GM

/-- The source vocabulary: CNF structures with a linear order. -/
abbrev SL : Language := Language.sat.sum Language.order

section Formulas

variable {α : Type}

/-- The clause symbol. -/
abbrev clSym : SL.Relations 1 := Sum.inl satIsClause

/-- The positive occurrence symbol. -/
abbrev posSym : SL.Relations 2 := Sum.inl satPosIn

/-- The negative occurrence symbol. -/
abbrev negSym : SL.Relations 2 := Sum.inl satNegIn

/-- Equality of two variables. -/
noncomputable def eqF (a b : α) : SL.Formula α := Term.equal (Term.var a) (Term.var b)

/-- `a` is a clause. -/
noncomputable def clF (a : α) : SL.Formula α :=
  Relations.formula₁ clSym (Term.var a)

/-- `x` occurs positively in `c`. -/
noncomputable def posInF (c x : α) : SL.Formula α :=
  Relations.formula₂ posSym (Term.var c) (Term.var x)

/-- `x` occurs negatively in `c`. -/
noncomputable def negInF (c x : α) : SL.Formula α :=
  Relations.formula₂ negSym (Term.var c) (Term.var x)

/-- `d` follows `c` cyclically. -/
noncomputable def cycF (c d : α) : SL.Formula α :=
  succF c d ⊔ (maxF c ⊓ minF d)

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] (v : α → A)

@[simp] theorem realize_eqF (a b : α) : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_clF (a : α) : (clF a).Realize v ↔ IsCl (v a) := by
  rw [clF, Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_posInF (c x : α) : (posInF c x).Realize v ↔ PosIn (v c) (v x) := by
  rw [posInF, Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_negInF (c x : α) : (negInF c x).Realize v ↔ NegIn (v c) (v x) := by
  rw [negInF, Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_cycF (c d : α) : (cycF c d).Realize v ↔ Cyc (v c) (v d) := by
  simp [cycF, Cyc]

end Formulas

/-- The tags of the output universe. -/
inductive OT where
  | posA | negA | posB | negB | impAB | impBA | starC | starL1 | starL2 | d1 | d2 | t | cl
  | p0 | p1
  deriving DecidableEq

instance : Fintype OT :=
  ⟨{.posA, .negA, .posB, .negB, .impAB, .impBA, .starC, .starL1, .starL2, .d1, .d2, .t, .cl,
    .p0, .p1}, fun t => by cases t <;> decide⟩

/-- The tags of the nodes of `V₁`. -/
def isV1 : OT → Bool
  | .posA | .negB | .impAB | .starC | .d1 => true
  | _ => false

/-- The tags of the nodes of `V₂`. -/
def isV2 : OT → Bool
  | .negA | .posB | .impBA | .starL1 | .starL2 | .d2 | .t | .cl => true
  | _ => false

/-- The tags of the bit positions. -/
def isPos : OT → Bool
  | .p0 | .p1 => true
  | _ => false

/-- The order of the positions. -/
def leT : OT → OT → Bool
  | .p0, .p0 => true
  | .p0, .p1 => true
  | .p1, .p1 => true
  | _, _ => false

/-- The pairs of tags of the heavy edges. -/
def heavyT : OT → OT → Bool
  | .posA, .negA => true
  | .negB, .posB => true
  | .d1, .d2 => true
  | _, _ => false

/-- The bit of the weight numerator: bit `1` (numerator `2`) on heavy edges, bit `0`
(numerator `1`) on the others. -/
def bitT (a b p : OT) : Bool :=
  if heavyT a b then decide (p = .p1) else decide (p = .p0)

/-- The edges between two tags; the first tuple is `(x, c)` (or `(c, c)`), and so is the
second. -/
noncomputable def edgeT : OT → OT → SL.Formula (Fin 2 × Fin 2)
  | .posA, .negA => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .negB, .posB => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .impAB, .negA => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .impAB, .posB => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .negB, .impBA => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .posA, .impBA => eqF (0, 0) (1, 0) ⊓ cycF (1, 1) (0, 1)
  | .starC, .starL1 => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .starC, .starL2 => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)
  | .d1, .d2 => eqF (0, 0) (1, 0)
  | .d1, .t => eqF (0, 0) (1, 0)
  | .d1, .cl => eqF (0, 0) (1, 0) ⊓ ∼(clF (0, 0))
  | .posA, .cl => eqF (0, 1) (1, 0) ⊓ (clF (0, 1) ⊓ posInF (0, 1) (0, 0))
  | .negB, .cl => eqF (0, 1) (1, 0) ⊓ (clF (0, 1) ⊓ negInF (0, 1) (0, 0))
  | _, _ => ⊥

/-- The edge formula, guarded by the sides. -/
noncomputable def edgeG (a b : OT) : SL.Formula (Fin 2 × Fin 2) :=
  if isV1 a && isV2 b then edgeT a b else ⊥

/-- The first two arguments of a ternary atom. -/
def emb3 : Fin 2 × Fin 2 → Fin 3 × Fin 2 := fun p => (Fin.castSucc p.1, p.2)

/-- The domain formulas: the clause gadgets live on the diagonal, the positions on
`(min, min)`. -/
noncomputable def domF : OT → SL.Formula (Fin 2)
  | .d1 | .d2 | .t | .cl => eqF 0 1
  | .p0 | .p1 => eqF 0 1 ⊓ minF 0
  | _ => ⊤

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation SL Spec.L OT 2 where
  toFOInterpretation :=
    { relFormula := fun {n} R =>
        match n, R with
        | _, .v1 => fun t => if isV1 (t 0) then ⊤ else ⊥
        | _, .v2 => fun t => if isV2 (t 0) then ⊤ else ⊥
        | _, .pos => fun t => if isPos (t 0) then ⊤ else ⊥
        | _, .le => fun t => if leT (t 0) (t 1) then ⊤ else ⊥
        | _, .edge => fun t => edgeG (t 0) (t 1)
        | _, .wbit => fun t =>
            if bitT (t 0) (t 1) (t 2) then (edgeG (t 0) (t 1)).relabel emb3 else ⊥
        | _, .den => fun t => if t 0 = .p1 then ⊤ else ⊥
        | _, .qnum => fun t => if t 0 = .p1 then ⊤ else ⊥
        | _, .qden => fun t => if isPos (t 0) then ⊤ else ⊥ }
  domFormula := domF

section Struct

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev Out (A : Type) [Language.sat.Structure A] [LinearOrder A] : Type := interp.MapRel A

theorem v1_iff (a : Out A) : GMV1 a ↔ isV1 a.1.1 = true := by
  unfold GMV1
  rw [RelFOInterpretation.relMap_mapRel]
  change (if isV1 a.1.1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem v2_iff (a : Out A) : GMV2 a ↔ isV2 a.1.1 = true := by
  unfold GMV2
  rw [RelFOInterpretation.relMap_mapRel]
  change (if isV2 a.1.1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem pos_iff (a : Out A) : GMPos a ↔ isPos a.1.1 = true := by
  unfold GMPos
  rw [RelFOInterpretation.relMap_mapRel]
  change (if isPos a.1.1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem le_iff (a b : Out A) : GMLe a b ↔ leT a.1.1 b.1.1 = true := by
  unfold GMLe
  rw [RelFOInterpretation.relMap_mapRel]
  change (if leT a.1.1 b.1.1 then ⊤ else ⊥ : SL.Formula (Fin 2 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem den_iff (a : Out A) : GMDen a ↔ a.1.1 = .p1 := by
  unfold GMDen
  rw [RelFOInterpretation.relMap_mapRel]
  change (if a.1.1 = .p1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem qnum_iff (a : Out A) : GMQnum a ↔ a.1.1 = .p1 := by
  unfold GMQnum
  rw [RelFOInterpretation.relMap_mapRel]
  change (if a.1.1 = .p1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem qden_iff (a : Out A) : GMQden a ↔ isPos a.1.1 = true := by
  unfold GMQden
  rw [RelFOInterpretation.relMap_mapRel]
  change (if isPos a.1.1 then ⊤ else ⊥ : SL.Formula (Fin 1 × Fin 2)).Realize _ ↔ _
  split <;> simp_all

theorem edge_iff (a b : Out A) :
    GMEdge a b ↔ (edgeG a.1.1 b.1.1).Realize (fun p => (![a, b] p.1).1.2 p.2) := by
  unfold GMEdge
  rw [RelFOInterpretation.relMap_mapRel]
  exact Iff.rfl

theorem wbit_iff (a b q : Out A) :
    GMWbit a b q ↔ bitT a.1.1 b.1.1 q.1.1 = true ∧ GMEdge a b := by
  unfold GMWbit
  rw [RelFOInterpretation.relMap_mapRel, edge_iff]
  change (if bitT a.1.1 b.1.1 q.1.1 then (edgeG a.1.1 b.1.1).relabel emb3 else ⊥ :
    SL.Formula (Fin 3 × Fin 2)).Realize _ ↔ _
  split
  · rw [Formula.realize_relabel]
    simp only [true_and, *]
    apply iff_of_eq
    congr 1
    funext ⟨i, j⟩
    fin_cases i <;> rfl
  · simp_all

/-- The node of the output for a node of `V₁` of the clean graph. -/
def ofW1 : W1 A → Out A
  | .posA x c => ⟨(.posA, ![x, c]), by simp [interp, domF]⟩
  | .negB x c => ⟨(.negB, ![x, c]), by simp [interp, domF]⟩
  | .impAB x c => ⟨(.impAB, ![x, c]), by simp [interp, domF]⟩
  | .starC x c => ⟨(.starC, ![x, c]), by simp [interp, domF]⟩
  | .d1 c => ⟨(.d1, ![c, c]), by simp [interp, domF]⟩

/-- The node of the output for a node of `V₂` of the clean graph. -/
def ofW2 : W2 A → Out A
  | .negA x c => ⟨(.negA, ![x, c]), by simp [interp, domF]⟩
  | .posB x c => ⟨(.posB, ![x, c]), by simp [interp, domF]⟩
  | .impBA x c => ⟨(.impBA, ![x, c]), by simp [interp, domF]⟩
  | .starL1 x c => ⟨(.starL1, ![x, c]), by simp [interp, domF]⟩
  | .starL2 x c => ⟨(.starL2, ![x, c]), by simp [interp, domF]⟩
  | .d2 c => ⟨(.d2, ![c, c]), by simp [interp, domF]⟩
  | .t c => ⟨(.t, ![c, c]), by simp [interp, domF]⟩
  | .cl c => ⟨(.cl, ![c, c]), by simp [interp, domF]⟩

theorem edge_of (i : W1 A) (j : W2 A) : GMEdge (ofW1 i) (ofW2 j) ↔ CE i j := by
  rw [edge_iff]
  cases i <;> cases j <;> simp [ofW1, ofW2, edgeG, edgeT, isV1, isV2, CE]

theorem heavy_of (i : W1 A) (j : W2 A) :
    heavyT (ofW1 i).1.1 (ofW2 j).1.1 = true ↔ cnum (i, j) = 2 := by
  cases i <;> cases j <;> simp [ofW1, ofW2, heavyT, cnum]

theorem cnum_of (i : W1 A) (j : W2 A) :
    cnum (i, j) = if heavyT (ofW1 i).1.1 (ofW2 j).1.1 then 2 else 1 := by
  cases i <;> cases j <;> simp [ofW1, ofW2, heavyT, cnum]

theorem ofW1_v1 (i : W1 A) : GMV1 (ofW1 i) := by
  rw [v1_iff]; cases i <;> rfl

theorem ofW2_v2 (j : W2 A) : GMV2 (ofW2 j) := by
  rw [v2_iff]; cases j <;> rfl

/-- The node of the clean graph for a node of `V₁` of the output (junk on other tags). -/
def toW1 : OT → (Fin 2 → A) → W1 A
  | .posA, w => .posA (w 0) (w 1)
  | .negB, w => .negB (w 0) (w 1)
  | .impAB, w => .impAB (w 0) (w 1)
  | .starC, w => .starC (w 0) (w 1)
  | _, w => .d1 (w 0)

/-- The node of the clean graph for a node of `V₂` of the output (junk on other tags). -/
def toW2 : OT → (Fin 2 → A) → W2 A
  | .negA, w => .negA (w 0) (w 1)
  | .posB, w => .posB (w 0) (w 1)
  | .impBA, w => .impBA (w 0) (w 1)
  | .starL1, w => .starL1 (w 0) (w 1)
  | .starL2, w => .starL2 (w 0) (w 1)
  | .d2, w => .d2 (w 0)
  | .t, w => .t (w 0)
  | _, w => .cl (w 0)

theorem tup_eq (w : Fin 2 → A) : ![w 0, w 1] = w := by
  funext i; fin_cases i <;> rfl

theorem tup_eq' (w : Fin 2 → A) (h : w 0 = w 1) : ![w 0, w 0] = w := by
  funext i; fin_cases i
  · rfl
  · exact h

/-- The nodes of `V₁`. -/
def e₁ : W1 A ≃ {a : Out A // GMV1 a} where
  toFun i := ⟨ofW1 i, ofW1_v1 i⟩
  invFun a := toW1 a.1.1.1 a.1.1.2
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro ⟨a, hv⟩
    rw [v1_iff] at hv
    obtain ⟨⟨tg, w⟩, hd⟩ := a
    apply Subtype.ext
    apply Subtype.ext
    cases tg <;> simp only [isV1, Bool.false_eq_true] at hv <;>
      simp only [toW1, ofW1, Prod.mk.injEq, true_and]
    · exact tup_eq w
    · exact tup_eq w
    · exact tup_eq w
    · exact tup_eq w
    · simp only [interp, domF, realize_eqF] at hd
      exact tup_eq' w hd

/-- The nodes of `V₂`. -/
def e₂ : W2 A ≃ {a : Out A // GMV2 a} where
  toFun j := ⟨ofW2 j, ofW2_v2 j⟩
  invFun a := toW2 a.1.1.1 a.1.1.2
  left_inv j := by cases j <;> rfl
  right_inv := by
    rintro ⟨a, hv⟩
    rw [v2_iff] at hv
    obtain ⟨⟨tg, w⟩, hd⟩ := a
    apply Subtype.ext
    apply Subtype.ext
    cases tg <;> simp only [isV2, Bool.false_eq_true] at hv <;>
      simp only [toW2, ofW2, Prod.mk.injEq, true_and]
    · exact tup_eq w
    · exact tup_eq w
    · exact tup_eq w
    · exact tup_eq w
    · exact tup_eq w
    all_goals simp only [interp, domF, realize_eqF] at hd
    all_goals exact tup_eq' w hd

end Struct

/-! ### The bit positions and the numbers -/

section Numbers

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The minimum of the input. -/
noncomputable def mn : A := Classical.choose (Finite.exists_min (id : A → A))

theorem mn_le (a : A) : mn ≤ a := Classical.choose_spec (Finite.exists_min (id : A → A)) a

/-- The position of rank `0`. -/
noncomputable def P0 : Out A := ⟨(.p0, fun _ => mn), by simp [interp, domF, mn_le]⟩

/-- The position of rank `1`. -/
noncomputable def P1 : Out A := ⟨(.p1, fun _ => mn), by simp [interp, domF, mn_le]⟩

theorem pos_cases (q : Out A) (h : isPos q.1.1 = true) : q = P0 ∨ q = P1 := by
  obtain ⟨⟨tg, w⟩, hd⟩ := q
  have hw : ∀ (h : (eqF (0 : Fin 2) 1 ⊓ minF (L := Language.sat) 0).Realize w),
      w = fun _ => mn := by
    intro h
    simp only [Formula.realize_inf, realize_eqF, realize_minF] at h
    have h0 : w 0 = mn := le_antisymm (h.2 mn) (mn_le _)
    funext i
    fin_cases i
    · exact h0
    · exact h.1 ▸ h0
  cases tg <;> simp only [isPos, Bool.false_eq_true] at h
  · left
    apply Subtype.ext
    simp only [P0, Prod.mk.injEq, true_and]
    exact hw hd
  · right
    apply Subtype.ext
    simp only [P1, Prod.mk.injEq, true_and]
    exact hw hd

theorem binEnum : BinEnum (GMLe (A := Out A)) GMPos ![P0, P1] where
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg (fun q : Out A => q.1.1) h) (by simp [P0, P1])
    · exact absurd (congrArg (fun q : Out A => q.1.1) h) (by simp [P0, P1])
    · rfl
  posn_iff q := by
    constructor
    · intro h
      rcases pos_cases q ((pos_iff q).mp h) with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨p, rfl⟩
      rw [pos_iff]
      fin_cases p <;> rfl
  le_iff p p' := by
    rw [le_iff]
    fin_cases p <;> fin_cases p' <;> simp [P0, P1, leT]

open Classical in
theorem num_eq (b : Out A → Prop) :
    num b = (if b P0 then 1 else 0) + (if b P1 then 2 else 0) := by
  classical
  rw [num, binEnum.binNum_eq_sum]
  simp [Fin.sum_univ_two]

theorem denom_eq : denom (Out A) = 2 := by
  classical
  rw [denom, num_eq]
  simp only [den_iff]
  simp [P0, P1]

theorem qnum_eq : qnum (Out A) = 2 := by
  classical
  rw [qnum, num_eq]
  simp only [qnum_iff]
  simp [P0, P1]

theorem qden_eq : qden (Out A) = 3 := by
  classical
  rw [qden, num_eq]
  simp only [qden_iff]
  simp [P0, P1, isPos]

theorem wnum_eq (i : W1 A) (j : W2 A) (h : CE i j) : wnum (ofW1 i) (ofW2 j) = cnum (i, j) := by
  classical
  have he : GMEdge (ofW1 i) (ofW2 j) := (edge_of i j).mpr h
  rw [wnum, num_eq, cnum_of]
  simp only [wbit_iff, he, and_true]
  simp only [P0, P1, bitT]
  split <;> simp

end Numbers

/-! ### Well-formedness and correctness -/

section Correct

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem bitT_pos {a b p : OT} (h : bitT a b p = true) : isPos p = true := by
  unfold bitT at h
  split at h <;> simp only [decide_eq_true_eq] at h <;> subst h <;> rfl

theorem leT_pos {a b : OT} (h : leT a b = true) : isPos a = true ∧ isPos b = true := by
  cases a <;> cases b <;> simp_all [leT, isPos]

theorem wf : WF (Out A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [v1_iff, v2_iff, pos_iff]
    cases a.1.1 <;> simp [isV1, isV2, isPos]
  · intro a b h
    rw [edge_iff, edgeG] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨(v1_iff a).mpr hc.1, (v2_iff b).mpr hc.2⟩
    · simp at h
  · intro a b p h
    rw [wbit_iff] at h
    exact ⟨h.2, (pos_iff p).mpr (bitT_pos h.1)⟩
  · intro p h
    rw [den_iff, qnum_iff, qden_iff] at h
    rw [pos_iff]
    rcases h with h | h | h
    · rw [h]; rfl
    · rw [h]; rfl
    · exact h
  · intro p q h
    rw [le_iff] at h
    exact ⟨(pos_iff p).mpr (leT_pos h).1, (pos_iff q).mpr (leT_pos h).2⟩
  · intro p h
    rcases pos_cases p ((pos_iff p).mp h) with rfl | rfl <;> rw [le_iff] <;> rfl
  · rintro p q r ⟨h1, h2⟩
    rw [le_iff] at h1 h2 ⊢
    rcases pos_cases p (leT_pos h1).1 with rfl | rfl <;>
      rcases pos_cases q (leT_pos h1).2 with rfl | rfl <;>
      rcases pos_cases r (leT_pos h2).2 with rfl | rfl <;>
      simp_all [P0, P1, leT]
  · rintro p q ⟨h1, h2⟩
    rw [le_iff] at h1 h2
    rcases pos_cases p (leT_pos h1).1 with rfl | rfl <;>
      rcases pos_cases q (leT_pos h1).2 with rfl | rfl <;>
      first | rfl | simp_all [P0, P1, leT]
  · rintro p q ⟨h1, h2⟩
    rw [le_iff, le_iff]
    rcases pos_cases p ((pos_iff p).mp h1) with rfl | rfl <;>
      rcases pos_cases q ((pos_iff q).mp h2) with rfl | rfl <;>
      simp [P0, P1, leT]

theorem holds_iff [Fintype A] : Holds (Out A) ↔ gYes (cE (A := A)) (cnum (A := A)) 2 2 3 := by
  classical
  have : Finite (Out A) := interp.mapRel_finite A
  unfold Holds
  rw [denom_eq, qnum_eq, qden_eq]
  have hE : ∀ (i : W1 A) (j : W2 A), (i, j) ∈ cE ↔ GMEdge (e₁ i).1 (e₂ j).1 := by
    intro i j
    rw [mem_cE]
    exact (edge_of i j).symm
  have hnum : ∀ (i : W1 A) (j : W2 A), (i, j) ∈ cE → wnum (e₁ i).1 (e₂ j).1 = cnum (i, j) := by
    intro i j h
    exact wnum_eq i j (mem_cE.mp h)
  constructor
  · rintro ⟨_, h⟩
    refine (gYes_iff_of_equiv e₁ e₂ ?_ ?_).mpr h
    · intro i j
      rw [hE]
      simp
    · intro i j h
      exact hnum i j h
  · intro h
    let inst : Fintype (Out A) := Fintype.ofFinite _
    refine ⟨inst, (gYes_iff_of_equiv e₁ e₂ ?_ ?_).mp h⟩
    · intro i j
      rw [hE]
      simp
    · intro i j h
      exact hnum i j h

end Correct

end GM
