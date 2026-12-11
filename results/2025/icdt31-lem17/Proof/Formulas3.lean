import Proof.Formulas2
import Proof.ConcreteSch

/-! # The formulas of the domain -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Conc

namespace Fo

section Builders

variable {α : Type}

noncomputable def labOKF (t : Fin 11) (x y : α) : Lin.Formula α :=
  if t = 0 then isMinF x ⊓ isMinF y else if t = 1 then isMinF y else if t = 2 then ⊤ else ⊥

noncomputable def slotOKF (t : Fin 11) (x y : α) : Lin.Formula α :=
  if t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 9 ∨ t = 10 then isMinF x ⊓ isMinF y
  else if t = 4 ∨ t = 8 then isMinF y else if t = 5 then ⊤ else ⊥

noncomputable def srcOKF (t : Fin 11) (x y : α) : Lin.Formula α :=
  if t = 6 ∨ t = 7 ∨ t = 9 then isMinF x ⊓ isMinF y else if t = 8 then posnF x ⊓ isMinF y else ⊥

noncomputable def srcOK1F (t : Fin 11) (x : α) : Lin.Formula α :=
  if t = 6 ∨ t = 7 ∨ t = 9 then isMinF x else if t = 8 then posnF x else ⊥

noncomputable def rDomF (rt : Fin 5 × (Fin 4 → Fin 11)) (c : Fin 8 → α) : Lin.Formula α :=
  (cF (rt.1 = 0 ∧ rt.2 = ![0, 0, 0, 0]) ⊓ Formula.iInf (fun i => isMinF (c i))) ⊔
  (cF (rt.1 = 1 ∧ rt.2 1 = 0 ∧ rt.2 2 = 0 ∧ rt.2 3 = 0) ⊓ labOKF (rt.2 0) (c 0) (c 1) ⊓
    isMinF (c 2) ⊓ isMinF (c 3) ⊓ isMinF (c 4) ⊓ isMinF (c 5) ⊓ isMinF (c 6) ⊓ isMinF (c 7)) ⊔
  (cF (rt.1 = 2 ∧ rt.2 2 = 0 ∧ rt.2 3 = 0) ⊓ srcOKF (rt.2 0) (c 0) (c 1) ⊓
    labOKF (rt.2 1) (c 2) (c 3) ⊓ isMinF (c 4) ⊓ isMinF (c 5) ⊓ isMinF (c 6) ⊓ isMinF (c 7) ⊓
    ∼(initOKF (rt.2 0) (c 0) (rt.2 1) (c 2) (c 3))) ⊔
  (cF (rt.1 = 3) ⊓ labOKF (rt.2 0) (c 0) (c 1) ⊓ labOKF (rt.2 1) (c 2) (c 3) ⊓
    labOKF (rt.2 2) (c 4) (c 5) ⊓ labOKF (rt.2 3) (c 6) (c 7) ⊓
    errF (rt.2 0) (rt.2 1) (rt.2 2) (rt.2 3) (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) ⊔
  (cF (rt.1 = 4 ∧ rt.2 = ![0, 0, 0, 0]) ⊓ Formula.iInf (fun i => isMinF (c i)))

noncomputable def tDomF (f : Fin 5) (tt : Fin 3 × Fin 11 × Fin 3) (tc : α) : Lin.Formula α :=
  (cF (f = 4 ∧ tt = (0, 0, 0)) ⊓ isMinF tc) ⊔
  (cF (f ≠ 4) ⊓ ((cF (tt.1 = 0 ∧ tt.2.1 = 0 ∧ tt.2.2 ≠ 2) ⊓ isMinF tc) ⊔
    (cF (tt.1 = 1) ⊓ srcOK1F tt.2.1 tc) ⊔
    (cF (tt.1 = 2 ∧ (tt.2.1 : ℕ) < nTail f ∧ tt.2.2 ≠ 2) ⊓ isMinF tc)))

noncomputable def dDomF (dt : Fin 3 × Fin 11) (x y : α) : Lin.Formula α :=
  (cF (dt = (0, 0)) ⊓ isMinF x ⊓ isMinF y) ⊔ (cF (dt = (1, 0)) ⊓ isMinF x ⊓ isMinF y) ⊔
    (cF (dt.1 = 2) ⊓ slotOKF dt.2 x y)

def rco (i : Fin 8) : Fin 11 := Fin.castLE (by norm_num) i

/-- **The domain formula.** -/
noncomputable def domF (T : Tg) : Lin.Formula (Fin 11) :=
  rDomF T.1 rco ⊓ tDomF T.1.1 T.2.1 8 ⊓ dDomF T.2.2 9 10

end Builders

section Realize

variable {α A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : α → A}

theorem isMin_iff (a : A) : (∀ b : A, a ≤ b) ↔ a = m A :=
  ⟨fun h => le_antisymm (h _) (m_le a), fun h b => h ▸ m_le b⟩

@[simp] theorem realize_isMinF' {x : α} : (isMinF x).Realize v ↔ v x = m A := by
  rw [realize_isMinF, isMin_iff]

theorem realize_errF {ta tb tc td : Fin 11} {xa ya xb yb xc yc xd yd : α} :
    (errF ta tb tc td xa ya xb yb xc yc xd yd).Realize v ↔
      ErrC (tmData A) (labDec ta (v xa) (v ya)) (labDec tb (v xb) (v yb))
        (labDec tc (v xc) (v yc)) (labDec td (v xd) (v yd)) := by
  unfold errF ErrC stopF
  rw [Formula.realize_sup, Formula.realize_not, realize_succ3F]
  refine or_congr Iff.rfl ?_
  split_ifs with h
  · simp only [realize_accF, TMP.Stop]
    constructor
    · intro ha; exact ⟨_, _, labDec_eq_c1.mpr ⟨h, rfl, rfl⟩, ha⟩
    · rintro ⟨s, q, hq, ha⟩; obtain ⟨-, -, rfl⟩ := labDec_eq_c1.mp hq; exact ha
  · simp only [Formula.realize_bot, false_iff, TMP.Stop]
    rintro ⟨s, q, hq, -⟩; exact h (labDec_eq_c1.mp hq).1

variable (h : GoodM (tmData A))
include h

theorem initTape_unique {p a b : A} (ha : (tmData A).InitTape p a) (hb : (tmData A).InitTape p b) :
    a = b := by
  have hwf := h.1
  rcases ha with ha | ⟨hna, ha⟩ <;> rcases hb with hb | ⟨hnb, hb⟩
  · exact hwf.2.2.1 p _ _ ha hb
  · exact absurd ha (hnb _)
  · exact absurd hb (hna _)
  · exact hwf.2.2.2.2 _ _ ha hb

theorem initLabV_eq (x : A) (ℓ : Lab A) :
    ℓ = initLabV (tmData A) (Slot.Vp x) ↔
      (MinPos (tmData A).Le (tmData A).Posn x ∧ ∃ a q, ℓ = .c1 a q ∧ (tmData A).InitTape x a ∧
        (tmData A).Start q) ∨
      (¬ MinPos (tmData A).Le (tmData A).Posn x ∧ ∃ a, ℓ = .c0 a ∧ (tmData A).InitTape x a) := by
  have hI := initCfg_isInit h
  have hpm : (initCfg (tmData A)).head = x ↔ MinPos (tmData A).Le (tmData A).Posn x := by
    constructor
    · rintro rfl; exact hI.2.1
    · intro hx; exact minPos_unique _ h.1.1 hI.2.1 hx
  have hsym : ∀ a, (initCfg (tmData A)).tape x = a ↔ (tmData A).InitTape x a := by
    intro a; constructor
    · rintro rfl; exact hI.2.2 x
    · intro ha; exact initTape_unique h (hI.2.2 x) ha
  have hst : ∀ q, (initCfg (tmData A)).state = q ↔ (tmData A).Start q := by
    intro q; constructor
    · rintro rfl; exact hI.1
    · intro hq; exact h.2.1.1 _ _ hI.1 hq
  simp only [initLabV, TMP.Ctx.labOf]
  split_ifs with hh
  · have hm := hpm.mp hh
    simp only [hm, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro rfl; exact ⟨_, _, rfl, (hsym _).mp rfl, (hst _).mp rfl⟩
    · rintro ⟨a, q, rfl, ha, hq⟩; rw [(hsym a).mpr ha, (hst q).mpr hq]
  · have hm : ¬ MinPos (tmData A).Le (tmData A).Posn x := fun hm => hh (hpm.mpr hm)
    simp only [hm, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro rfl; exact ⟨_, rfl, (hsym _).mp rfl⟩
    · rintro ⟨a, rfl, ha⟩; rw [(hsym a).mpr ha]

theorem realize_initOKF {st lt : Fin 11} {x lx ly : α} (y : A) :
    (initOKF st x lt lx ly).Realize v ↔
      labDec lt (v lx) (v ly) = initLabV (tmData A) (slotDec st (v x) y) := by
  unfold initOKF
  by_cases h8 : st = 8
  · have e : slotDec st (v x) y = .Vp (v x) := by subst h8; rfl
    rw [if_pos h8, e, initLabV_eq h]
    by_cases h2 : lt = 2
    · rw [if_pos h2]
      have hd : labDec lt (v lx) (v ly) = .c1 (v lx) (v ly) := labDec_eq_c1.mpr ⟨h2, rfl, rfl⟩
      rw [hd]
      simp only [Formula.realize_inf, realize_minPosF, realize_initTapeF, realize_startF,
        Lab.c1.injEq, reduceCtorEq, false_and, exists_false, and_false, or_false]
      constructor
      · rintro ⟨⟨hm, hi⟩, hs⟩; exact ⟨hm, _, _, ⟨rfl, rfl⟩, hi, hs⟩
      · rintro ⟨hm, a, q, ⟨rfl, rfl⟩, hi, hs⟩; exact ⟨⟨hm, hi⟩, hs⟩
    · by_cases h1 : lt = 1
      · rw [if_neg h2, if_pos h1]
        have hd : labDec lt (v lx) (v ly) = .c0 (v lx) := labDec_eq_c0.mpr ⟨h1, rfl⟩
        rw [hd]
        simp only [Formula.realize_inf, Formula.realize_not, realize_minPosF, realize_initTapeF,
          reduceCtorEq, false_and, exists_false, and_false, false_or, Lab.c0.injEq]
        constructor
        · rintro ⟨hm, hi⟩; exact ⟨hm, _, rfl, hi⟩
        · rintro ⟨hm, a, rfl, hi⟩; exact ⟨hm, hi⟩
      · rw [if_neg h2, if_neg h1]
        have hd : labDec lt (v lx) (v ly) = .sep := labDec_eq_sep.mpr ⟨h1, h2⟩
        rw [hd]
        simp
  · have e : initLabV (tmData A) (slotDec st (v x) y) = .sep := by
      unfold slotDec
      fin_cases st <;> simp_all [initLabV]
    rw [if_neg h8, e, realize_cF, labDec_eq_sep]

end Realize

section Realize2

variable {α A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : α → A}

theorem realize_labOKF {t : Fin 11} {x y : α} : (labOKF t x y).Realize v ↔ LabOK t (v x) (v y) := by
  unfold labOKF LabOK
  split_ifs <;> simp_all [isMin_iff]

theorem realize_slotOKF {t : Fin 11} {x y : α} :
    (slotOKF t x y).Realize v ↔ SlotOK t (v x) (v y) := by
  unfold slotOKF SlotOK
  split_ifs with h0 h1 h2 <;> simp only [Formula.realize_inf, realize_isMinF, isMin_iff, Formula.realize_top,
    Formula.realize_bot] <;> (try tauto) <;> (try omega)
  all_goals (fin_cases t <;> simp_all)

theorem realize_srcOKF {t : Fin 11} {x y : α} :
    (srcOKF t x y).Realize v ↔ SrcOK (tmData A) t (v x) (v y) := by
  unfold srcOKF SrcOK
  split_ifs with h0 h1 <;> simp only [Formula.realize_inf, realize_isMinF, isMin_iff, realize_posnF,
    Formula.realize_bot] <;> (try tauto)
  all_goals (fin_cases t <;> simp_all)

theorem realize_srcOK1F {t : Fin 11} {x : α} :
    (srcOK1F t x).Realize v ↔ SrcOK (tmData A) t (v x) (m A) := by
  unfold srcOK1F SrcOK
  split_ifs with h0 h1 <;> simp only [realize_isMinF, isMin_iff, realize_posnF, Formula.realize_bot] <;>
    (try tauto)
  all_goals (fin_cases t <;> simp_all)

theorem realize_dDomF {dt : Fin 3 × Fin 11} {x y : α} :
    (dDomF dt x y).Realize v ↔ DDom dt ![v x, v y] := by
  unfold dDomF DDom
  simp [realize_slotOKF, isMin_iff, and_assoc, or_assoc]

theorem realize_tDomF {f : Fin 5} {tt : Fin 3 × Fin 11 × Fin 3} {tc : α} :
    (tDomF f tt tc).Realize v ↔ TDom (tmData A) f tt (v tc) := by
  unfold tDomF TDom
  simp only [Formula.realize_sup, Formula.realize_inf, realize_cF, realize_isMinF, isMin_iff,
    realize_srcOK1F]
  tauto

variable (h : GoodM (tmData A))
include h

theorem realize_rDomF {rt : Fin 5 × (Fin 4 → Fin 11)} {c : Fin 8 → α} :
    (rDomF rt c).Realize v ↔ RDom (tmData A) rt (v ∘ c) := by
  unfold rDomF RDom InitErrC
  simp only [Formula.realize_sup, Formula.realize_inf, realize_cF, realize_isMinF, isMin_iff,
    Formula.realize_iInf, realize_labOKF, realize_srcOKF, Formula.realize_not,
    realize_initOKF h (v (c 1)), realize_errF, Function.comp_apply, and_assoc, or_assoc, ne_eq]

theorem realize_domF (T : Tg) (w : Fin 11 → A) : (domF T).Realize w ↔ Dom (tmData A) (T, w) := by
  unfold domF Dom
  rw [Formula.realize_inf, Formula.realize_inf, realize_rDomF h, realize_tDomF, realize_dDomF]
  have e1 : w ∘ rco = rcOf (T, w) := by funext i; fin_cases i <;> rfl
  have e2 : ![w 9, w 10] = dcOf (T, w) := rfl
  rw [e1, e2, and_assoc]

end Realize2

end Fo

end Proof
