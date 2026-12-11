import Proof.Formulas

/-! # The composite formulas of the interpretation -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Conc

namespace Fo

section Builders

variable {α : Type}

noncomputable def lrF (ta : Fin 11) (xa ya q' : α) : Lin.Formula α :=
  if ta = 2 then fo%[xa, ya, q'] ∃ w, mvRF⟨ya, xa, q', w⟩ else ⊥
noncomputable def exLRF (ta : Fin 11) (xa ya : α) : Lin.Formula α :=
  if ta = 2 then fo%[xa, ya] ∃ q' w, mvRF⟨ya, xa, q', w⟩ else ⊥
noncomputable def rlF (tc : Fin 11) (xc yc q' : α) : Lin.Formula α :=
  if tc = 2 then fo%[xc, yc, q'] ∃ w, mvLF⟨yc, xc, q', w⟩ else ⊥
noncomputable def exRLF (tc : Fin 11) (xc yc : α) : Lin.Formula α :=
  if tc = 2 then fo%[xc, yc] ∃ q' w, mvLF⟨yc, xc, q', w⟩ else ⊥
noncomputable def canWF (ta tc : Fin 11) (q s w : α) : Lin.Formula α :=
  (if tc = 1 ∨ tc = 2 then fo%[q, s, w] ∃ q', mvRF⟨q, s, q', w⟩ else ⊥) ⊔
    (if ta = 1 ∨ ta = 2 then fo%[q, s, w] ∃ q', mvLF⟨q, s, q', w⟩ else ⊥)
noncomputable def exCanWF (ta tc : Fin 11) (q s : α) : Lin.Formula α :=
  fo%[q, s] ∃ w, (canWF ta tc)⟨q, s, w⟩

noncomputable def succ3F (ta tb tc td : Fin 11) (xa ya xb yb xc yc xd yd : α) : Lin.Formula α :=
  if tb = 1 then
    ((if td = 2 then eqF xd xb ⊓ lrF ta xa ya yd else ⊥) ⊔
      (if td = 2 then eqF xd xb ⊓ ∼(exLRF ta xa ya) ⊓ rlF tc xc yc yd else ⊥)) ⊔
      (if td = 1 then eqF xd xb ⊓ ∼(exLRF ta xa ya) ⊓ ∼(exRLF tc xc yc) else ⊥)
  else if tb = 2 then
    (if td = 1 then canWF ta tc yb xb xd else ⊥) ⊔
      (if td = 2 then eqF xd xb ⊓ eqF yd yb ⊓ ∼(exCanWF ta tc yb xb) else ⊥)
  else cF (td ≠ 1 ∧ td ≠ 2)

noncomputable def stopF (tb : Fin 11) (yb : α) : Lin.Formula α := if tb = 2 then accF yb else ⊥

noncomputable def errF (ta tb tc td : Fin 11) (xa ya xb yb xc yc xd yd : α) : Lin.Formula α :=
  ∼(succ3F ta tb tc td xa ya xb yb xc yc xd yd) ⊔ stopF tb yb

noncomputable def initOKF (st : Fin 11) (x : α) (lt : Fin 11) (lx ly : α) : Lin.Formula α :=
  if st = 8 then
    (if lt = 2 then minPosF x ⊓ initTapeF x lx ⊓ startF ly
      else if lt = 1 then ∼(minPosF x) ⊓ initTapeF x lx else ⊥)
  else cF (lt ≠ 1 ∧ lt ≠ 2)

end Builders

section Realize

variable {α A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : α → A}

theorem labDec_eq_sep {t : Fin 11} {x y : A} : labDec t x y = .sep ↔ t ≠ 1 ∧ t ≠ 2 := by
  unfold labDec; split_ifs with h1 h2 <;> simp_all
theorem labDec_eq_c0 {t : Fin 11} {x y s : A} : labDec t x y = .c0 s ↔ t = 1 ∧ x = s := by
  unfold labDec; split_ifs with h1 h2 <;> simp_all
theorem labDec_eq_c1 {t : Fin 11} {x y s q : A} :
    labDec t x y = .c1 s q ↔ t = 2 ∧ x = s ∧ y = q := by
  unfold labDec; split_ifs with h1 h2 <;> simp_all

theorem realize_lrF {ta : Fin 11} {xa ya q' : α} :
    (lrF ta xa ya q').Realize v ↔ TMP.LR (tmData A) (labDec ta (v xa) (v ya)) (v q') := by
  unfold lrF TMP.LR
  split_ifs with h
  · simp only [Formula.realize_iExs, realize_mvRF, Sum.elim_inl, Sum.elim_inr, labDec_eq_c1, h,
      true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, _, _, ⟨rfl, rfl⟩, hi⟩
    · rintro ⟨s, q, w, ⟨rfl, rfl⟩, hm⟩; exact ⟨![w], hm⟩
  · simp [labDec_eq_c1, h]

theorem realize_exLRF {ta : Fin 11} {xa ya : α} :
    (exLRF ta xa ya).Realize v ↔ ∃ q', TMP.LR (tmData A) (labDec ta (v xa) (v ya)) q' := by
  unfold exLRF TMP.LR
  split_ifs with h
  · simp only [Formula.realize_iExs, realize_mvRF, Sum.elim_inl, Sum.elim_inr, labDec_eq_c1, h,
      true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, _, _, _, ⟨rfl, rfl⟩, hi⟩
    · rintro ⟨q', s, q, w, ⟨rfl, rfl⟩, hm⟩; exact ⟨![q', w], hm⟩
  · simp [labDec_eq_c1, h]

theorem realize_rlF {tc : Fin 11} {xc yc q' : α} :
    (rlF tc xc yc q').Realize v ↔ TMP.RL (tmData A) (labDec tc (v xc) (v yc)) (v q') := by
  unfold rlF TMP.RL
  split_ifs with h
  · simp only [Formula.realize_iExs, realize_mvLF, Sum.elim_inl, Sum.elim_inr, labDec_eq_c1, h,
      true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, _, _, ⟨rfl, rfl⟩, hi⟩
    · rintro ⟨s, q, w, ⟨rfl, rfl⟩, hm⟩; exact ⟨![w], hm⟩
  · simp [labDec_eq_c1, h]

theorem realize_exRLF {tc : Fin 11} {xc yc : α} :
    (exRLF tc xc yc).Realize v ↔ ∃ q', TMP.RL (tmData A) (labDec tc (v xc) (v yc)) q' := by
  unfold exRLF TMP.RL
  split_ifs with h
  · simp only [Formula.realize_iExs, realize_mvLF, Sum.elim_inl, Sum.elim_inr, labDec_eq_c1, h,
      true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, _, _, _, ⟨rfl, rfl⟩, hi⟩
    · rintro ⟨q', s, q, w, ⟨rfl, rfl⟩, hm⟩; exact ⟨![q', w], hm⟩
  · simp [labDec_eq_c1, h]

theorem realize_canWF {ta tc : Fin 11} {q s w : α} (xa ya xc yc : A) :
    (canWF ta tc q s w).Realize v ↔
      TMP.CanW (tmData A) (labDec ta xa ya) (labDec tc xc yc) (v q) (v s) (v w) := by
  unfold canWF TMP.CanW
  have hA : labDec ta xa ya ≠ .sep ↔ ta = 1 ∨ ta = 2 := by rw [Ne, labDec_eq_sep]; tauto
  have hC : labDec tc xc yc ≠ .sep ↔ tc = 1 ∨ tc = 2 := by rw [Ne, labDec_eq_sep]; tauto
  rw [Formula.realize_sup]
  split_ifs with h1 h2 h2 <;>
    simp only [Formula.realize_iExs, realize_mvRF, realize_mvLF, Sum.elim_inl, Sum.elim_inr,
      Formula.realize_bot, false_or, or_false, hA, hC, h1, h2, and_true, and_false] <;>
    constructor
  all_goals first
    | (rintro (⟨i, hi⟩ | ⟨i, hi⟩)
       · exact ⟨i 0, Or.inl hi⟩
       · exact ⟨i 0, Or.inr hi⟩)
    | (rintro ⟨q', hq | hq⟩
       · exact Or.inl ⟨![q'], hq⟩
       · exact Or.inr ⟨![q'], hq⟩)
    | (rintro ⟨i, hi⟩; exact ⟨i 0, hi⟩)
    | (rintro ⟨q', hq⟩; exact ⟨![q'], hq⟩)
    | (rintro ⟨q', hq | hq⟩ <;> simp_all)
    | (rintro ⟨q', hq⟩; exact ⟨![q'], hq⟩)
    | simp_all

theorem realize_exCanWF {ta tc : Fin 11} {q s : α} (xa ya xc yc : A) :
    (exCanWF ta tc q s).Realize v ↔
      ∃ w, TMP.CanW (tmData A) (labDec ta xa ya) (labDec tc xc yc) (v q) (v s) w := by
  unfold exCanWF
  simp only [Formula.realize_iExs]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i 0, (realize_canWF (v := Sum.elim v i) xa ya xc yc).mp hi⟩
  · rintro ⟨w, hw⟩
    exact ⟨![w], (realize_canWF (v := Sum.elim v ![w]) xa ya xc yc).mpr hw⟩

theorem realize_succ3F {ta tb tc td : Fin 11} {xa ya xb yb xc yc xd yd : α} :
    (succ3F ta tb tc td xa ya xb yb xc yc xd yd).Realize v ↔
      TMP.Succ3 (tmData A) (labDec ta (v xa) (v ya)) (labDec tb (v xb) (v yb))
        (labDec tc (v xc) (v yc)) (labDec td (v xd) (v yd)) := by
  unfold succ3F
  by_cases h1 : tb = 1
  · have hb : labDec tb (v xb) (v yb) = .c0 (v xb) := labDec_eq_c0.mpr ⟨h1, rfl⟩
    rw [if_pos h1, hb]
    simp only [TMP.Succ3, Formula.realize_sup]
    by_cases h2 : td = 2
    · have hd : labDec td (v xd) (v yd) = .c1 (v xd) (v yd) := labDec_eq_c1.mpr ⟨h2, rfl, rfl⟩
      rw [hd]
      simp only [h2, if_true, show (2 : Fin 11) ≠ 1 by decide, if_false, Formula.realize_inf,
        realize_eqF, realize_lrF, Formula.realize_not, realize_exLRF, realize_rlF,
        Formula.realize_bot, or_false, Lab.c1.injEq, reduceCtorEq, and_false]
      constructor
      · rintro (⟨e, h⟩ | ⟨⟨e, h⟩, h'⟩)
        · exact Or.inl ⟨_, h, e, rfl⟩
        · exact Or.inr ⟨h, _, h', e, rfl⟩
      · rintro (⟨q', h, e, rfl⟩ | ⟨h, q', h', e, rfl⟩)
        · exact Or.inl ⟨e, h⟩
        · exact Or.inr ⟨⟨e, h⟩, h'⟩
    · by_cases h3 : td = 1
      · have hd : labDec td (v xd) (v yd) = .c0 (v xd) := labDec_eq_c0.mpr ⟨h3, rfl⟩
        rw [hd]
        simp only [h2, h3, if_true, if_false, Formula.realize_inf, realize_eqF,
          Formula.realize_not, realize_exLRF, realize_exRLF, Formula.realize_bot, false_or,
          Lab.c0.injEq, reduceCtorEq, and_false, exists_false, false_and,
          show (1 : Fin 11) ≠ 2 by decide]
        tauto
      · have hd : labDec td (v xd) (v yd) = .sep := labDec_eq_sep.mpr ⟨h3, h2⟩
        simp [h2, h3, hd]
  · by_cases h1' : tb = 2
    · have hb : labDec tb (v xb) (v yb) = .c1 (v xb) (v yb) := labDec_eq_c1.mpr ⟨h1', rfl, rfl⟩
      rw [if_neg h1, if_pos h1', hb]
      simp only [TMP.Succ3, Formula.realize_sup]
      by_cases h2 : td = 2
      · have hd : labDec td (v xd) (v yd) = .c1 (v xd) (v yd) := labDec_eq_c1.mpr ⟨h2, rfl, rfl⟩
        rw [hd]
        simp only [h2, if_true, show (2 : Fin 11) ≠ 1 by decide, if_false,
          Formula.realize_inf, realize_eqF, Formula.realize_not,
          realize_exCanWF (v xa) (v ya) (v xc) (v yc), Formula.realize_bot, false_or,
          Lab.c1.injEq, reduceCtorEq, and_false, exists_false]
        tauto
      · by_cases h3 : td = 1
        · have hd : labDec td (v xd) (v yd) = .c0 (v xd) := labDec_eq_c0.mpr ⟨h3, rfl⟩
          rw [hd]
          simp only [h2, h3, if_true, if_false, realize_canWF (v xa) (v ya) (v xc) (v yc),
            Formula.realize_bot, or_false, Lab.c0.injEq, reduceCtorEq, and_false,
            show (1 : Fin 11) ≠ 2 by decide]
          constructor
          · intro h; exact ⟨_, h, rfl⟩
          · rintro ⟨w, h, rfl⟩; exact h
        · have hd : labDec td (v xd) (v yd) = .sep := labDec_eq_sep.mpr ⟨h3, h2⟩
          simp [h2, h3, hd]
    · have hb : labDec tb (v xb) (v yb) = .sep := labDec_eq_sep.mpr ⟨h1, h1'⟩
      rw [if_neg h1, if_neg h1', hb]
      simp only [TMP.Succ3, realize_cF]
      exact labDec_eq_sep.symm

end Realize

end Fo

end Proof
