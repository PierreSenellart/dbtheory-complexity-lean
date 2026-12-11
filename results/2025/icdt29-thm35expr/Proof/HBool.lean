import Proof.HSem5

/-!
# Hardness: the constructed program is a linear Boolean program over `{0}`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section BoolSec

variable (hq : QsatWf A)
include hq

theorem rule_cases {r : Out A} (hr : IsRule r) :
    r.1 = (tRAns, c0) ∨ r.1 = (tRM, c0) ∨ (∃ x, IsQVar x ∧ r.1 = (tRS, c1 x)) ∨
      (∃ c x, (IsCl c ∧ IsQVar x ∧ PosIn c x) ∧ r.1 = (tRL, c2 c x)) ∨
      (∃ c x, (IsCl c ∧ IsQVar x ∧ NegIn c x) ∧ r.1 = (tRN, c2 c x)) := by
  have hd := r.2
  have hs : sortT r.1.1 = 5 := out_isRule.mp hr
  generalize ht : r.1.1 = t at hs hd
  have hr1 : r.1 = (t, r.1.2) := Prod.ext ht rfl
  cases t <;> simp only [sortT] at hs <;> (try exact absurd hs (by decide))
  · exact Or.inl (Prod.ext ht (eq_c0 hd.2.2 rfl))
  · exact Or.inr (Or.inl (Prod.ext ht (eq_c0 hd.2.2 rfl)))
  · exact Or.inr (Or.inr (Or.inl ⟨_, hd.2.1, Prod.ext ht (eq_c1 hd.2.2 rfl)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hd.2.1, Prod.ext ht (eq_c2 hd.2.2 rfl)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hd.2.1, Prod.ext ht (eq_c2 hd.2.2 rfl)⟩)))

/-- Rows of units. -/
theorem units_row {o : Out A} {t' tP : Tag} {sP : SelT} {g : A → Fin 3 → A}
    (ht' : o.1.1 = t') (hl : srcs unitOf t' = [tP]) (hP : lk unitOf tP = some (t', sP))
    (hd : ∀ y, IsQVar y → DomL tP (g y)) (hg : ∀ y y', y < y' → LtL (tP, g y) (tP, g y'))
    (hc : ∀ c : Fin 3 → A, DomL tP c → (o.1.2 = selC sP c ↔ ∃ y, IsQVar y ∧ c = g y)) :
    cntA (UnitOf · o) = (sortedV A).length := by
  rw [cntA, ← length_row tP g]
  congr 1
  refine ordList_eq (out_wf hq) (row_pairwise hd hg) fun p => ?_
  rw [mem_row hd, out_unitOf]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨sP, by rw [he]; show lk unitOf tP = some (o.1.1, sP); rw [ht']; exact hP, ?_⟩
    rw [he]
    exact (hc _ (hd y hy)).mpr ⟨y, hy, rfl⟩
  · intro h
    obtain ⟨ht, he⟩ := link_inv1 (ht' ▸ hl) (ht' ▸ hP) h
    have hdp : DomL tP p.1.2 := ht ▸ p.2
    obtain ⟨y, hy, hcy⟩ := (hc _ hdp).mp he
    exact ⟨y, hy, Prod.ext ht hcy⟩

theorem cnt_units_DM {d : Out A} (hd : d.1 = (tDM, c0)) :
    cntA (UnitOf · d) = (sortedV A).length :=
  units_row hq (tP := tUM) (sP := sN) (g := c1) (by rw [hd]) (by decide) rfl
    (fun y hy => dom1 hq rfl hy) (fun _ _ h => ltL_c1 h)
    fun c hc => by
      rw [hd]
      show c0 = selC sN c ↔ _
      rw [selC_sN]
      exact ⟨fun _ => ⟨c 0, hc.2.1, eq_c1 hc.2.2 rfl⟩, fun _ => rfl⟩

theorem cnt_units_DS {d : Out A} {x : A} (hd : d.1 = (tDS, c1 x)) :
    cntA (UnitOf · d) = (sortedV A).length := by
  have hx : IsQVar x := by have := d.2.2.1; rw [hd] at this; exact this
  exact units_row hq (tP := tUS) (sP := s0) (g := c2 x) (by rw [hd]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => by
      rw [hd]
      show c1 x = selC s0 c ↔ _
      rw [selC_s0]
      constructor
      · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
      · rintro ⟨y, -, rfl⟩; rfl

theorem cnt_units_DK {d : Out A} {c' : A} (hd : d.1 = (tDK, c1 c')) :
    cntA (UnitOf · d) = (sortedV A).length := by
  have hx : IsCl c' := by have := d.2.2.1; rw [hd] at this; exact this
  exact units_row hq (tP := tUK) (sP := s0) (g := c2 c') (by rw [hd]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => by
      rw [hd]
      show c1 c' = selC s0 c ↔ _
      rw [selC_s0]
      constructor
      · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
      · rintro ⟨y, -, rfl⟩; rfl

omit hq in
theorem cnt_pos_row {o : Out A} {t : Tag} {g : A → Fin 3 → A} (h : posL o = row t g) :
    cntA (PosOf · o) = (sortedV A).length := by
  rw [cntA, show ordList (PosOf · o) = posL o from rfl, h, length_row]

/-- The declaration of a symbol, with the right number of units. -/
theorem decl_of_sym {s : Out A} (hs : s = mv ∨ (∃ x, IsQVar x ∧ s = sv x) ∨
    (∃ c, IsCl c ∧ s = kv c)) :
    ∃ d, IsDecl d ∧ DeclSym d s ∧ cntA (UnitOf · d) = (sortedV A).length := by
  rcases hs with rfl | ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩
  · have h := mkD_val (dom0 hq tDM trivial)
    refine ⟨_, by rw [out_isDecl, h]; rfl, (out_declSym).mpr ⟨sN, by rw [h, mv_val hq]; try rfl,
      by rw [h, mv_val hq, selC_sN]⟩, cnt_units_DM hq h⟩
  · have h := mkD_val (dom1 hq (t := tDS) rfl hx)
    refine ⟨_, by rw [out_isDecl, h]; rfl, (out_declSym).mpr ⟨s0, by rw [h, sv_val hq hx]; try rfl,
      by rw [h, sv_val hq hx, selC_s0]; try rfl⟩, cnt_units_DS hq h⟩
  · have h := mkD_val (dom1 hq (t := tDK) rfl hc)
    refine ⟨_, by rw [out_isDecl, h]; rfl, (out_declSym).mpr ⟨s0, by rw [h, kv_val hq hc]; try rfl,
      by rw [h, kv_val hq hc, selC_s0]; try rfl⟩, cnt_units_DK hq h⟩

omit hq in
theorem lk_declSym_sel {t t' : Tag} {s : SelT} (h : lk declSym t = some (t', s)) :
    ∀ j : Fin 3, (j : ℕ) < arT t → s j = some j := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

omit hq in
theorem srcs_declSym_le (t' : Tag) : (srcs declSym t').length ≤ 1 := by
  revert t'; decide

theorem posVar_val {p v : Out A} {t : Tag} {sl : SelT} (hs : lk posVar p.1.1 = some (t, sl))
    {e : Out A} (he : e.1 = (t, selC sl p.1.2)) (h : PosVar p v) : v = e := by
  have h1 := theF_posVar (out_wf hq) h
  rw [posVar_link hq hs he] at h1
  exact h1.symm

theorem mem_posL_row {o p : Out A} {t : Tag} {g : A → Fin 3 → A} (h : posL o = row t g)
    (hd : ∀ y, IsQVar y → DomL t (g y)) (hp : PosOf p o) : ∃ y, IsQVar y ∧ p.1 = (t, g y) := by
  have : p ∈ posL o := (mem_posL (out_wf hq)).mpr hp
  rw [h] at this
  exact (mem_row hd p).mp this

theorem units_pos_lt {a p : Out A} (hp : PosOf p a) : cntA (UnitOf · p) < 1 := by
  rw [cntA_units_pos hq (out_isPos.mp ((out_wf hq).typ_posOf p a hp).1)]; omega

theorem out_boolR : BoolR (Out A) 1 := by
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · intro d d' s hd hd' h1 h2
    obtain ⟨s1, hm1, hs1, he1⟩ := link_cases ((out_declSym).mp h1)
    obtain ⟨s2, hm2, hs2, he2⟩ := link_cases ((out_declSym).mp h2)
    have ht : d.1.1 = d'.1.1 := by
      have hle := srcs_declSym_le s.1.1
      match hl : srcs declSym s.1.1, hm1, hm2 with
      | [u], hm1, hm2 =>
        simp only [List.mem_singleton] at hm1 hm2
        rw [hm1, hm2]
      | [], hm1, _ => simp at hm1
      | _ :: _ :: _, _, _ => rw [hl] at hle; simp at hle
    rw [ht, hs2, Option.some.injEq, Prod.mk.injEq] at hs1
    obtain ⟨-, rfl⟩ := hs1
    apply out_ext
    refine Prod.ext ht (pad_eq (ht ▸ d.2.2.2) d'.2.2.2 fun j hj => ?_)
    have hsel := lk_declSym_sel hs2 j hj
    have := congrFun (he1.symm.trans he2) j
    simp only [selC, hsel] at this
    exact this
  · have h := mkD_val (dom0 hq tDAns trivial)
    refine ⟨_, av, by rw [out_isDecl, h]; rfl, by rw [out_isAns, av_val hq],
      (out_declSym).mpr ⟨sN, by rw [h, av_val hq]; try rfl, by rw [h, av_val hq, selC_sN]⟩,
      fun e he => ?_⟩
    have := link_src ((out_unitOf).mp he)
    rw [h] at this
    exact absurd this (by
      show ¬ e.1.1 ∈ srcs unitOf tDAns
      rw [show srcs unitOf tDAns = [] from by decide]; simp)
  have hV : ∀ {o : Out A} {t : Tag} {g : A → Fin 3 → A}, posL o = row t g →
      cntA (PosOf · o) = (sortedV A).length := fun h => cnt_pos_row h
  rcases rule_cases hq hr with h | h | ⟨x, hx, h⟩ | ⟨c, x, hv, h⟩ | ⟨c, x, hv, h⟩
  · -- the rule for `Ans`
    have hdA := mkD_val (dom0 hq (A := A) tDAns trivial)
    have hpA : posL r = [] := posL_nil hq (t' := tRAns) (by rw [h]) (by decide)
    have ha1 : (mkD tA1 c0 : Out A).1 = (tA1, c0) := mkD_val (dom0 hq tA1 trivial)
    refine ⟨⟨_, av, by rw [out_isDecl, hdA]; rfl, (out_declSym).mpr ⟨sN, by rw [hdA, av_val hq]; try rfl,
      by rw [hdA, av_val hq, selC_sN]⟩, (headSym_av hq).mpr h, ?_⟩, ⟨mkD tA1 c0,
      (out_inBody).mpr ⟨sN, by rw [ha1, h]; try rfl, by rw [ha1, h, selC_sN]⟩⟩, ?_,
      fun a _ _ p hp _ => units_pos_lt hq hp, ?_⟩
    · rw [show cntA (PosOf · r) = 0 by rw [cntA, show ordList (PosOf · r) = posL r from rfl, hpA]; rfl]
      rw [cntA_eq_zero (out_wf hq)]
      intro e he
      have := link_src ((out_unitOf).mp he)
      rw [hdA] at this
      exact absurd this (by
        show ¬ e.1.1 ∈ srcs unitOf tDAns
        rw [show srcs unitOf tDAns = [] from by decide]; simp)
    · intro p v hp
      have : p ∈ posL r := (mem_posL (out_wf hq)).mpr hp
      rw [hpA] at this; simp at this
    · intro a ha hra
      have h1 := body_RAns hq h ha
      obtain ⟨s', hs'⟩ := (out_wf hq).fun_atomSym a hra
      rcases (atomSym_A1 hq h1).mp hs'.1 with ⟨hn, he⟩ | ⟨x0, hx0, he⟩
      · obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inl he)
        exact ⟨d, s', hd1, hd2, hs'.1, hd3.trans (hV (posL_A1 hq h1)).symm⟩
      · obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inl ⟨x0, hx0.1, he⟩))
        exact ⟨d, s', hd1, hd2, hs'.1, hd3.trans (hV (posL_A1 hq h1)).symm⟩
  · -- the rule for `M`
    have haU : (mkD tUU c0 : Out A).1 = (tUU, c0) := mkD_val (dom0 hq tUU trivial)
    obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inl rfl)
    refine ⟨⟨d, mv, hd1, hd2, (headSym_mv hq).mpr h, hd3.trans (hV (posL_RM hq h)).symm⟩,
      ⟨mkD tUU c0, (out_inBody).mpr ⟨sN, by rw [haU, h]; try rfl, by rw [haU, h, selC_sN]⟩⟩, ?_,
      fun a _ _ p hp _ => units_pos_lt hq hp, ?_⟩
    · intro p v hp hpv
      obtain ⟨y, hy, hp1⟩ := mem_posL_row hq (posL_RM hq h) (fun y hy => dom1 hq rfl hy) hp
      have hv := posVar_val hq (by rw [hp1]; rfl) (by rw [xv_val hq hy, hp1, selC_s0]; try rfl) hpv
      subst hv
      have hxm : (mkD tXM (c1 y)).1 = (tXM, c1 y) := mkD_val (dom1 hq rfl hy)
      refine ⟨mkD tXM (c1 y), (out_inBody).mpr ⟨sN, by rw [hxm, h]; try rfl,
        by rw [hxm, h, selC_sN]⟩, Or.inl ?_⟩
      exact (eqLhs_xv hq (by rw [hxm]; try rfl) hy (by rw [hxm, selC_s0]; try rfl)).mpr rfl
    · intro a ha hra
      rcases body_RM hq h ha with ⟨y, hy, h1⟩ | h1 | ⟨c, hc, h1⟩
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
      · obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inr ⟨c, hc, rfl⟩))
        exact ⟨d, kv c, hd1, hd2, (atomSym_KA hq h1 hc).mpr rfl, hd3.trans (hV (posL_KA hq h1)).symm⟩
  · -- the rule for `S_x`
    have hn0 : (mkD tN0 (c1 x)).1 = (tN0, c1 x) := mkD_val (dom1 hq rfl hx)
    have hin0 : InBody (mkD tN0 (c1 x)) r :=
      (out_inBody).mpr ⟨s0, by rw [hn0, h]; try rfl, by rw [hn0, h, selC_s0]; try rfl⟩
    obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inl ⟨x, hx, rfl⟩))
    refine ⟨⟨d, sv x, hd1, hd2, (headSym_sv hq hx).mpr h, hd3.trans (hV (posL_RS hq h)).symm⟩,
      ⟨_, hin0⟩, ?_, fun a _ _ p hp _ => units_pos_lt hq hp, ?_⟩
    · intro p v hp hpv
      obtain ⟨y, hy, hp1⟩ := mem_posL_row hq (posL_RS hq h) (fun y hy => dom2 hq rfl ⟨hx, hy⟩) hp
      have hv := posVar_val hq (by rw [hp1]; rfl) (by rw [xv_val hq hy, hp1, selC_s1]; try rfl) hpv
      subst hv
      by_cases hyx : y = x
      · subst hyx
        have hxx : (mkD tXX (c1 y)).1 = (tXX, c1 y) := mkD_val (dom1 hq rfl hy)
        refine ⟨mkD tXX (c1 y), (out_inBody).mpr ⟨s0, by rw [hxx, h]; try rfl,
          by rw [hxx, h, selC_s0]; try rfl⟩, Or.inl ?_⟩
        exact (eqLhs_xv hq (by rw [hxx]; try rfl) hy (by rw [hxx, selC_s0]; try rfl)).mpr rfl
      · have hpn : (mkD tPN0 (c2 x y)).1 = (tPN0, c2 x y) := mkD_val (dom2 hq rfl ⟨hx, hy⟩)
        refine ⟨_, hin0, Or.inr ⟨mkD tPN0 (c2 x y), (out_posOf).mpr ⟨s0, by rw [hpn, hn0]; try rfl,
          by rw [hpn, hn0, selC_s0]; try rfl⟩, (out_posVar).mpr (Or.inr (Or.inl ⟨by rw [hpn],
          Or.inr ⟨by rw [hpn]; exact fun he => hyx he.symm, by rw [xv_val hq hy],
            by rw [xv_val hq hy, hpn]; try rfl, by rw [xv_val hq hy]; exact pad_c1 rfl y⟩⟩))⟩⟩
    · intro a ha hra
      rcases body_RS hq h ha with h1 | h1 | h1 | h1 | h1
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
      all_goals
        obtain ⟨s', hs'⟩ := (out_wf hq).fun_atomSym a hra
        have hpl : cntA (PosOf · a) = (sortedV A).length := by
          first | exact hV (posL_N0 hq h1) | exact hV (posL_N1 hq h1)
        rcases (atomSym_N hq (by first | exact Or.inl h1 | exact Or.inr h1)).mp hs'.1 with
          ⟨hl, he⟩ | ⟨x', hx', he⟩
        · obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inl he)
          exact ⟨d, s', hd1, hd2, hs'.1, hd3.trans hpl.symm⟩
        · obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inl ⟨x', hx'.1, he⟩))
          exact ⟨d, s', hd1, hd2, hs'.1, hd3.trans hpl.symm⟩
  · -- the positive literal rules
    have hlp : (mkD tLp (c2 c x)).1 = (tLp, c2 c x) := mkD_val (dom2 hq rfl hv)
    obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inr ⟨c, hv.1, rfl⟩))
    refine ⟨⟨d, kv c, hd1, hd2, (out_headSym).mpr ⟨s0, by rw [h, kv_val hq hv.1]; try rfl,
        by rw [h, kv_val hq hv.1, selC_s0]; try rfl⟩, hd3.trans (hV (posL_RL hq h)).symm⟩,
      ⟨mkD tLp (c2 c x), (out_inBody).mpr ⟨s01, by rw [hlp, h]; try rfl,
        by rw [hlp, h, selC_s01]; try rfl⟩⟩, ?_, fun a _ _ p hp _ => units_pos_lt hq hp, ?_⟩
    · intro p v hp hpv
      obtain ⟨y, hy, hp1⟩ := mem_posL_row hq (posL_RL hq h) (fun y hy => dom3 hq rfl ⟨hv, hy⟩) hp
      have hv' := posVar_val hq (by rw [hp1]; rfl) (by rw [xv_val hq hy, hp1, selC_s2]; try rfl) hpv
      subst hv'
      have hxl : (mkD tXL (c3 c x y)).1 = (tXL, c3 c x y) := mkD_val (dom3 hq rfl ⟨hv, hy⟩)
      refine ⟨mkD tXL (c3 c x y), (out_inBody).mpr ⟨s01, by rw [hxl, h]; try rfl,
        by rw [hxl, h, selC_s01]; try rfl⟩, Or.inl ?_⟩
      exact (eqLhs_xv hq (by rw [hxl]; try rfl) hy (by rw [hxl, selC_s2]; try rfl)).mpr rfl
    · intro a ha hra
      rcases body_RL hq h ha with h1 | ⟨y, hy, h1⟩
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
  · -- the negative literal rules
    have hln : (mkD tLn (c2 c x)).1 = (tLn, c2 c x) := mkD_val (dom2 hq rfl hv)
    obtain ⟨d, hd1, hd2, hd3⟩ := decl_of_sym hq (Or.inr (Or.inr ⟨c, hv.1, rfl⟩))
    refine ⟨⟨d, kv c, hd1, hd2, (out_headSym).mpr ⟨s0, by rw [h, kv_val hq hv.1]; try rfl,
        by rw [h, kv_val hq hv.1, selC_s0]; try rfl⟩, hd3.trans (hV (posL_RN hq h)).symm⟩,
      ⟨mkD tLn (c2 c x), (out_inBody).mpr ⟨s01, by rw [hln, h]; try rfl,
        by rw [hln, h, selC_s01]; try rfl⟩⟩, ?_, fun a _ _ p hp _ => units_pos_lt hq hp, ?_⟩
    · intro p v hp hpv
      obtain ⟨y, hy, hp1⟩ := mem_posL_row hq (posL_RN hq h) (fun y hy => dom3 hq rfl ⟨hv, hy⟩) hp
      have hv' := posVar_val hq (by rw [hp1]; rfl) (by rw [xv_val hq hy, hp1, selC_s2]; try rfl) hpv
      subst hv'
      have hxl : (mkD tXN (c3 c x y)).1 = (tXN, c3 c x y) := mkD_val (dom3 hq rfl ⟨hv, hy⟩)
      refine ⟨mkD tXN (c3 c x y), (out_inBody).mpr ⟨s01, by rw [hxl, h]; try rfl,
        by rw [hxl, h, selC_s01]; try rfl⟩, Or.inl ?_⟩
      exact (eqLhs_xv hq (by rw [hxl]; try rfl) hy (by rw [hxl, selC_s2]; try rfl)).mpr rfl
    · intro a ha hra
      rcases body_RN hq h ha with h1 | ⟨y, hy, h1⟩
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))

end BoolSec

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- A rank of the symbols, decreasing along dependencies. -/
noncomputable def hh (s : Out A) : ℕ :=
  if s.1.1 = tAns then 2 * Fintype.card A + 4
  else if s.1.1 = tS then Fintype.card A + 2 + afterCnt (s.1.2 0)
  else if s.1.1 = tM then 1 else 0

theorem afterCnt_le (x : A) : afterCnt x ≤ Fintype.card A := by
  unfold afterCnt; exact Finset.card_filter_le _ _

section LinSec

variable (hq : QsatWf A)
include hq

theorem hh_av : hh (av : Out A) = 2 * Fintype.card A + 4 := by rw [hh, av_val hq]; simp
theorem hh_mv : hh (mv : Out A) = 1 := by rw [hh, mv_val hq]; simp
theorem hh_sv {x : A} (hx : IsQVar x) : hh (sv x) = Fintype.card A + 2 + afterCnt x := by
  rw [hh, sv_val hq hx]; simp
theorem hh_kv {c : A} (hc : IsCl c) : hh (kv c) = 0 := by rw [hh, kv_val hq hc]; simp

theorem headSym_eq {r s s' : Out A} (hr : IsRule r) (h : HeadSym r s) (h' : HeadSym r s') :
    s = s' := by
  obtain ⟨y, -, hu⟩ := (out_wf hq).fun_headSym r hr
  rw [hu s h, hu s' h']

theorem depA_hh {x y : Out A} (h : DepA x y) : hh y < hh x := by
  obtain ⟨r, a, hr, hx, ha, hra, hy⟩ := h
  have hN := afterCnt_le (A := A)
  rcases rule_cases hq hr with h | h | ⟨x0, hx0, h⟩ | ⟨c, x', hv, h⟩ | ⟨c, x', hv, h⟩
  · rw [← headSym_eq hq hr ((headSym_av hq).mpr h) hx, hh_av hq]
    rcases (atomSym_A1 hq (body_RAns hq h ha)).mp hy with ⟨-, rfl⟩ | ⟨x1, hx1, rfl⟩
    · rw [hh_mv hq]; omega
    · rw [hh_sv hq hx1.1]; have := hN x1; omega
  · rw [← headSym_eq hq hr ((headSym_mv hq).mpr h) hx, hh_mv hq]
    rcases body_RM hq h ha with ⟨y', hy', h1⟩ | h1 | ⟨c, hc, h1⟩
    · exact absurd hra (not_rel_of h1 (by decide))
    · exact absurd hra (not_rel_of h1 (by decide))
    · rw [(atomSym_KA hq h1 hc).mp hy, hh_kv hq hc]; omega
  · rw [← headSym_eq hq hr ((headSym_sv hq hx0).mpr h) hx, hh_sv hq hx0]
    have hN0 : a.1 = (tN0, c1 x0) ∨ a.1 = (tN1, c1 x0) := by
      rcases body_RS hq h ha with h1 | h1 | h1 | h1 | h1
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact absurd hra (not_rel_of h1 (by decide))
      · exact Or.inl h1
      · exact Or.inr h1
    rcases (atomSym_N hq hN0).mp hy with ⟨-, rfl⟩ | ⟨x1, hx1, rfl⟩
    · rw [hh_mv hq]; omega
    · rw [hh_sv hq hx1.1]; have := afterCnt_lt hq hx1; omega
  · rcases body_RL hq h ha with h1 | ⟨y', hy', h1⟩
    · exact absurd hra (not_rel_of h1 (by decide))
    · exact absurd hra (not_rel_of h1 (by decide))
  · rcases body_RN hq h ha with h1 | ⟨y', hy', h1⟩
    · exact absurd hra (not_rel_of h1 (by decide))
    · exact absurd hra (not_rel_of h1 (by decide))

theorem transGen_hh {x y : Out A} (h : Relation.TransGen DepA x y) : hh y < hh x := by
  induction h with
  | single h => exact depA_hh hq h
  | tail _ h ih => exact (depA_hh hq h).trans ih

theorem out_linR : LinR (Out A) := by
  intro r a b h sa sb _ _ _ _ _ _ _ _ _ hm
  exact lt_irrefl _ (transGen_hh hq (hm.1.1.trans hm.1.2))

end LinSec

end FCProof
