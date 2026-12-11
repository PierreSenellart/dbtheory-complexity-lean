import Proof.HComp

/-!
# Hardness: building the run of an accepting computation

The first sweep writes the initial tape; each main sweep performs one step of
the machine, with one event per slot, a delay of `1 / N` between events
(`N` slots), so that every visit of a slot is exactly one time unit after the
previous one.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

/-- The invariant of the first sweep, before the slot of rank `i`. -/
def InitInv (A : Type) [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
    (V : Valuation) (i : ℕ) : Prop :=
  ∀ (p a : A) (hp : TMPosn p), (rk p a < i → ClkOK V i p a hp (ITape p a)) ∧
    (i ≤ rk p a → FreshOK V p a hp)

/-- The invariant of a main sweep for configuration `c`, writing `b` at `h`,
before the slot of rank `i`. -/
def MainInv (c : Config A) (h b : A) (V : Valuation) (i : ℕ) : Prop :=
  ∀ p a (hp : TMPosn p), ClkOK V i p a hp (if rk p a < i then upd c h b p = a else c.tape p = a)

theorem eps_pos (hw : MWF A) : (0 : ℚ) < 1 / nSl A := by
  have := nSl_pos (posn_ex hw); positivity

/-! ### The first sweep -/

theorem phase_t0 (hw : MWF A) :
    ∃ V, ∃ p a : A, ∃ hf : FirstSlot p a, RReach (eCI p a hf.1) V ∧ InitInv A V 0 := by
  obtain ⟨p, a, hf⟩ := exists_first (posn_ex hw)
  let t : OU A := mkO (.tr .t0) (mt A) ⟨hw, allMin_amin⟩
  have hk : t.1.1 = .tr .t0 := rfl
  refine ⟨_, p, a, hf, rreach_step rreach_init t .t0 hk ⟨rfl, allMin_amin⟩ (eCI p a hf.1)
    ⟨rfl, hf, tail2_tup _ _⟩ (eps_pos hw) (guard_sat_ntm t _ hk rfl _),
    fun p' a' hp' => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩⟩
  exact fresh_reset t .t0 hk (rw_t0 _ _ _ hp').1 (rw_t0 _ _ _ hp').2

theorem phase_ti (hw : MWF A) {i : ℕ} (hi : i + 1 < nSl A) {V : Valuation} {p a : A}
    {hp : TMPosn p} (hr : rk p a = i) (hR : RReach (eCI p a hp) V) (hI : InitInv A V i) :
    ∃ V', ∃ p' a' : A, ∃ hp' : TMPosn p', rk p' a' = i + 1 ∧ RReach (eCI p' a' hp') V' ∧
      InitInv A V' (i + 1) := by
  have hnl : ¬ LastSlot p a := not_last_of_rk (by rw [hr]; exact hi)
  obtain ⟨p', a', hn⟩ := exists_next hp hnl
  let t : OU A := mkO (.tr .ti) (tup p a (amin A) (amin A) (amin A))
    ⟨hw, hp, hnl, tail2_tup _ _⟩
  have hk : t.1.1 = .tr .ti := rfl
  have hmod : (i + 1) % nSl A = i + 1 := Nat.mod_eq_of_lt hi
  refine ⟨_, p', a', hn.2.1, by rw [rk_next hn, hr],
    rreach_step hR t .ti hk ⟨rfl, (clockT_iff _ _ _).mpr rfl⟩ (eCI p' a' hn.2.1)
      ⟨rfl, hn, tail2_tup _ _⟩ (eps_pos hw) (guard_sat_ntm t _ hk rfl _),
    fun p'' a'' hp'' => ⟨fun hlt => ?_, fun hle => ?_⟩⟩
  · by_cases he : rk p'' a'' = i
    · obtain ⟨rfl, rfl⟩ := rk_inj hp'' hp (he.trans hr.symm)
      obtain ⟨v, hv0, -, hv⟩ := (hI p'' a'' hp'').2 (by omega)
      have := clk_cur t .ti hk hv hv0 (by omega) he ((rw_ti _ _ _).1.mpr ⟨rfl, rfl⟩)
      rw [hmod] at this
      exact clk_congr this ((rw_ti _ _ _).2.trans ⟨fun h => h.2, fun h => ⟨⟨rfl, rfl⟩, h⟩⟩)
    · have hne : ¬ (p'' = p ∧ a'' = a) := by
        rintro ⟨rfl, rfl⟩; exact he hr
      have := clk_keep t .ti hk ((hI p'' a'' hp'').1 (by omega)) (by omega) he
        (fun h => hne ((rw_ti _ _ _).1.mp h)) (fun h => hne (((rw_ti _ _ _).2.mp h).1))
      rwa [hmod] at this
  · have hne : ¬ (p'' = p ∧ a'' = a) := by
      rintro ⟨rfl, rfl⟩; omega
    exact fresh_keep t .ti hk (eps_pos hw) ((hI p'' a'' hp'').2 (by omega))
      (fun h => hne ((rw_ti _ _ _).1.mp h)) (fun h => hne (((rw_ti _ _ _).2.mp h).1))

theorem init_sweep (hw : MWF A) :
    ∃ V, ∃ p a : A, ∃ hl : LastSlot p a, RReach (eCI p a hl.1) V ∧ InitInv A V (nSl A - 1) := by
  have hN := nSl_pos (posn_ex hw)
  have key : ∀ j, j < nSl A → ∃ V, ∃ p a : A, ∃ hp : TMPosn p, rk p a = j ∧ RReach (eCI p a hp) V ∧
      InitInv A V j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨V, p, a, hf, hR, hI⟩ := phase_t0 hw
      exact ⟨V, p, a, hf.1, rk_first hf, hR, hI⟩
    | succ j ih =>
      intro hj
      obtain ⟨V, p, a, hp, hr, hR, hI⟩ := ih (by omega)
      obtain ⟨V', p', a', hp', hr', hR', hI'⟩ := phase_ti hw hj hr hR hI
      exact ⟨V', p', a', hp', hr', hR', hI'⟩
  obtain ⟨V, p, a, hp, hr, hR, hI⟩ := key (nSl A - 1) (by omega)
  exact ⟨V, p, a, last_of_rk hp (by omega), hR, hI⟩

theorem mod_last (hw : MWF A) : (nSl A - 1 + 1) % nSl A = 0 := by
  have := nSl_pos (posn_ex hw)
  rw [Nat.sub_add_cancel this, Nat.mod_self]

/-- The end of the first sweep, starting the first step of the machine. -/
theorem phase_til (hw : MWF A) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCI p a hl.1) V) (hI : InitInv A V (nSl A - 1)) {τ b q h0 : A}
    (htr : TMTr τ) (hq : TMStart q) (hsrc : TMSrc τ q) (hwr : TMWrite τ b)
    (hh0 : MinPos TMLe TMPosn h0) :
    ∃ V', ∃ fp fa : A, ∃ hf : FirstSlot fp fa,
      RReach (eCR τ b h0 fp fa htr hh0.1 hf.1) V' ∧
      MainInv ⟨q, h0, tape0 hw⟩ h0 b V' 0 := by
  obtain ⟨fp, fa, hf⟩ := exists_first (posn_ex hw)
  let t : OU A := mkO (.tr .til) (tup τ b (amin A) (amin A) (amin A))
    ⟨hw, htr, ⟨q, hq, hsrc⟩, hwr, tail2_tup _ _⟩
  have hk : t.1.1 = .tr .til := rfl
  have hr : rk p a = nSl A - 1 := rk_last hl
  have hN := nSl_pos (posn_ex hw)
  refine ⟨_, fp, fa, hf, rreach_step hR t .til hk ⟨rfl, hl, tail2_tup _ _⟩
    (eCR τ b h0 fp fa htr hh0.1 hf.1) ⟨rfl, rfl, rfl, hh0, hf⟩ (eps_pos hw)
    (guard_sat_ntm t _ hk rfl _), fun p' a' hp' => ?_⟩
  rw [if_neg (Nat.not_lt_zero _), ← mod_last hw]
  by_cases he : rk p' a' = nSl A - 1
  · obtain ⟨rfl, rfl⟩ := rk_inj hp' hl.1 (he.trans hr.symm)
    obtain ⟨v, hv0, -, hv⟩ := (hI p' a' hp').2 (by omega)
    have := clk_cur t .til hk hv hv0 (by omega) he ((rw_til _ _ _).1.mpr hl)
    exact clk_congr this ((rw_til _ _ _).2.trans ⟨fun h => (itape_iff hw _ _).mp h.2,
      fun h => ⟨hl, (itape_iff hw _ _).mpr h⟩⟩)
  · have hlt : rk p' a' < nSl A - 1 := by have := rk_lt (a := a') hp'; omega
    have hnl : ¬ LastSlot p' a' := fun h => he (rk_last h)
    have := clk_keep t .til hk ((hI p' a' hp').1 hlt) (by omega) he
      (fun h => hnl ((rw_til _ _ _).1.mp h)) (fun h => hnl (((rw_til _ _ _).2.mp h).1))
    exact clk_congr this (itape_iff hw _ _)

/-- The end of the first sweep, when the start state accepts. -/
theorem phase_tia (hw : MWF A) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCI p a hl.1) V) {q : A} (hq : TMStart q) (hacc : TMAcc q) :
    ∃ V', RReach (eAcc : OU A) V' := by
  let t : OU A := mkO (.tr .tia) (mt A) ⟨hw, allMin_amin, q, hq, hacc⟩
  have hk : t.1.1 = .tr .tia := rfl
  exact ⟨_, rreach_step hR t .tia hk ⟨rfl, hl, tail2_tup _ _⟩ eAcc ⟨rfl, allMin_amin⟩
    (eps_pos hw) (guard_sat_ntm t _ hk rfl _)⟩

/-! ### Main sweeps -/

theorem phase_tm_k (hw : MWF A) (k : TK) (hk2 : k = .tm0 ∨ k = .tm1) {c : Config A}
    {τ b h : A} (htr : TMTr τ) (hh : TMPosn h) {i : ℕ} (hi : i + 1 < nSl A) {V : Valuation}
    {p a : A} {hp : TMPosn p} (hr : rk p a = i) (hR : RReach (eCR τ b h p a htr hh hp) V)
    (hI : MainInv c h b V i) (hT : TDom k (tup τ b h p a))
    (hbit : bit1 k = true ↔ c.tape p = a) :
    ∃ V', ∃ p' a' : A, ∃ hp' : TMPosn p', rk p' a' = i + 1 ∧
      RReach (eCR τ b h p' a' htr hh hp') V' ∧ MainInv c h b V' (i + 1) := by
  have hnl : ¬ LastSlot p a := not_last_of_rk (by rw [hr]; exact hi)
  obtain ⟨p', a', hn⟩ := exists_next hp hnl
  let t : OU A := mkO (.tr k) (tup τ b h p a) hT
  have hk : t.1.1 = .tr k := rfl
  have htm : isTM k = true := by rcases hk2 with rfl | rfl <;> rfl
  have hal : atLast k = false := by rcases hk2 with rfl | rfl <;> rfl
  have hmod : (i + 1) % nSl A = i + 1 := Nat.mod_eq_of_lt hi
  have hsl : SlotOf k t.1.2 p a := by simp [SlotOf, hal]; exact ⟨rfl, rfl⟩
  have hslot : ∀ p'' a'', SlotOf k t.1.2 p'' a'' ↔ p'' = p ∧ a'' = a := by
    intro p'' a''; simp [SlotOf, hal]; rfl
  have hcur : ClkOK V i p a hp (c.tape p = a) :=
    clk_congr (hI p a hp) (by rw [hr, if_neg (lt_irrefl _)])
  have hs : SrcR k t.1.2 (eCR τ b h p a htr hh hp).1.1 (eCR τ b h p a htr hh hp).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hd : DstR k t.1.2 (eCR τ b h p' a' htr hh hn.2.1).1.1
      (eCR τ b h p' a' htr hh hn.2.1).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, hn⟩
  refine ⟨_, p', a', hn.2.1, by rw [rk_next hn, hr],
    rreach_step hR t k hk hs _ hd (eps_pos hw)
      (guard_main t k hk htm hsl hcur hr (by omega) hbit), fun p'' a'' hp'' => ?_⟩
  rw [← hmod]
  by_cases he : rk p'' a'' = i
  · obtain ⟨rfl, rfl⟩ := rk_inj hp'' hp (he.trans hr.symm)
    obtain ⟨-, v, hv, hv1, -⟩ := hcur
    have := clk_cur t k hk hv ((CW_nonneg _ _ _).trans hv1) (by omega) he
      ((rw_tm k htm _ _ _).1.mpr hsl)
    refine clk_congr this ((rw_tm k htm _ _ _).2.trans ?_)
    rw [and_iff_right hsl, if_pos (by omega)]
    exact newbit_upd k _ c _ _ hbit
  · have hne : ¬ (p'' = p ∧ a'' = a) := by
      rintro ⟨rfl, rfl⟩; exact he hr
    have := clk_keep t k hk (hI p'' a'' hp'') (by omega) he
      (fun h => hne ((hslot _ _).mp ((rw_tm k htm _ _ _).1.mp h)))
      (fun h => hne ((hslot _ _).mp ((rw_tm k htm _ _ _).2.mp h).1))
    refine clk_congr this ?_
    by_cases hlt : rk p'' a'' < i
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]

theorem phase_tm (hw : MWF A) {c : Config A} {τ b h : A} (htr : TMTr τ) (hh : TMPosn h)
    (hread : TMRead τ (c.tape h)) {i : ℕ} (hi : i + 1 < nSl A) {V : Valuation}
    {p a : A} {hp : TMPosn p} (hr : rk p a = i) (hR : RReach (eCR τ b h p a htr hh hp) V)
    (hI : MainInv c h b V i) :
    ∃ V', ∃ p' a' : A, ∃ hp' : TMPosn p', rk p' a' = i + 1 ∧
      RReach (eCR τ b h p' a' htr hh hp') V' ∧ MainInv c h b V' (i + 1) := by
  have hnl : ¬ LastSlot p a := not_last_of_rk (by rw [hr]; exact hi)
  by_cases hb : c.tape p = a
  · refine phase_tm_k hw .tm1 (Or.inr rfl) htr hh hi hr hR hI
      ⟨hw, htr, hh, hp, hnl, fun e => ?_⟩ (by simp [bit1, hb])
    show TMRead τ a
    rw [← hb]; rw [show p = h from e]; exact hread
  · exact phase_tm_k hw .tm0 (Or.inl rfl) htr hh hi hr hR hI ⟨hw, htr, hh, hp, hnl⟩
      (by simp [bit1, hb])

/-- A whole main sweep. -/
theorem main_sweep (hw : MWF A) {c : Config A} {τ b h : A} (htr : TMTr τ) (hh : TMPosn h)
    (hread : TMRead τ (c.tape h)) {V : Valuation} {p a : A} (hf : FirstSlot p a)
    (hR : RReach (eCR τ b h p a htr hh hf.1) V) (hI : MainInv c h b V 0) :
    ∃ V', ∃ p a : A, ∃ hl : LastSlot p a,
      RReach (eCR τ b h p a htr hh hl.1) V' ∧ MainInv c h b V' (nSl A - 1) := by
  have hN := nSl_pos (posn_ex hw)
  have key : ∀ j, j < nSl A → ∃ V, ∃ p a : A, ∃ hp : TMPosn p, rk p a = j ∧
      RReach (eCR τ b h p a htr hh hp) V ∧ MainInv c h b V j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨V, p, a, hf.1, rk_first hf, hR, hI⟩
    | succ j ih =>
      intro hj
      obtain ⟨V, p, a, hp, hr, hR, hI⟩ := ih (by omega)
      exact phase_tm hw htr hh hread hj hr hR hI
  obtain ⟨V, p, a, hp, hr, hR, hI⟩ := key (nSl A - 1) (by omega)
  exact ⟨V, p, a, last_of_rk hp (by omega), hR, hI⟩

/-! ### The end of a main sweep -/

theorem phase_tml_k (hw : MWF A) (k : TK) (hk2 : k = .tml0 ∨ k = .tml1) {c : Config A}
    {τ b h : A} (htr : TMTr τ) (hh : TMPosn h) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCR τ b h p a htr hh hl.1) V) (hI : MainInv c h b V (nSl A - 1))
    {τ₂ b₂ h' q : A} (htr₂ : TMTr τ₂) (hm : Move τ h h')
    (hT : TDom k (tup τ b h τ₂ b₂)) (hbit : bit1 k = true ↔ c.tape p = a) :
    ∃ V', ∃ fp fa : A, ∃ hf : FirstSlot fp fa,
      RReach (eCR τ₂ b₂ h' fp fa htr₂ (move_posn hm) hf.1) V' ∧
      MainInv ⟨q, h', fun x => upd c h b x⟩ h' b₂ V' 0 := by
  obtain ⟨fp, fa, hf⟩ := exists_first (posn_ex hw)
  let t : OU A := mkO (.tr k) (tup τ b h τ₂ b₂) hT
  have hk : t.1.1 = .tr k := rfl
  have htm : isTM k = true := by rcases hk2 with rfl | rfl <;> rfl
  have hal : atLast k = true := by rcases hk2 with rfl | rfl <;> rfl
  have hr : rk p a = nSl A - 1 := rk_last hl
  have hN := nSl_pos (posn_ex hw)
  have hslot : ∀ p'' a'', SlotOf k t.1.2 p'' a'' ↔ LastSlot p'' a'' := by
    intro p'' a''; simp [SlotOf, hal]
  have hsl : SlotOf k t.1.2 p a := (hslot p a).mpr hl
  have hcur : ClkOK V (nSl A - 1) p a hl.1 (c.tape p = a) :=
    clk_congr (hI p a hl.1) (by rw [hr, if_neg (lt_irrefl _)])
  have hs : SrcR k t.1.2 (eCR τ b h p a htr hh hl.1).1.1 (eCR τ b h p a htr hh hl.1).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, hl⟩
  have hd : DstR k t.1.2 (eCR τ₂ b₂ h' fp fa htr₂ (move_posn hm) hf.1).1.1
      (eCR τ₂ b₂ h' fp fa htr₂ (move_posn hm) hf.1).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, hm, hf⟩
  refine ⟨_, fp, fa, hf, rreach_step hR t k hk hs _ hd (eps_pos hw)
      (guard_main t k hk htm hsl hcur hr (by omega) hbit), fun p'' a'' hp'' => ?_⟩
  rw [if_neg (Nat.not_lt_zero _), ← mod_last hw]
  by_cases he : rk p'' a'' = nSl A - 1
  · obtain ⟨rfl, rfl⟩ := rk_inj hp'' hl.1 (he.trans hr.symm)
    obtain ⟨-, v, hv, hv1, -⟩ := hcur
    have := clk_cur t k hk hv ((CW_nonneg _ _ _).trans hv1) (by omega) he
      ((rw_tm k htm _ _ _).1.mpr hsl)
    refine clk_congr this ((rw_tm k htm _ _ _).2.trans ?_)
    rw [and_iff_right hsl]
    exact newbit_upd k _ c _ _ hbit
  · have hlt : rk p'' a'' < nSl A - 1 := by have := rk_lt (a := a'') hp''; omega
    have hnl : ¬ LastSlot p'' a'' := fun h => he (rk_last h)
    have := clk_keep t k hk (hI p'' a'' hp'') (by omega) he
      (fun h => hnl ((hslot _ _).mp ((rw_tm k htm _ _ _).1.mp h)))
      (fun h => hnl ((hslot _ _).mp ((rw_tm k htm _ _ _).2.mp h).1))
    refine clk_congr this ?_
    rw [if_pos hlt]

theorem phase_tma_k (hw : MWF A) (k : TK) (hk2 : k = .tma0 ∨ k = .tma1) {c : Config A}
    {τ b h : A} (htr : TMTr τ) (hh : TMPosn h) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCR τ b h p a htr hh hl.1) V) (hI : MainInv c h b V (nSl A - 1))
    (hT : TDom k (tup τ b h (amin A) (amin A))) (hbit : bit1 k = true ↔ c.tape p = a) :
    ∃ V', RReach (eAcc : OU A) V' := by
  let t : OU A := mkO (.tr k) (tup τ b h (amin A) (amin A)) hT
  have hk : t.1.1 = .tr k := rfl
  have htm : isTM k = true := by rcases hk2 with rfl | rfl <;> rfl
  have hal : atLast k = true := by rcases hk2 with rfl | rfl <;> rfl
  have hr : rk p a = nSl A - 1 := rk_last hl
  have hN := nSl_pos (posn_ex hw)
  have hsl : SlotOf k t.1.2 p a := by simp [SlotOf, hal]; exact hl
  have hcur : ClkOK V (nSl A - 1) p a hl.1 (c.tape p = a) :=
    clk_congr (hI p a hl.1) (by rw [hr, if_neg (lt_irrefl _)])
  have hs : SrcR k t.1.2 (eCR τ b h p a htr hh hl.1).1.1 (eCR τ b h p a htr hh hl.1).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, hl⟩
  have hd : DstR k t.1.2 (eAcc : OU A).1.1 (eAcc : OU A).1.2 := by
    rcases hk2 with rfl | rfl <;> exact ⟨rfl, allMin_amin⟩
  exact ⟨_, rreach_step hR t k hk hs _ hd (eps_pos hw)
      (guard_main t k hk htm hsl hcur hr (by omega) hbit)⟩

theorem readAtLast_of {c : Config A} {τ h p a : A} (hl : LastSlot p a)
    (hread : TMRead τ (c.tape h)) (hb : c.tape p = a) : ReadAtLast τ h := by
  intro p' a' hl' e
  obtain ⟨rfl, rfl⟩ := last_unique hl' hl
  rw [← hb, e]; exact hread

theorem phase_tml (hw : MWF A) {c : Config A} {τ b h : A} (htr : TMTr τ) (hh : TMPosn h)
    (hread : TMRead τ (c.tape h)) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCR τ b h p a htr hh hl.1) V) (hI : MainInv c h b V (nSl A - 1))
    {τ₂ b₂ h' q : A} (htr₂ : TMTr τ₂) (hq : TMDst τ q ∧ TMSrc τ₂ q) (hwr₂ : TMWrite τ₂ b₂)
    (hm : Move τ h h') :
    ∃ V', ∃ fp fa : A, ∃ hf : FirstSlot fp fa,
      RReach (eCR τ₂ b₂ h' fp fa htr₂ (move_posn hm) hf.1) V' ∧
      MainInv ⟨q, h', fun x => upd c h b x⟩ h' b₂ V' 0 := by
  by_cases hb : c.tape p = a
  · exact phase_tml_k hw .tml1 (Or.inr rfl) htr hh hl hR hI htr₂ hm
      ⟨hw, htr, hh, htr₂, ⟨q, hq⟩, hwr₂, ⟨h', hm⟩, readAtLast_of hl hread hb⟩ (by simp [bit1, hb])
  · exact phase_tml_k hw .tml0 (Or.inl rfl) htr hh hl hR hI htr₂ hm
      ⟨hw, htr, hh, htr₂, ⟨q, hq⟩, hwr₂, ⟨h', hm⟩⟩ (by simp [bit1, hb])

theorem phase_tma (hw : MWF A) {c : Config A} {τ b h : A} (htr : TMTr τ) (hh : TMPosn h)
    (hread : TMRead τ (c.tape h)) {V : Valuation} {p a : A} (hl : LastSlot p a)
    (hR : RReach (eCR τ b h p a htr hh hl.1) V) (hI : MainInv c h b V (nSl A - 1))
    {h' q : A} (hq : TMDst τ q ∧ TMAcc q) (hm : Move τ h h') :
    ∃ V', RReach (eAcc : OU A) V' := by
  have h3 : Tail3 (tup τ b h (amin A) (amin A)) := ⟨isMinA_amin, isMinA_amin⟩
  by_cases hb : c.tape p = a
  · exact phase_tma_k hw .tma1 (Or.inr rfl) htr hh hl hR hI
      ⟨hw, htr, hh, ⟨q, hq⟩, ⟨h', hm⟩, h3, readAtLast_of hl hread hb⟩ (by simp [bit1, hb])
  · exact phase_tma_k hw .tma0 (Or.inl rfl) htr hh hl hR hI
      ⟨hw, htr, hh, ⟨q, hq⟩, ⟨h', hm⟩, h3⟩ (by simp [bit1, hb])

/-! ### Following the computation -/

theorem mainInv_congr {c c' : Config A} {h b h' b' : A} {V : Valuation}
    (hI : MainInv c h b V 0) (e : ∀ x, c'.tape x = c.tape x) : MainInv c' h' b' V 0 := by
  intro p a hp
  refine clk_congr (hI p a hp) ?_
  rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _), e]

/-- What a reachable configuration offers: a run reaching the beginning of a
sweep for any applicable transition. -/
def Claim (c : Config A) : Prop :=
  ∃ hpos : TMPosn c.head, ∀ τ b (htr : TMTr τ), TMSrc τ c.state → TMWrite τ b →
    ∃ V, ∃ fp fa : A, ∃ hf : FirstSlot fp fa,
      RReach (eCR τ b c.head fp fa htr hpos hf.1) V ∧ MainInv c c.head b V 0

theorem tape_init (hw : MWF A) {c : Config A} (hi : (tmData A).IsInit c) (x : A) :
    c.tape x = tape0 hw x :=
  ((itape_iff hw x _).mp (hi.2.2 x)).symm

theorem claim_init (hw : MWF A) {c : Config A} (hi : (tmData A).IsInit c) : Claim c := by
  refine ⟨hi.2.1.1, fun τ b htr hsrc hwr => ?_⟩
  obtain ⟨V, p, a, hl, hR, hI⟩ := init_sweep hw
  obtain ⟨V', fp, fa, hf, hR', hI'⟩ := phase_til hw hl hR hI htr hi.1 hsrc hwr hi.2.1
  exact ⟨V', fp, fa, hf, hR', mainInv_congr hI' (tape_init hw hi)⟩

theorem claim_step (hw : MWF A) {c c' : Config A} (hc : Claim c) (hs : (tmData A).Step c c') :
    Claim c' := by
  obtain ⟨hpos, hcl⟩ := hc
  obtain ⟨τ, htr, hsrc, hread, hdst, hwr, hframe, hmove⟩ := hs
  have hm : Move τ c.head c'.head := hmove
  refine ⟨move_posn hm, fun τ₂ b₂ htr₂ hsrc₂ hwr₂ => ?_⟩
  obtain ⟨V, fp, fa, hf, hR, hI⟩ := hcl τ (c'.tape c.head) htr hsrc hwr
  obtain ⟨V', p, a, hl, hR', hI'⟩ := main_sweep hw htr hpos hread hf hR hI
  obtain ⟨V'', fp', fa', hf', hR'', hI''⟩ :=
    phase_tml hw htr hpos hread hl hR' hI' (q := c'.state) htr₂ ⟨hdst, hsrc₂⟩ hwr₂ hm
  refine ⟨V'', fp', fa', hf', hR'', mainInv_congr hI'' fun x => ?_⟩
  show c'.tape x = upd c c.head (c'.tape c.head) x
  unfold upd
  split_ifs with hx
  · rw [hx]
  · exact hframe x hx

theorem claim_reach (hw : MWF A) {c₀ c : Config A} (hi : (tmData A).IsInit c₀)
    (hr : Relation.ReflTransGen (tmData A).Step c₀ c) : Claim c := by
  induction hr with
  | refl => exact claim_init hw hi
  | tail _ hs ih => exact claim_step hw ih hs

/-- **Completeness of the reduction**: an accepting computation gives a bad path. -/
theorem comp_hard (hw : MWF A) (ha : (tmData A).AcceptsSpace) : BadPath (TA (OU A)) := by
  obtain ⟨c₀, c, hi, hr, hacc⟩ := ha
  suffices h : ∃ V, RReach (eAcc : OU A) V by
    obtain ⟨V, hV⟩ := h
    exact bad_of_acc hw rfl hV
  cases hr with
  | refl =>
    obtain ⟨V, p, a, hl, hR, -⟩ := init_sweep hw
    exact phase_tia hw hl hR hi.1 hacc
  | tail hr' hs =>
    rename_i c'
    obtain ⟨hpos, hcl⟩ := claim_reach hw hi hr'
    obtain ⟨τ, htr, hsrc, hread, hdst, hwr, -, hmove⟩ := hs
    obtain ⟨V, fp, fa, hf, hR, hI⟩ := hcl τ (c.tape c'.head) htr hsrc hwr
    obtain ⟨V', p, a, hl, hR', hI'⟩ := main_sweep hw htr hpos hread hf hR hI
    exact phase_tma hw htr hpos hread hl hR' hI' ⟨hdst, hacc⟩ hmove

end Proof
