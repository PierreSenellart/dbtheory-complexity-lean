import Proof.SemComplete

/-!
# Semantics of the built instance: soundness

The candidate least model `M0 = Dfacts ∪ goodSet` is closed under the rule (`sound`).
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Sound

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)
variable (hN : ∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c')
include hN

theorem tab_mem {P : PredT} {l : List ℕ} (h : (⟨pN m0 N P, l⟩ : GAtom) ∈ M0 M m0 gOK N)
    (hP : P ≠ .W) : (⟨pN m0 N P, l⟩ : GAtom) ∈ Dfacts M m0 gOK N :=
  fact_of_mem_M0 M m0 gOK N hN h (by simpa [pN_inj m0 N hN] using hP)

theorem wmem {mo q h : ℕ} {cl : A → ℕ} (hm : wAtom m0 N mo q h cl ∈ M0 M m0 gOK N)
    (m : Mode) (q' h' : A) (t : A → A) (e1 : mo = cM m0 N m) (e2 : q = cE m0 N q')
    (e3 : h = cE m0 N h') (e4 : ∀ p, cl p = cE m0 N (t p)) : goodT M m0 m q' h' t := by
  have : wAtom m0 N mo q h cl = gAtom m0 N (m, q', h', t) := by
    rw [e1, e2, e3, show cl = fun p => cE m0 N (t p) from funext e4]; rfl
  rw [this] at hm
  exact good_of_mem_M0 M m0 gOK N hN hm

theorem sound (hlin : IsLinOrd M.Le) (hsp : M.BlocksSplit) :
    Closed (inst M m0 gOK N) (atomOf m0 N .hU (zc m0)) (M0 M m0 gOK N) := by
  intro σ hl
  rw [subst_hU]
  obtain ⟨-, hB⟩ := (lhsHolds_iff M m0 gOK N).mp hl
  obtain ⟨hS, hWi, hCase, hKF, hEq, hRd, hNx, hSVq, hSVh, hSVc, hAIx, hStOK, hMBx, hA2x,
    hAIi, hMBi, hA2i, hMIi, hUQi, hUHi, hUCi⟩ := hB
  unfold hdAtom
  generalize vz m0 N σ .uM = xuM at *
  generalize vz m0 N σ .uQ = xuQ at *
  generalize vz m0 N σ .uH = xuH at *
  generalize vz m0 N σ .sM = xsM at *
  generalize vz m0 N σ .sQ = xsQ at *
  generalize vz m0 N σ .sH = xsH at *
  generalize vz m0 N σ .kK = xK at *
  generalize vz m0 N σ .gX = xgX at *
  generalize vz m0 N σ .gU = xgU at *
  generalize vz m0 N σ .Sr = xSr at *
  generalize vz m0 N σ .Sw = xSw at *
  generalize vz m0 N σ .Qd = xQd at *
  generalize vz m0 N σ .Hd = xHd at *
  generalize vz m0 N σ .T = xT at *
  generalize vz m0 N σ .bX = xbX at *
  generalize v1 m0 N σ .uC = fuC at *
  generalize v1 m0 N σ .sC = fsC at *
  generalize v1 m0 N σ .E = fE at *
  generalize v1 m0 N σ .Nx = fNx at *
  generalize v3 m0 N σ .wM = fwM at *
  generalize v3 m0 N σ .wQ = fwQ at *
  generalize v3 m0 N σ .wH = fwH at *
  generalize v3 m0 N σ .ai = fai at *
  generalize v3 m0 N σ .bm = fbm at *
  generalize v3 m0 N σ .fi = ffi at *
  generalize v3 m0 N σ .Hi = fHi at *
  generalize v4 N σ .wC = fwC at *
  -- the case, the head state, the mode
  obtain ⟨k, mu, q, rfl, rfl, rfl, hrow⟩ :=
    (mem_Dfacts_caseT M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hCase (by decide))
  obtain ⟨k', sm, bg, bu, hk', rfl, rfl, rfl, hkrow⟩ :=
    (mem_Dfacts_kf M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hKF (by decide))
  rw [cK_inj m0 N hN] at hk'
  subst hk'
  -- the head position
  obtain ⟨h, -, rfl, -, -⟩ := (mem_Dfacts_eq M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hEq m0) (by decide))
  have hE : fE = fun p => cB m0 N (decide (h = p)) := by
    funext p
    obtain ⟨a, b, ha, hb, he⟩ := (mem_Dfacts_eq M m0 gOK N hN).mp
      (tab_mem M m0 gOK N hN (hEq p) (by decide))
    rw [cE_inj m0 N hN] at ha hb
    subst ha hb
    exact he
  subst hE
  -- the tape
  have htape : ∀ p, ∃ x, fuC p = cE m0 N x := fun p => by
    obtain ⟨_, _, _, b, _, _, _, hb, _⟩ := (mem_Dfacts_upd M m0 gOK N hN).mp
      (tab_mem M m0 gOK N hN (hRd p) (by decide))
    exact ⟨b, hb⟩
  choose t ht using htape
  have e := funext ht
  subst e
  -- the symbol read
  have hSr : xSr = cE m0 N (t h) := by
    obtain ⟨bf, be, a, b, hbf, hbe, ha, hb, hz⟩ := (mem_Dfacts_upd M m0 gOK N hN).mp
      (tab_mem M m0 gOK N hN (hRd h) (by decide))
    rw [cB_inj m0 N hN] at hbf hbe
    simp only [decide_true] at hbe
    subst hbf hbe
    rw [cE_inj m0 N hN] at hb
    simp only [if_true] at hz
    rw [hz, hb]
  subst hSr
  -- the symbol written and the next tape
  obtain ⟨_, _, _, sw, -, -, -, rfl, -⟩ := (mem_Dfacts_upd M m0 gOK N hN).mp
    (tab_mem M m0 gOK N hN (hNx m0) (by decide))
  have hNx' : fNx = fun p => cE m0 N (if h = p then sw else t p) := by
    funext p
    obtain ⟨bf, be, a, b, hbf, hbe, ha, hb, hz⟩ := (mem_Dfacts_upd M m0 gOK N hN).mp
      (tab_mem M m0 gOK N hN (hNx p) (by decide))
    rw [cB_inj m0 N hN] at hbf hbe
    rw [cE_inj m0 N hN] at ha hb
    subst hbf hbe ha hb
    rw [hz]
    by_cases hp : h = p <;> simp [hp]
  subst hNx'
  -- the components of the chosen successor
  obtain ⟨k1, a1, qd, sq, hk1, -, rfl, rfl, hsvq⟩ := (mem_Dfacts_sv M m0 gOK N hN).mp
    (tab_mem M m0 gOK N hN hSVq (by decide))
  rw [cK_inj m0 N hN] at hk1
  subst hk1
  obtain ⟨k2, a2, hd, sh, hk2, -, rfl, rfl, hsvh⟩ := (mem_Dfacts_sv M m0 gOK N hN).mp
    (tab_mem M m0 gOK N hN hSVh (by decide))
  rw [cK_inj m0 N hN] at hk2
  subst hk2
  have hsc : ∀ p, ∃ w, fsC p = cE m0 N w ∧ svRow M m0 .c k p (if h = p then sw else t p) w :=
    fun p => by
      obtain ⟨k3, a3, b3, w, hk3, ha3, hb3, hw, hr⟩ := (mem_Dfacts_sv M m0 gOK N hN).mp
        (tab_mem M m0 gOK N hN (hSVc p) (by decide))
      rw [cK_inj m0 N hN] at hk3
      rw [cE_inj m0 N hN] at ha3 hb3
      subst hk3 ha3 hb3
      exact ⟨w, hw, hr⟩
  choose sc hsc1 hsvc using hsc
  have e := funext hsc1
  subst e
  -- the chosen transition
  obtain ⟨bg1, bb1, τ, y1, w1, hbg1, rfl, hy1, hw1, hbb1, hai⟩ :=
    (mem_Dfacts_ai M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hAIx (by decide))
  rw [cB_inj m0 N hN] at hbg1 hbb1
  rw [cE_inj m0 N hN] at hy1 hw1
  subst hbg1 hbb1 hy1 hw1
  obtain ⟨bg2, τ2, qd2, sw2, hbg2, hτ2, hqd2, hsw2, hst⟩ :=
    (mem_Dfacts_stok M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hStOK (by decide))
  rw [cB_inj m0 N hN] at hbg2
  rw [cE_inj m0 N hN] at hτ2 hqd2 hsw2
  subst hbg2 hτ2 hqd2 hsw2
  obtain ⟨τ3, h3, hd3, bx, hτ3, hh3, hhd3, rfl, hmb⟩ :=
    (mem_Dfacts_mb M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hMBx (by decide))
  rw [cE_inj m0 N hN] at hτ3 hh3 hhd3
  subst hτ3 hh3 hhd3
  obtain ⟨x4, y4, hx4, hy4, hz4⟩ :=
    (mem_Dfacts_a2 M m0 gOK N hN).mp (tab_mem M m0 gOK N hN hA2x (by decide))
  rw [cB_inj m0 N hN] at hx4 hy4 hz4
  subst hx4 hy4
  -- the result
  show gAtom m0 N (mu, q, h, t) ∈ M0 M m0 gOK N
  refine Finset.mem_union.mpr (Or.inr ((mem_goodSet M m0 N hN).mpr ?_))
  show goodT M m0 mu q h t
  have hwin : bg = true → Ok3 M τ qd sw ∧ M.Src τ q ∧ M.Read τ (t h) ∧ Move M τ h hd := by
    intro hg
    subst hg
    have hbx : bx = true := by simpa using hz4
    subst hbx
    exact ⟨hst rfl, (hai.mp rfl).2.1, (hai.mp rfl).2.2, hmb⟩
  -- the successor chosen in the existential and universal cases
  have hstep : bg = true → (k = .exi ∨ k = .uni) → M.Step ⟨q, h, t⟩ ⟨sq, sh, sc⟩ := by
    intro hg hk
    obtain ⟨hok, hsrc, hrd, hmv⟩ := hwin hg
    have e1 : sq = qd := by rcases hk with rfl | rfl <;> exact hsvq
    have e2 : sh = hd := by rcases hk with rfl | rfl <;> exact hsvh
    have e3 : ∀ p, sc p = if h = p then sw else t p := fun p => by
      rcases hk with rfl | rfl <;> exact hsvc p
    subst e1 e2
    refine ⟨τ, hok.1, hsrc, hrd, hok.2.1, by simpa [e3] using hok.2.2, fun p hp => ?_, hmv⟩
    simp [e3, Ne.symm hp]
  have hS' : M.AltWin true ⟨sq, sh, sc⟩ ∨ sm ≠ .cfg := by
    by_cases hsm : sm = .cfg
    · subst hsm
      exact Or.inl (wmem M m0 gOK N hN hS .cfg sq sh sc rfl rfl rfl (fun _ => rfl))
    · exact Or.inr hsm
  have hnot1 : M.Blk 0 q → ¬M.Blk 1 q := fun h0 h1 => by
    obtain ⟨j, -, -, hu⟩ := hsp q
    have := hu 0 h0
    have := hu 1 h1
    omega
  cases k <;> cases mu <;> simp only [caseRow] at hrow
  · exact .acc hrow
  · obtain ⟨rfl, rfl, rfl⟩ := hkrow
    have hw := hS'.resolve_right (by simp)
    exact .ex (fun hu => hnot1 hrow ((ATMData.isUniv_true_iff_blk_one hsp _).mp hu))
      (hstep rfl (Or.inl rfl)) hw
  · obtain ⟨rfl, rfl, rfl⟩ := hkrow
    refine .all ((ATMData.isUniv_true_iff_blk_one hsp _).mpr hrow)
      ⟨_, hstep rfl (Or.inr rfl)⟩ fun c' hc' => ?_
    obtain ⟨τ', htr, hsrc, hrd, hdst, hwr, hsame, hmv⟩ := hc'
    have hok : Ok3 M τ' c'.state (c'.tape h) := ⟨htr, hdst, hwr⟩
    obtain ⟨bg5, ba, x5, y5, w5, e1, e2, e3, e4, e5, hrow5⟩ :=
      (mem_Dfacts_ai M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hAIi _ _ _ hok) (by decide))
    rw [cB_inj m0 N hN] at e1
    rw [cE_inj m0 N hN] at e2 e3 e4
    subst e1 e2 e3 e4
    have hba : ba = true := hrow5.mpr ⟨rfl, hsrc, hrd⟩
    subst hba
    obtain ⟨x6, y6, w6, bb, e6, e7, e8, e9, hrow6⟩ :=
      (mem_Dfacts_mb M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hMBi _ _ _ hok) (by decide))
    rw [cE_inj m0 N hN] at e6 e7
    subst e6 e7
    have hbb : bb = true := by
      cases bb
      · exact absurd ⟨_, hmv⟩ hrow6
      · rfl
    subst hbb
    have hw6 : w6 = c'.head := move_unique M hlin hrow6 hmv
    subst hw6
    obtain ⟨ba', bb', f1, f2, f3⟩ :=
      (mem_Dfacts_a2 M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hA2i _ _ _ hok) (by decide))
    rw [e5, cB_inj m0 N hN] at f1
    rw [e9, cB_inj m0 N hN] at f2
    subst f1 f2
    obtain ⟨bf7, mm, g1', g2', hrow7⟩ :=
      (mem_Dfacts_mi M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hMIi _ _ _ hok) (by decide))
    rw [f3, cB_inj m0 N hN] at g1'
    subst g1'
    have hmm : mm = .cfg := by simpa using hrow7
    subst hmm
    obtain ⟨bf8, be8, a8, b8, h81, h82, h83, h84, h85⟩ :=
      (mem_Dfacts_upd M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hUQi _ _ _ hok) (by decide))
    rw [f3, cB_inj m0 N hN] at h81
    rw [cB_inj m0 N hN] at h82
    rw [cE_inj m0 N hN] at h83 h84
    subst h81 h82 h83 h84
    obtain ⟨bf9, be9, a9, b9, h91, h92, h93, h94, h95⟩ :=
      (mem_Dfacts_upd M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hUHi _ _ _ hok) (by decide))
    rw [f3, cB_inj m0 N hN] at h91
    rw [cB_inj m0 N hN] at h92
    rw [e8, cE_inj m0 N hN] at h93 h94
    subst h91 h92 h93 h94
    have hC : ∀ p, fwC τ' c'.state (c'.tape h) p = cE m0 N (c'.tape p) := fun p => by
      obtain ⟨bf, be, a, b, i1, i2, i3, i4, i5⟩ :=
        (mem_Dfacts_upd M m0 gOK N hN).mp (tab_mem M m0 gOK N hN (hUCi _ _ _ hok p) (by decide))
      rw [f3, cB_inj m0 N hN] at i1
      rw [cB_inj m0 N hN] at i2
      rw [cE_inj m0 N hN] at i3 i4
      subst i1 i2 i3 i4
      rw [i5]
      by_cases hp : h = p
      · subst hp; simp
      · simp [hp, hsame p (Ne.symm hp)]
    have := wmem M m0 gOK N hN (hWi _ _ _ hok) .cfg c'.state c'.head c'.tape g2' (by simpa using h85)
      (by simpa using h95) hC
    exact this
  · obtain ⟨rfl, rfl, rfl⟩ := hkrow
    have hw := hS'.resolve_right (by simp)
    exact ⟨⟨sq, sh, sc⟩, ⟨hsvq, hsvh, fun p => hsvc p⟩, hw⟩
  · trivial
  · trivial
end Sound

end Proof
