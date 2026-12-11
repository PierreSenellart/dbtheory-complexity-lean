import Proof.GErrs

/-!
# Encoding runs of the machine

The configuration at time `t` is encoded by its header and the contents of the cells
`v < 2 ^ N`, cell `v` standing for position `v - 2 ^ (N - 1)` of every work tape.
A run whose work heads stay strictly inside this window is locally consistent, and conversely a
locally consistent sequence starting from the initial configuration is the run.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

section Run

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

/-- The offset of the window. -/
def Z (N : ℕ) : ℕ := 2 ^ (N - 1)

/-- The configuration at time `t`. -/
noncomputable def cfg (t : ℕ) : Cfg k Bool Q x := M.runFrom (M.initCfg x) t

/-- The encoding of cell `v` of a configuration. -/
def encCont (N : ℕ) (c : Cfg k Bool Q x) (v : ℕ) : Content k :=
  fun i => (c.workTapes i ((v : ℤ) - Z N), decide (c.workTapePos i = (v : ℤ) - Z N))

/-- The header of a configuration. -/
def encHdr (c : Cfg k Bool Q x) : Hdr k Q :=
  ⟨c.state, c.inputPos.val, OutView.ofList c.output, fun i => c.workTapeSymbols i⟩

/-- The encoding of the first `T + 1` configurations of the run. -/
noncomputable def runEnc (N T : ℕ) : Enc k Q :=
  ⟨T, fun t v => encCont x N (cfg M x t) v, fun t => encHdr x (cfg M x t)⟩

theorem cfg_succ (t : ℕ) : cfg M x (t + 1) = M.step (cfg M x t) := by
  unfold cfg MultiTapeTM.runFrom
  rw [Function.iterate_succ_apply']

theorem S_eq_two_Z (hN : 0 < N) : S N = 2 * Z N := by
  unfold S Z
  rw [← pow_succ']; congr 1; omega

/-- The heads stay strictly inside the window. -/
def InWin (N : ℕ) (c : Cfg k Bool Q x) : Prop :=
  ∀ i, (c.workTapePos i).natAbs + 1 ≤ Z N

theorem hstep_encHdr (c : Cfg k Bool Q x) :
    hstep M x (encHdr x c) = ((M.step c).state, (M.step c).inputPos.val,
      OutView.ofList (M.step c).output) := by
  unfold hstep encHdr
  rcases hq : c.state with _ | q
  · simp [MultiTapeTM.step_of_halt hq, hq]
  · simp only
    rw [MultiTapeTM.step_of_state hq, ← Cfg.inputSymbol_eq_inputAt]
    simp only [Action.apply_state, Action.apply_inputPos, Action.apply_output,
      val_moveInputPos_eq_moveInputPosNat, OutView.ofList_append_toList]

theorem flag_iff (pos : ℤ) (Zn v Sn : ℕ) (d : SignType) (hS : Sn = 2 * Zn) (hv : v < Sn)
    (hi : pos.natAbs + 1 ≤ Zn) :
    (pos + (d : ℤ) = (v : ℤ) - Zn) ↔ ((d = 0 ∧ pos = (v : ℤ) - Zn) ∨
      (d = 1 ∧ v ≠ 0 ∧ pos = ((v - 1 : ℕ) : ℤ) - Zn) ∨
      (d = -1 ∧ v + 1 ≠ Sn ∧ pos = ((v + 1 : ℕ) : ℤ) - Zn)) := by
  rcases d with _ | _ | _ <;> simp [SignType.cast] <;> omega

theorem exL_iff (c : Cfg k Bool Q x) (v : ℕ) (i : Fin k) :
    (∃ l, (if v = 0 then none else some (encCont x N c (v - 1))) = some l ∧ (l i).2 = true) ↔
      v ≠ 0 ∧ c.workTapePos i = ((v - 1 : ℕ) : ℤ) - Z N := by
  split_ifs with h <;> simp [encCont, h]

theorem exR_iff (c : Cfg k Bool Q x) (v : ℕ) (i : Fin k) :
    (∃ r, (if v + 1 = S N then none else some (encCont x N c (v + 1))) = some r ∧
      (r i).2 = true) ↔ v + 1 ≠ S N ∧ c.workTapePos i = ((v + 1 : ℕ) : ℤ) - Z N := by
  split_ifs with h <;> simp [encCont, h]

theorem upd_encCont (hN : 0 < N) (c : Cfg k Bool Q x) (hc : InWin x N c) {v : ℕ} (hv : v < S N) :
    upd M x (encHdr x c) (if v = 0 then none else some (encCont x N c (v - 1)))
      (encCont x N c v) (if v + 1 = S N then none else some (encCont x N c (v + 1))) =
      encCont x N (M.step c) v := by
  have hSZ := S_eq_two_Z hN
  have hL := exL_iff (N := N) x c v
  have hR := exR_iff (N := N) x c v
  unfold upd
  rcases hq : c.state with _ | q
  · simp [encHdr, hq, MultiTapeTM.step_of_halt hq]
  · simp only [encHdr, hq]
    rw [MultiTapeTM.step_of_state hq, ← Cfg.inputSymbol_eq_inputAt]
    funext i
    set a := M.tr q c.inputSymbol c.workTapeSymbols
    have hw := Action.apply_workTapes_eq_ite a c i ((v : ℤ) - Z N)
    refine Prod.ext ?_ ?_
    · simp only [encCont, Cfg.workTapeSymbols, decide_eq_true_eq]
      rw [hw]
      by_cases hpos : c.workTapePos i = (v : ℤ) - Z N
      · simp [hpos]
      · simp [hpos, Ne.symm hpos]
    · simp only [encCont, Action.apply_workTapePos]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [hL i, hR i]
      exact (flag_iff _ (Z N) v (S N) _ hSZ hv (hc i)).symm

theorem Hdr.ext' {h h' : Hdr k Q} (hs : h.state = h'.state) (hip : h.ip = h'.ip)
    (hout : h.out = h'.out) (hr : ∀ i, h.reads i = h'.reads i) : h = h' := by
  obtain ⟨s, ip, o, r⟩ := h
  obtain ⟨s', ip', o', r'⟩ := h'
  simp only at hs hip hout hr
  subst hs hip hout
  rw [show r = r' from funext hr]

/-- **The run is locally consistent.** -/
theorem runEnc_LC (hN : 0 < N) (T : ℕ) (hwin : ∀ t ≤ T, InWin x N (cfg M x t)) :
    LC1 N (runEnc M x N T) ∧ LC2 M x (runEnc M x N T) ∧ LC3 M x N (runEnc M x N T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht v hv i hflag
    simp only [runEnc, encCont, encHdr, decide_eq_true_eq] at hflag ⊢
    simp only [Cfg.workTapeSymbols, hflag]
  · intro t ht
    simp only [runEnc]
    rw [hstep_encHdr, cfg_succ]
    rfl
  · intro t ht v hv
    have ht' : t < T := ht
    simp only [runEnc, Lof, Rof]
    rw [upd_encCont M x hN _ (hwin t (by omega)) hv, cfg_succ]

/-- **A locally consistent sequence from the initial configuration is the run.** -/
theorem LC_eq_run (hN : 0 < N) (E : Enc k Q) (h1 : LC1 N E) (h2 : LC2 M x E) (h3 : LC3 M x N E)
    (hwin : ∀ t ≤ E.T, InWin x N (cfg M x t))
    (hc0 : ∀ v < S N, E.cont 0 v = encCont x N (cfg M x 0) v)
    (hh0 : E.hdr 0 = encHdr x (cfg M x 0)) :
    ∀ t ≤ E.T, (∀ v < S N, E.cont t v = encCont x N (cfg M x t) v) ∧
      E.hdr t = encHdr x (cfg M x t) := by
  have hSZ := S_eq_two_Z hN
  intro t
  induction t with
  | zero => intro _; exact ⟨hc0, hh0⟩
  | succ t ih =>
    intro ht
    obtain ⟨ihc, ihh⟩ := ih (by omega)
    have hcont : ∀ v < S N, E.cont (t + 1) v = encCont x N (cfg M x (t + 1)) v := by
      intro v hv
      rw [h3 t (by omega) v hv, ihh, ihc v hv]
      have hL : Lof E t v = if v = 0 then none else some (encCont x N (cfg M x t) (v - 1)) := by
        unfold Lof; split_ifs with h
        · rfl
        · rw [ihc (v - 1) (by omega)]
      have hR : Rof N E t v =
          if v + 1 = S N then none else some (encCont x N (cfg M x t) (v + 1)) := by
        unfold Rof; split_ifs with h
        · rfl
        · rw [ihc (v + 1) (by omega)]
      rw [hL, hR, upd_encCont M x hN _ (hwin t (by omega)) hv, cfg_succ]
    refine ⟨hcont, ?_⟩
    have hsio := h2 t (by omega)
    rw [ihh, hstep_encHdr, ← cfg_succ] at hsio
    simp only [Prod.mk.injEq] at hsio
    obtain ⟨hs, hip, hout⟩ := hsio
    refine Hdr.ext' hs hip hout (fun i => ?_)
    -- the cell under head `i`
    have hw := hwin (t + 1) ht i
    set pos := (cfg M x (t + 1)).workTapePos i
    have hv : (pos + Z N).toNat < S N := by omega
    have hcv := hcont _ hv
    have hflag : (E.cont (t + 1) (pos + Z N).toNat i).2 = true := by
      rw [hcv]; simp only [encCont, decide_eq_true_eq]; omega
    rw [h1 (t + 1) ht _ hv i hflag, hcv]
    simp only [encCont, encHdr, Cfg.workTapeSymbols]
    congr 1
    omega

theorem encCont_init (v : ℕ) :
    encCont x N (cfg M x 0) v = if v = Z N then blank1 else blank0 := by
  funext i
  simp only [encCont, cfg, MultiTapeTM.runFrom, Function.iterate_zero, id,
    MultiTapeNTM.initCfg, Cfg.init]
  split_ifs with h
  · subst h; simp [blank1]
  · simp only [blank0, Prod.mk.injEq, true_and, decide_eq_false_iff_not]
    apply decide_eq_false
    omega

theorem encHdr_init : encHdr x (cfg M x 0) = h0 M := by
  simp only [encHdr, cfg, MultiTapeTM.runFrom, Function.iterate_zero, id,
    MultiTapeNTM.initCfg, Cfg.init, h0, OutView.ofList_nil]
  congr

end Run

end PartB
