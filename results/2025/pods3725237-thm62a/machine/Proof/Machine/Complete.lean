import Proof.Machine.Rows

/-!
# A valid table is the table of an accepting run
-/

namespace Proof

namespace TM

open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {w : List Bool} [Fintype State] [DecidableEq State]

theorem cellAt_exists_of_valid {tm : MultiTapeTM k Bool State} {m : ℕ}
    {B : List (List (Letter k State))} (hV : (sys tm w m).Valid B) {t a : ℕ} (ht : t < B.length)
    (ha : a < 2 ^ m) : ∃ y, (sys tm w m).cellAt B t a = some y := by
  have hl : (B[t]).length = 2 ^ m := hV.length_eq _ (List.getElem_mem ht)
  exact ⟨_, ((sys tm w m).cellAt_eq_some).2 ⟨ht, lt_of_lt_of_eq ha hl.symm, rfl⟩⟩

theorem cellAt_row {tm : MultiTapeTM k Bool State} {m : ℕ} {B : List (List (Letter k State))}
    {t : ℕ} (ht : t < B.length) {off W : ℕ} {cfg : Cfg k Bool State w}
    (hrow : B[t] = rowOf off W cfg) {a : ℕ} (ha : a < W) :
    (sys tm w m).cellAt B t a = some (letterOf off W cfg a) := by
  have hl : a < (B[t]).length := by rw [hrow]; simpa [rowOf] using ha
  refine ((sys tm w m).cellAt_eq_some).2 ⟨ht, hl, ?_⟩
  show (B[t])[a]'hl = _
  simp only [hrow, rowOf, List.getElem_map, List.getElem_range]

/-- The global information of a row, from the validity of its letters. -/
theorem glob_of_valid {tm : MultiTapeTM k Bool State} {m off W : ℕ} (hWd : 2 ^ m = W)
    (hW : W = 2 * off)
    (hn : w.length + 3 ≤ off) {B : List (List (Letter k State))}
    (hV : (sys tm w m).Valid B) {t : ℕ} (ht : t < B.length) (cfg : Cfg k Bool State w)
    (hR : InRange off W cfg)
    (hc : ∀ a y, (sys tm w m).cellAt B t a = some y → y.c = contOf off cfg a)
    (hst : ∀ a y, (sys tm w m).cellAt B t a = some y →
      y.g.st = cfg.state ∧ y.g.out = OutView.ofList cfg.output) :
    ∀ a y, (sys tm w m).cellAt B t a = some y → y.g = globOf cfg := by
  subst hWd
  intro a y hy
  obtain ⟨h1, h2⟩ := hst a y hy
  have hp := cfg.inputPos.isLt
  cases hyg : y.g with
  | mk st out rd ird =>
  rw [hyg] at h1 h2
  simp only [globOf, Glob.mk.injEq]
  refine ⟨h1, h2, ?_, ?_⟩
  · funext i
    have hRi := hR i
    set a' := (cfg.workTapePos i + off + 1).toNat with ha'
    obtain ⟨y', hy'⟩ := cellAt_exists_of_valid hV ht (a := a') (by omega)
    have hval : ValidL y' := mem_cellList_iff.1 (hV.mem_cells _ (List.getElem_mem ht) _
      (by obtain ⟨_, _, he⟩ := ((sys tm w m).cellAt_eq_some).1 hy'; rw [← he]; exact List.getElem_mem _))
    have hc' := hc a' y' hy'
    have hhead : (y'.c.work i).2 = true := by
      rw [hc']; simp only [contOf, decide_eq_true_eq]; omega
    have := hval.1 i hhead
    rw [hc'] at this
    have hg := glob_eq hV a a' y y' hy hy'
    rw [hyg] at hg
    rw [show rd = y'.g.rd by rw [← hg], ← this]
    simp only [contOf, Cfg.workTapeSymbols]
    congr 1; omega
  · set a' := cfg.inputPos.val + off with ha'
    obtain ⟨y', hy'⟩ := cellAt_exists_of_valid hV ht (a := a') (by omega)
    have hval : ValidL y' := mem_cellList_iff.1 (hV.mem_cells _ (List.getElem_mem ht) _
      (by obtain ⟨_, _, he⟩ := ((sys tm w m).cellAt_eq_some).1 hy'; rw [← he]; exact List.getElem_mem _))
    have hc' := hc a' y' hy'
    have hhead : y'.c.inHd = true := by
      rw [hc']; simp [contOf, ha']
    have := hval.2 hhead
    rw [hc'] at this
    have hg := glob_eq hV a a' y y' hy hy'
    rw [hyg] at hg
    rw [show ird = y'.g.ird by rw [← hg], ← this]
    simp only [contOf]
    rw [inSymAddr_of_le (by omega), show a' - off = cfg.inputPos.val by omega]
    exact inputSymbol_read cfg

theorem initSets_getD {tm : MultiTapeTM k Bool State} {m p : ℕ} (hp : p < w.length + 2) :
    (sys tm w m).initSets.getD p [] =
      (cellList : List (Letter k State)).filter fun x => decide (x.g = g0 tm w ∧ x.c = initCont w p) := by
  simp [sys, List.getD_eq_getElem?_getD, hp]

theorem row_zero {tm : MultiTapeTM k Bool State} {m off W : ℕ} (hWd : 2 ^ m = W)
    (hoff : 2 ^ (m - 1) = off) {B : List (List (Letter k State))}
    (hV : (sys tm w m).Valid B) (h0 : 0 < B.length) :
    B[0] = rowOf off W (tm.initCfg w) := by
  rw [← hWd]
  apply row_eq_of hV h0 off
  intro a x hx
  have hi := hV.init a x hx
  have ha0 : (sys tm w m).a0 = off := hoff
  have hlen : (sys tm w m).initSets.length = w.length + 2 := by simp [sys]
  rw [ha0, hlen] at hi
  rw [contOf_init, globOf_init]
  split_ifs with h
  · have h1 := hi.1 h.1 h.2
    rw [initSets_getD (by omega)] at h1
    have h2 := (List.mem_filter (as := (cellList : List (Letter k State))) (x := (x : Letter k State))).1 h1
    simp only [decide_eq_true_eq] at h2
    exact ⟨h2.2.2, h2.2.1⟩
  · have := hi.2 h
    simp only [sys, decide_eq_true_eq] at this
    exact ⟨this.2, this.1⟩

theorem row_succ {tm : MultiTapeTM k Bool State} {m off W : ℕ} (hWd : 2 ^ m = W)
    (hW : W = 2 * off) (hn : w.length + 3 ≤ off) {B : List (List (Letter k State))}
    (hV : (sys tm w m).Valid B) {t : ℕ} (ht : t + 1 < B.length) (cfg : Cfg k Bool State w)
    (hrow : B[t] = rowOf off W cfg) (hR : InRange off W cfg) :
    B[t + 1] = rowOf off W (tm.step cfg) ∧ InRange off W (tm.step cfg) := by
  have hx : ∀ a, a < W → (sys tm w m).cellAt B t a = some (letterOf off W cfg a) :=
    fun a ha => cellAt_row (by omega) hrow ha
  have hbad : ∀ a y, (sys tm w m).cellAt B (t + 1) a = some y → ¬ BadP tm (letterOf off W cfg a) y := by
    intro a y hy
    have ha : a < W := by
      obtain ⟨_, hlt, -⟩ := ((sys tm w m).cellAt_eq_some).1 hy
      have hl := hV.length_eq _ (List.getElem_mem ht)
      rw [← hWd]; exact lt_of_lt_of_eq hlt hl
    have := hV.bad t a _ y (hx a ha) hy
    simp only [sys, decide_eq_false_iff_not] at this
    exact this
  have hlt : ∀ a y, (sys tm w m).cellAt B (t + 1) a = some y → a < W := by
    intro a y hy
    obtain ⟨_, hlt, -⟩ := ((sys tm w m).cellAt_eq_some).1 hy
    have hl := hV.length_eq _ (List.getElem_mem ht)
    rw [← hWd]; exact lt_of_lt_of_eq hlt hl
  rcases hq : cfg.state with _ | q
  · -- a halted configuration
    rw [step_of_halt hq]
    have hc : ∀ a y, (sys tm w m).cellAt B (t + 1) a = some y →
        y.c = contOf off cfg a ∧ y.g.st = cfg.state ∧ y.g.out = OutView.ofList cfg.output := by
      intro a y hy
      have hb := hbad a y hy
      simp only [BadP, letterOf, globOf, hq, not_or, not_not] at hb
      exact ⟨hb.2.2, by rw [hb.1, hq], hb.2.1⟩
    have hg := glob_of_valid hWd hW hn hV ht cfg hR (fun a y hy => (hc a y hy).1)
      (fun a y hy => (hc a y hy).2)
    refine ⟨?_, hR⟩
    rw [← hWd] at hrow ⊢
    exact row_eq_of hV ht off cfg fun a y hy => ⟨(hc a y hy).1, hg a y hy⟩
  · -- a running configuration
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact
    have hc : ∀ a y, (sys tm w m).cellAt B (t + 1) a = some y →
        y.c = contOf off (tm.step cfg) a ∧ y.g.st = (tm.step cfg).state ∧
          y.g.out = OutView.ofList (tm.step cfg).output := by
      intro a y hy
      have hb := hbad a y hy
      have ha := hlt a y hy
      simp only [BadP, letterOf, globOf, hq, not_or, not_not] at hb
      obtain ⟨h1, h2, h3, -⟩ := hb
      have hs := globOf_step tm cfg hq
      simp only [globOf] at hs
      refine ⟨?_, by rw [h1, hs.1], by rw [h2, hs.2]⟩
      rw [h3, contOf_step tm hW hn cfg hq hR ha]
      rfl
    -- the heads stay in the row
    have hR' : InRange off W (tm.step cfg) := by
      intro i
      have hRi := hR i
      rw [step_workTapePos_of_state hq i]
      set a := (cfg.workTapePos i + off + 1).toNat with ha
      have haW : a < W := by omega
      obtain ⟨y, hy⟩ := cellAt_exists_of_valid hV ht (a := a) (by omega)
      have hb := hbad a y hy
      simp only [BadP, letterOf, globOf, hq, not_or] at hb
      have hoff := hb.2.2.2
      simp only [OffEdge, contOf, not_or, not_and, not_exists] at hoff
      have hhd : decide (cfg.workTapePos i = (a : ℤ) - off - 1) = true := by
        simp only [decide_eq_true_eq]; omega
      rcases signType_cast_cases (act.workTapes i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [← hact, h2]
      · constructor
        · by_contra hc0
          have ha0 : a = 0 := by omega
          exact (hoff.1 (by simp [ha0])).1 i hhd h1
        · omega
      · constructor <;> omega
      · constructor
        · omega
        · by_contra hc0
          have ha0 : ¬ a + 1 < W := by omega
          exact (hoff.2 (by simp [ha0])).1 i hhd h1
    have hg := glob_of_valid hWd hW hn hV ht (tm.step cfg) hR' (fun a y hy => (hc a y hy).1)
      (fun a y hy => (hc a y hy).2)
    refine ⟨?_, hR'⟩
    rw [← hWd]
    exact row_eq_of hV ht off _ fun a y hy => ⟨(hc a y hy).1, hg a y hy⟩

end TM

end Proof
