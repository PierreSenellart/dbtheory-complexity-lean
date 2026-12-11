import Proof.Machine.Step

/-!
# Rows of configurations
-/

namespace Proof

namespace TM

open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {w : List Bool}

theorem runFrom_succ' (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State w) (t : ℕ) :
    tm.runFrom cfg (t + 1) = tm.step (tm.runFrom cfg t) := by
  simp [runFrom, Function.iterate_succ_apply']

theorem globOf_step (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State w) {q : State}
    (hq : cfg.state = some q) :
    (globOf (tm.step cfg)).st = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state ∧
    (globOf (tm.step cfg)).out =
      (globOf cfg).out.push (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output := by
  rw [step_of_state hq]
  simp [globOf, Action.apply, OutView.ofList_append_toList]

theorem validL_letterOf (off W : ℕ) (cfg : Cfg k Bool State w) (a : ℕ) :
    ValidL (letterOf off W cfg a) := by
  refine ⟨?_, ?_⟩
  · intro i h
    simp only [letterOf, contOf, globOf, decide_eq_true_eq] at h ⊢
    rw [← h]; rfl
  · intro h
    simp only [letterOf, contOf, globOf, decide_eq_true_eq] at h ⊢
    rw [inSymAddr_of_le (by omega), show a - off = cfg.inputPos.val by omega]
    exact inputSymbol_read cfg

theorem mem_cellList_iff [Fintype State] [DecidableEq State] {x : Letter k State} :
    x ∈ (cellList : List (Letter k State)) ↔ ValidL x := by
  simp [cellList]

/-- The initial cells. -/
theorem contOf_init (tm : MultiTapeTM k Bool State) (off a : ℕ) :
    contOf off (tm.initCfg w) a =
      if off ≤ a ∧ a < off + (w.length + 2) then initCont w (a - off) else blankCont := by
  have hpos : (tm.initCfg w).workTapePos = fun _ => 0 := rfl
  have htape : (tm.initCfg w).workTapes = fun _ _ => none := rfl
  have hin : (tm.initCfg w).inputPos.val = 1 := by simp [MultiTapeNTM.initCfg, Cfg.init]
  unfold contOf
  rw [hpos, htape, hin]
  split_ifs with h
  · simp only [initCont, Cont.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext i; simp only [Prod.mk.injEq, true_and]
      apply decide_eq_decide.2; omega
    · rw [inSymAddr_of_le h.1]
    · apply decide_eq_decide.2; omega
  · simp only [blankCont, Cont.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext i; simp only [Prod.mk.injEq, true_and]
      simp only [decide_eq_false_iff_not]; omega
    · unfold inSymAddr insymAt
      split_ifs <;> first | rfl | omega
    · simp only [decide_eq_false_iff_not]; omega

theorem globOf_init (tm : MultiTapeTM k Bool State) : globOf (tm.initCfg w) = g0 tm w := by
  simp only [globOf, g0, MultiTapeNTM.initCfg, Cfg.init, Glob.mk.injEq, true_and]
  refine ⟨rfl, rfl, ?_⟩
  unfold Cfg.inputSymbol
  rcases w with _ | ⟨b, w⟩
  · simp
  · simp

/-- The row of a table is the row of a configuration, given the contents of its cells and their
common global information. -/
theorem row_eq_of [Fintype State] [DecidableEq State] {tm : MultiTapeTM k Bool State} {m : ℕ}
    {B : List (List (Letter k State))} (hV : (sys tm w m).Valid B) {t : ℕ} (ht : t < B.length)
    (off : ℕ) (cfg : Cfg k Bool State w)
    (hc : ∀ a x, (sys tm w m).cellAt B t a = some x → x.c = contOf off cfg a ∧ x.g = globOf cfg) :
    B[t] = rowOf off (2 ^ m) cfg := by
  have hl : B[t].length = 2 ^ m := hV.length_eq _ (List.getElem_mem ht)
  have hcell : ∀ a (ha : a < 2 ^ m), (sys tm w m).cellAt B t a =
      some (B[t][a]'(lt_of_lt_of_eq ha hl.symm)) :=
    fun a ha => ((sys tm w m).cellAt_eq_some).2 ⟨ht, lt_of_lt_of_eq ha hl.symm, rfl⟩
  apply List.ext_getElem (by simp [rowOf, hl])
  intro a h1 h2
  have ha : a < 2 ^ m := by omega
  simp only [rowOf, List.getElem_map, List.getElem_range]
  obtain ⟨hcc, hcg⟩ := hc a _ (hcell a ha)
  cases hx : B[t][a] with
  | mk g l c r =>
  rw [hx] at hcc hcg
  simp only at hcc hcg
  simp only [letterOf, Letter.mk.injEq]
  refine ⟨hcg, ?_, hcc, ?_⟩
  · split_ifs with h0
    · subst h0
      have := hV.first t _ (hcell 0 ha)
      simp only [sys, decide_eq_true_eq] at this
      rw [hx] at this; exact this
    · have hadj := hV.adj t (a - 1) _ _ (hcell (a - 1) (by omega))
        (by rw [show a - 1 + 1 = a by omega]; exact hcell a ha)
      simp only [sys, decide_eq_true_eq] at hadj
      rw [hx] at hadj
      have h3 := hadj.2.2
      simp only at h3
      rw [h3, (hc (a - 1) _ (hcell (a - 1) (by omega))).1]
  · split_ifs with h0
    · have hadj := hV.adj t a _ _ (hcell a ha) (hcell (a + 1) h0)
      simp only [sys, decide_eq_true_eq] at hadj
      rw [hx] at hadj
      have h3 := hadj.2.1
      simp only at h3
      rw [h3, (hc (a + 1) _ (hcell (a + 1) h0)).1]
    · have h' : a = 2 ^ m - 1 := by omega
      subst h'
      have := hV.last t _ (hcell _ ha)
      simp only [sys, decide_eq_true_eq] at this
      rw [hx] at this; exact this

/-- All the cells of a row share their global information. -/
theorem glob_eq [Fintype State] [DecidableEq State] {tm : MultiTapeTM k Bool State} {m : ℕ}
    {B : List (List (Letter k State))} (hV : (sys tm w m).Valid B) {t : ℕ} :
    ∀ a b x y, (sys tm w m).cellAt B t a = some x → (sys tm w m).cellAt B t b = some y →
      x.g = y.g := by
  have key : ∀ a d x y, (sys tm w m).cellAt B t a = some x →
      (sys tm w m).cellAt B t (a + d) = some y → x.g = y.g := by
    intro a d
    induction d generalizing a with
    | zero => intro x y hx hy; rw [Nat.add_zero, hx] at hy; cases hy; rfl
    | succ d ih =>
      intro x y hx hy
      obtain ⟨ht, hb, he⟩ := ((sys tm w m).cellAt_eq_some).1 hy
      have hb' : a + 1 < (B[t]'ht).length := by
        have : a + (d + 1) < (B[t]'ht).length := hb
        omega
      have hz : (sys tm w m).cellAt B t (a + 1) = some ((B[t]'ht)[a + 1]'hb') :=
        ((sys tm w m).cellAt_eq_some).2 ⟨ht, hb', rfl⟩
      have hadj := hV.adj t a _ _ hx hz
      simp only [sys, decide_eq_true_eq] at hadj
      rw [hadj.1]
      exact ih (a + 1) _ y hz (by rw [show a + 1 + d = a + (d + 1) by omega]; exact hy)
  intro a b x y hx hy
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key a d x y hx hy
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (key b d y x hy hx).symm

end TM

end Proof
