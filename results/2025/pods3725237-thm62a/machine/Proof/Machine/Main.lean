import Proof.Machine.Complete

/-!
# Valid tables are the runs rejecting the input

`Proof.TM.exists_valid_iff`: the system `sys tm w m` has a valid table iff the machine halts on
`w` with output `[false]`, provided the heads of the run stay within the rows.
-/

namespace Proof

namespace TM

open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {w : List Bool} [Fintype State] [DecidableEq State]

/-- **Completeness.** A valid table is the table of a run ending with output `[false]`. -/
theorem run_of_valid {tm : MultiTapeTM k Bool State} {m off W : ℕ} (hWd : 2 ^ m = W)
    (hoff : 2 ^ (m - 1) = off) (hW : W = 2 * off) (hn : w.length + 3 ≤ off)
    {B : List (List (Letter k State))} (hV : (sys tm w m).Valid B) :
    ∃ T, (tm.runFrom (tm.initCfg w) T).state = none ∧
      (tm.runFrom (tm.initCfg w) T).output = [false] := by
  have key : ∀ t (ht : t < B.length), B[t] = rowOf off W (tm.runFrom (tm.initCfg w) t) ∧
      InRange off W (tm.runFrom (tm.initCfg w) t) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨row_zero hWd hoff hV ht, ?_⟩
      intro i
      simp [MultiTapeNTM.initCfg, Cfg.init, runFrom]
      omega
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [runFrom_succ']
      exact row_succ hWd hW hn hV ht _ h1 h2
  have hlen : 2 ≤ (B : List (List (Letter k State))).length := hV.two_le
  obtain ⟨hrow, -⟩ := key (B.length - 1) (by omega)
  have hc := cellAt_row (tm := tm) (m := m) (by omega) hrow (a := W - 1) (by omega)
  have hacc := hV.acc (letterOf off W (tm.runFrom (tm.initCfg w) (B.length - 1)) (W - 1)) (by
    show (sys tm w m).cellAt B (B.length - 1) (2 ^ m - 1) = _
    rw [hWd]; exact hc)
  simp only [letterOf, globOf] at hacc
  have hacc' := of_decide_eq_true hacc
  exact ⟨B.length - 1, hacc'.1, OutView.ofList_eq_one_iff.1 hacc'.2⟩

theorem cellAt_map_rows {tm : MultiTapeTM k Bool State} {m off W T : ℕ}
    (cfg : ℕ → Cfg k Bool State w) {t a : ℕ} {x : Letter k State}
    (h : (sys tm w m).cellAt ((List.range (T + 1)).map fun t => rowOf off W (cfg t)) t a = some x) :
    t ≤ T ∧ a < W ∧ x = letterOf off W (cfg t) a := by
  obtain ⟨ht, ha, he⟩ := ((sys tm w m).cellAt_eq_some).1 h
  have ht' : t < T + 1 := by simp at ht; omega
  have hrow : ((List.range (T + 1)).map fun t => rowOf off W (cfg t))[t]'ht = rowOf off W (cfg t) := by
    simp
  have ha' : a < W := by
    have : a < (rowOf off W (cfg t)).length := by rw [← hrow]; exact ha
    simpa [rowOf] using this
  refine ⟨by omega, ha', ?_⟩
  rw [← he]
  show (((List.range (T + 1)).map fun t => rowOf off W (cfg t))[t]'ht)[a]'ha = _
  simp only [List.getElem_map, List.getElem_range, rowOf]

/-- **Soundness.** The run of a machine ending with output `[false]`, whose heads stay within the
rows, gives a valid table. -/
theorem valid_of_run {tm : MultiTapeTM k Bool State} {m off W : ℕ} (hWd : 2 ^ m = W)
    (hoff : 2 ^ (m - 1) = off) (hW : W = 2 * off) (hn : w.length + 3 ≤ off)
    (hsp : ∀ t i, ((tm.runFrom (tm.initCfg w) t).workTapePos i).natAbs + 3 ≤ off)
    {T : ℕ} (hT : (tm.runFrom (tm.initCfg w) T).state = none)
    (hout : (tm.runFrom (tm.initCfg w) T).output = [false]) :
    ∃ B, (sys tm w m).Valid B := by
  classical
  set cfg : ℕ → Cfg k Bool State w := fun t => tm.runFrom (tm.initCfg w) t with hcfg
  have hex : ∃ T, (cfg T).state = none := ⟨T, hT⟩
  set T0 := Nat.find hex with hT0def
  have hT0 : (cfg T0).state = none := Nat.find_spec hex
  have hmin : ∀ t < T0, (cfg t).state ≠ none := fun t ht => Nat.find_min hex ht
  have hT0pos : 1 ≤ T0 := by
    by_contra h0
    have : T0 = 0 := by omega
    rw [this] at hT0
    simp [hcfg, runFrom, MultiTapeNTM.initCfg, Cfg.init] at hT0
  have hle : T0 ≤ T := Nat.find_min' hex hT
  have hout0 : (cfg T0).output = [false] := by
    have := runFrom_eq_of_halt tm (tm.initCfg w) hle hT0
    show (tm.runFrom (tm.initCfg w) T0).output = [false]
    rw [← this, hout]
  have hsp' : ∀ t i, ((cfg t).workTapePos i).natAbs + 3 ≤ off := hsp
  have hR : ∀ t, InRange off W (cfg t) := by
    intro t i
    have := hsp' t i
    constructor <;> omega
  have hp : ∀ t, (cfg t).inputPos.val < w.length + 2 := fun t => (cfg t).inputPos.isLt
  set B := (List.range (T0 + 1)).map fun t => rowOf off W (cfg t) with hB
  have hcell : ∀ t a, t ≤ T0 → a < W → (sys tm w m).cellAt B t a = some (letterOf off W (cfg t) a) :=
    fun t a ht ha => cellAt_row (by simp [hB]; omega) (by simp [hB]) ha
  refine ⟨B, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [hB]; omega
  · intro b hb
    simp only [hB, List.mem_map, List.mem_range] at hb
    obtain ⟨t, -, rfl⟩ := hb
    simp [rowOf, hWd]
  · intro b hb c hc
    simp only [hB, List.mem_map, List.mem_range] at hb
    obtain ⟨t, -, rfl⟩ := hb
    simp only [rowOf, List.mem_map, List.mem_range] at hc
    obtain ⟨a, -, rfl⟩ := hc
    exact mem_cellList_iff.2 (validL_letterOf _ _ _ _)
  · intro t a x y hx hy
    obtain ⟨-, ha, rfl⟩ := cellAt_map_rows cfg hx
    obtain ⟨-, ha', rfl⟩ := cellAt_map_rows cfg hy
    simp only [sys, letterOf, decide_eq_true_eq]
    simp [ha']
  · intro t x hx
    obtain ⟨-, -, rfl⟩ := cellAt_map_rows cfg hx
    simp [sys, letterOf]
  · intro t x hx
    obtain ⟨-, ha, rfl⟩ := cellAt_map_rows cfg hx
    simp only [sys, letterOf, decide_eq_true_eq]
    rw [hWd]; simp
    have := Nat.two_pow_pos m; omega
  · intro a x hx
    obtain ⟨-, ha, rfl⟩ := cellAt_map_rows cfg hx
    have ha0 : (sys tm w m).a0 = off := hoff
    have hlen : (sys tm w m).initSets.length = w.length + 2 := by simp [sys]
    rw [ha0, hlen]
    have hc0 : cfg 0 = tm.initCfg w := rfl
    have hval := validL_letterOf (k := k) (State := State) off W (tm.initCfg w) a
    have hg : (letterOf off W (cfg 0) a).g = g0 tm w := by rw [hc0]; exact globOf_init tm
    have hcc : (letterOf off W (cfg 0) a).c = if off ≤ a ∧ a < off + (w.length + 2) then
        initCont w (a - off) else blankCont := by rw [hc0]; exact contOf_init tm off a
    refine ⟨fun h1 h2 => ?_, fun hn' => ?_⟩
    · rw [initSets_getD (by omega)]
      apply List.mem_filter.2
      refine ⟨mem_cellList_iff.2 (by rw [hc0]; exact hval), ?_⟩
      apply decide_eq_true
      rw [hg, hcc, if_pos ⟨h1, h2⟩]; exact ⟨rfl, rfl⟩
    · show decide (_ ∧ _) = true
      apply decide_eq_true
      rw [hg, hcc, if_neg hn']; exact ⟨rfl, rfl⟩
  · intro t a x y hx hy
    obtain ⟨ht, ha, rfl⟩ := cellAt_map_rows cfg hx
    obtain ⟨ht', -, rfl⟩ := cellAt_map_rows cfg hy
    obtain ⟨q, hq⟩ : ∃ q, (cfg t).state = some q := by
      rcases h : (cfg t).state with _ | q
      · exact absurd h (hmin t (by omega))
      · exact ⟨q, rfl⟩
    have hstep : cfg (t + 1) = tm.step (cfg t) := runFrom_succ' tm _ t
    simp only [sys, decide_eq_false_iff_not]
    simp only [BadP, letterOf, globOf, hq, not_or, not_not]
    rw [hstep]
    have hs := globOf_step tm (cfg t) hq
    simp only [globOf] at hs
    refine ⟨hs.1, hs.2, contOf_step tm hW hn (cfg t) hq (hR t) ha, ?_⟩
    -- no head leaves the row
    have hRt := hR t
    have hpt := hp t
    have hspt := hsp' t
    simp only [OffEdge, contOf, not_or, not_and, not_exists, decide_eq_true_eq]
    refine ⟨fun h0 => ⟨fun i hi _ => ?_, fun hi _ => ?_⟩, fun h0 => ⟨fun i hi _ => ?_, fun hi _ => ?_⟩⟩
    · have := hspt i
      split_ifs at h0 with h0' <;> simp at h0 <;> omega
    · split_ifs at h0 with h0' <;> simp at h0 <;> omega
    · have := hspt i
      split_ifs at h0 with h0' <;> simp at h0 <;> omega
    · split_ifs at h0 with h0' <;> simp at h0 <;> omega
  · intro x hx
    have hBl : B.length - 1 = T0 := by simp [hB]
    have hx' : (sys tm w m).cellAt B T0 (2 ^ m - 1) = some x := by
      rw [← hBl]; exact hx
    obtain ⟨-, -, rfl⟩ := cellAt_map_rows cfg hx'
    simp only [letterOf, globOf]
    apply decide_eq_true
    exact ⟨hT0, by rw [hout0]; rfl⟩

end TM

end Proof

namespace Proof

namespace TM

open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {w : List Bool} [Fintype State] [DecidableEq State]

/-- **The tables of a machine.** If the heads of the run of `tm` on `w` stay within the rows, the
system `sys tm w m` has a valid table iff `tm` halts on `w` with output `[false]`. -/
theorem exists_valid_iff {tm : MultiTapeTM k Bool State} {m : ℕ} (hm : 1 ≤ m)
    (hn : w.length + 3 ≤ 2 ^ (m - 1))
    (hsp : ∀ t i, ((tm.runFrom (tm.initCfg w) t).workTapePos i).natAbs + 3 ≤ 2 ^ (m - 1)) :
    (∃ B, (sys tm w m).Valid B) ↔ ∃ T, (tm.runFrom (tm.initCfg w) T).state = none ∧
      (tm.runFrom (tm.initCfg w) T).output = [false] := by
  have hW : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · rintro ⟨B, hB⟩
    exact run_of_valid rfl rfl hW hn hB
  · rintro ⟨T, hT, hout⟩
    exact valid_of_run rfl rfl hW hn hsp hT hout

end TM

end Proof
