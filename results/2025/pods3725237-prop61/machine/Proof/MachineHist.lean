import Proof.Machine

/-! # Histories of the tile system of a machine are its accepting runs -/

namespace Proof.TM

open Turing

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- One-hot codes of the tiles. -/
noncomputable def tileCode (t : Tile k State) : List Bool :=
  List.ofFn fun j => decide (Fintype.equivFin (Tile k State) t = j)

theorem tileCode_len (t : Tile k State) : (tileCode t).length = Fintype.card (Tile k State) := by
  simp [tileCode]

theorem tileCode_inj : Function.Injective (tileCode (k := k) (State := State)) := by
  intro t t' h
  have h1 := congrFun (List.ofFn_inj.1 h) (Fintype.equivFin (Tile k State) t)
  simp only [decide_true] at h1
  exact (Fintype.equivFin _).injective (of_decide_eq_true h1.symm).symm

open Classical in
/-- The tile system of the machine. -/
@[reducible] noncomputable def sys (tout : Tile k State) : Sys where
  T := Tile k State
  B := Fintype.card (Tile k State)
  code := tileCode
  code_len := tileCode_len
  code_inj := tileCode_inj
  wall := none
  tout := tout
  okCell t := decide (CellOK t)
  okPair t t' := decide (PairOK t t')
  okVert l m r m' := decide (VertOK tm l m r m')
  acc t := decide (AccOK t)

section SysLemmas

variable (tout : Tile k State)

open Classical in
theorem sys_okCell (t : Tile k State) : (sys tm tout).okCell t = true ↔ CellOK t := by
  unfold sys; exact decide_eq_true_iff
open Classical in
theorem sys_okPair (t t' : Tile k State) : (sys tm tout).okPair t t' = true ↔ PairOK t t' := by
  unfold sys; exact decide_eq_true_iff
open Classical in
theorem sys_okVert (l m r m' : Tile k State) :
    (sys tm tout).okVert l m r m' = true ↔ VertOK tm l m r m' := by
  unfold sys; exact decide_eq_true_iff
open Classical in
theorem sys_acc (t : Tile k State) : (sys tm tout).acc t = true ↔ AccOK t := by
  unfold sys; exact decide_eq_true_iff

end SysLemmas

variable {x : List Bool}

/-- The tile of the columns away from the input in the first row. -/
def toutT (x : List Bool) : Tile k State :=
  some ⟨fun _ => none, fun _ => false, none, false, sitOf (tm.initCfg x)⟩

/-- The tiles of the input in the first row. -/
def preT (W Z0 : ℕ) (x : List Bool) : List (Tile k State) :=
  (List.range (x.length + 2)).map fun p => tileAt W Z0 (tm.initCfg x) (Z0 - 1 + p)

theorem initRowT_eq (N : ℕ) (hN : 1 ≤ N) (hgeo : x.length + 4 ≤ 2 ^ (N - 1)) :
    ([none] ++ List.replicate (2 ^ (N - 1) - 1 - 1) (toutT tm x) ++
      preT tm (2 ^ N) (2 ^ (N - 1)) x ++
      List.replicate (2 ^ N - 1 - (2 ^ (N - 1) - 1) - (preT tm (2 ^ N) (2 ^ (N - 1)) x).length)
        (toutT tm x) ++ [none] : List (Tile k State)) =
      encRow (2 ^ N) (2 ^ (N - 1)) (tm.initCfg x) := by
  have hW : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  set Z0 := 2 ^ (N - 1) with hZ0
  apply List.ext_getElem?
  intro c
  rw [encRow_getElem?]
  simp only [preT, List.getElem?_append, List.getElem?_replicate,
    List.length_append, List.length_replicate, List.length_singleton, List.length_map,
    List.length_range, List.getElem?_map, List.getElem?_range, List.getElem?_singleton]
  -- the tile of a column away from the input
  have hout : ∀ c, 1 ≤ c → c + 2 ≤ 2 ^ N → (c + 2 ≤ Z0 ∨ Z0 + x.length + 1 ≤ c) →
      tileAt (2 ^ N) Z0 (tm.initCfg x) c = toutT tm x := by
    intro c h1 h2 h3
    rw [tileAt_inner _ h1 h2]
    simp only [toutT, nwAt, MultiTapeNTM.initCfg, Cfg.init, Option.some.injEq]
    refine NW.ext rfl ?_ ?_ ?_ rfl
    · funext i; exact decide_eq_false (by omega)
    · simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_and, not_le]; omega
    · simp; omega
  split_ifs
  all_goals first
    | rfl
    | omega
    | (congr 1; unfold tileAt; rw [if_pos (by omega)])
    | (congr 1; exact (hout c (by omega) (by omega) (by omega)).symm)
    | (rw [List.getElem?_range (by omega)]; simp only [Option.map_some]; congr 2; omega)
    | (rw [List.getElem?_eq_none (by simp; omega)]; rfl)

theorem initRow_eq (N : ℕ) (hN : 1 ≤ N) (hgeo : x.length + 4 ≤ 2 ^ (N - 1)) :
    (sys tm (toutT tm x)).initRow N (2 ^ (N - 1) - 1) (preT tm (2 ^ N) (2 ^ (N - 1)) x) =
      encRow (2 ^ N) (2 ^ (N - 1)) (tm.initCfg x) :=
  initRowT_eq tm N hN hgeo

theorem decide_eq_true_classical {P : Prop} [Decidable P] : decide P = true ↔ P := decide_eq_true_iff

/-- **The histories of the tile system are the runs of the machine that output `[false]`.** -/
theorem valid_iff (N : ℕ) (hN : 2 ≤ N) (hgeo : x.length + 4 ≤ 2 ^ (N - 1))
    (hwin : ∀ t, InWin (2 ^ N) (2 ^ (N - 1)) (tm.runFrom (tm.initCfg x) t)) :
    (∃ rows, (sys tm (toutT tm x)).ValidHist N (2 ^ (N - 1) - 1)
      (preT tm (2 ^ N) (2 ^ (N - 1)) x) rows) ↔
    ∃ T, (tm.runFrom (tm.initCfg x) T).state = none ∧ (tm.runFrom (tm.initCfg x) T).output = [false] := by
  have hW : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hZ : 2 ≤ 2 ^ (N - 1) := by omega
  have hZW : 2 ^ (N - 1) + x.length + 2 ≤ 2 ^ N := by omega
  set W := 2 ^ N with hWdef
  set Z0 := 2 ^ (N - 1) with hZ0def
  set cfg := fun t => tm.runFrom (tm.initCfg x) t with hcfg
  have hstep : ∀ t, cfg (t + 1) = tm.step (cfg t) := fun t => MultiTapeTM.runFrom_succ _ _
  have hrow : ∀ (cfg' : Cfg k Bool State x) c t, (encRow W Z0 cfg')[c]? = some t →
      c < W ∧ t = tileAt W Z0 cfg' c := by
    intro cfg' c t h
    rw [encRow_getElem?] at h
    split at h
    · exact ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h
  have hlenrow : ∀ (cfg' : Cfg k Bool State x), (encRow W Z0 cfg').length = W := by
    intro cfg'; simp [encRow]
  have hget : ∀ (cfg' : Cfg k Bool State x) c, c < W →
      (encRow W Z0 cfg')[c]? = some (tileAt W Z0 cfg' c) := by
    intro cfg' c hc; rw [encRow_getElem?, if_pos hc]
  constructor
  · rintro ⟨rows, h⟩
    have hrows : ∀ t, t < rows.length → rows[t]? = some (encRow W Z0 (cfg t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [h.init]
        exact congrArg some (initRow_eq tm N (by omega) hgeo)
      | succ t ih =>
        intro ht
        obtain ⟨r', hr'⟩ : ∃ r', rows[t + 1]? = some r' := ⟨rows[t + 1], by simp⟩
        have hr := ih (by omega)
        have hm := List.mem_of_getElem? hr'
        rw [hr']
        congr 1
        rw [hstep]
        refine vert_sound tm hZ hZW (cfg t) (hwin t) (by rw [← hstep]; exact hwin (t + 1)) r'
          (h.len r' hm) (h.wall0 r' hm) (h.wall1 r' hm) (h.nonwall r' hm)
          (fun u hu => (sys_okCell tm _ u).1 (h.cell r' hm u hu))
          (fun c u u' hu hu' => (sys_okPair tm _ u u').1 (h.pair r' hm c u u' hu hu')) ?_
        intro c m' hc hm'
        have := h.vert t _ r' hr hr' c (tileAt W Z0 (cfg t) c) (tileAt W Z0 (cfg t) (c + 1))
          (tileAt W Z0 (cfg t) (c + 2)) m' (hget _ _ (by omega))
          (hget _ _ (by omega)) (hget _ _ (by omega)) hm'
        exact (sys_okVert tm _ _ _ _ _).1 this
    have hlen := h.two
    refine ⟨rows.length - 1, ?_⟩
    have hlast := hrows (rows.length - 1) (by omega)
    obtain ⟨u, hu, hacc⟩ := h.acc _ (by rw [List.getLast?_eq_getElem?]; exact hlast)
    obtain ⟨-, rfl⟩ := hrow _ 1 u hu
    rw [tileAt_inner _ le_rfl (by omega)] at hacc
    have := (sys_acc tm _ _).1 hacc
    simp only [AccOK, nwAt, sitOf] at this
    exact ⟨this.1, (OV.ofList_eq_o _ _).1 this.2⟩
  · rintro ⟨T, hT, hout⟩
    have hT0 : T ≠ 0 := by
      rintro rfl
      simp [MultiTapeTM.runFrom] at hT
    refine ⟨(List.range (T + 1)).map fun t => encRow W Z0 (cfg t), ?_⟩
    have hmem : ∀ r ∈ (List.range (T + 1)).map fun t => encRow W Z0 (cfg t),
        ∃ t, t ≤ T ∧ r = encRow W Z0 (cfg t) := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      exact ⟨t, by simp at ht; omega, rfl⟩
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; obtain ⟨t, -, rfl⟩ := hmem r hr; exact hlenrow _
    · intro r hr; obtain ⟨t, -, rfl⟩ := hmem r hr
      refine (hget _ 0 (by omega)).trans ?_; unfold tileAt; rw [if_pos (by omega)]
    · intro r hr; obtain ⟨t, -, rfl⟩ := hmem r hr
      refine (hget _ (2 ^ N - 1) (by omega)).trans ?_; unfold tileAt; rw [if_pos (by omega)]
    · intro r hr c u hc0 hc1 hu
      obtain ⟨t, -, rfl⟩ := hmem r hr
      obtain ⟨-, rfl⟩ := hrow _ c u hu
      rw [tileAt_inner _ (by omega) (by omega)]
      simp [sys]
    · intro r hr u hu
      obtain ⟨t, -, rfl⟩ := hmem r hr
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨-, rfl⟩ := hrow _ c u hc
      exact (sys_okCell tm _ _).2 (cellOK_tileAt (by omega) _ _)
    · intro r hr c u u' hu hu'
      obtain ⟨t, -, rfl⟩ := hmem r hr
      obtain ⟨-, rfl⟩ := hrow _ c u hu
      obtain ⟨-, rfl⟩ := hrow _ (c + 1) u' hu'
      exact (sys_okPair tm _ _ _).2 (pairOK_tileAt _ _ _)
    · simp only [List.getElem?_map, List.getElem?_range (show 0 < T + 1 by omega), Option.map_some]
      exact congrArg some (initRow_eq tm N (by omega) hgeo).symm
    · intro r hr
      rw [List.getLast?_eq_getElem?] at hr
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem?_map,
        List.getElem?_range (show T < T + 1 by omega), Option.map_some, Option.some.injEq] at hr
      subst hr
      refine ⟨_, hget _ 1 (by omega), ?_⟩
      rw [tileAt_inner _ le_rfl (by omega)]
      exact (sys_acc tm _ _).2 ⟨hT, (OV.ofList_eq_o _ _).2 hout⟩
    · intro i r r' hr hr' c l m rr m' hl hm hrr hm'
      simp only [List.getElem?_map] at hr hr'
      have hi : i + 1 < T + 1 := by
        by_contra hge
        rw [List.getElem?_eq_none (by simp; omega)] at hr'
        cases hr'
      rw [List.getElem?_range (by omega)] at hr hr'
      simp only [Option.map_some, Option.some.injEq] at hr hr'
      subst hr hr'
      obtain ⟨hc, rfl⟩ := hrow _ _ _ hl
      obtain ⟨-, rfl⟩ := hrow _ _ _ hm
      obtain ⟨hc2, rfl⟩ := hrow _ _ _ hrr
      obtain ⟨-, rfl⟩ := hrow _ _ _ hm'
      rw [hstep]
      exact (sys_okVert tm _ _ _ _ _).2 (vert_complete tm hZ hZW (cfg i) (hwin i)
        (by rw [← hstep]; exact hwin (i + 1)) c (by omega))

end Proof.TM
