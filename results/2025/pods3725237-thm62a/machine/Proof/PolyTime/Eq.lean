import Proof.PolyTime.Num
import Proof.Main

/-!
# The numeric reduction is the reduction
-/

namespace Proof

open Problem Turing Turing.MultiTapeTM

section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- The code of a cell. -/
noncomputable def cC (x : TM.Letter k State) : ℕ := 3 + 4 * cidx x + 3

/-- The input head symbol from its index. -/
def ofH : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

/-- The input track symbol from its index. -/
def ofS : ℕ → TM.InSym
  | 0 => .lend
  | 1 => .rend
  | 2 => .sym false
  | 3 => .sym true
  | _ => .beyond

/-- The initial global information, by the index of the first input symbol. -/
def g0' (tm : MultiTapeTM k Bool State) (h : ℕ) : TM.Glob k State :=
  ⟨some tm.q₀, .empty, fun _ => none, ofH h⟩

/-- The initial cell contents. -/
def initCont' (d : Bool) (s : TM.InSym) : TM.Cont k := ⟨fun _ => (none, d), s, d⟩

/-- The tables of a machine. -/
noncomputable def tabs (tm : MultiTapeTM k Bool State) : Num.Tabs :=
  let S := TM.sys tm [] 2
  let cl : List (TM.Letter k State) := TM.cellList
  (cl.map cC,
   cl.map (fun x => (cC x, (cl.filter fun y => !S.adj x y).map cC)),
   (cl.filter fun y => !S.first y).map cC,
   (cl.filter fun y => !S.last y).map cC,
   cl.map (fun x => (cC x, (cl.filter fun y => S.bad x y).map cC)),
   (cl.filter S.acc).map cC,
   (List.range 3).map (fun h => (cl.filter fun x =>
      decide (x.g = g0' tm h ∧ x.c = TM.blankCont)).map cC),
   (List.range 30).map (fun key => (cl.filter fun x =>
      decide (x.g = g0' tm (key / 10) ∧
        x.c = initCont' (decide (key / 5 % 2 = 1)) (ofS (key % 5)))).map cC),
   Fintype.card (TM.Letter k State))

theorem code_cell (x : TM.Letter k State) : code cidx (Sym.cell x) = cC x := rfl

/-- Coding a pattern. -/
def numPat {C : Type} (idx : C → ℕ) (pat : List (List (Sym C) × List (Sym C))) :
    List (List ℕ × List ℕ) :=
  pat.map fun s => (s.1.map (code idx), s.2.map (code idx))

theorem numPats_eq {C : Type} (idx : C → ℕ) (pats : List (List (List (Sym C) × List (Sym C)))) :
    numPats idx pats = pats.map (numPat idx) := rfl

variable (tm : MultiTapeTM k Bool State) (w : List Bool) (m : ℕ)

theorem map_code_bitsL : (TM.sys tm w m).bitsL.map (code cidx) = Num.bits m := by
  simp [Sys.bitsL, Num.bits, List.map_flatMap, code]

theorem map_code_bitPair (j : ℕ) : ((TM.sys tm w m).bitPair j).map (code cidx) = Num.bitPair j := by
  simp [Sys.bitPair, Num.bitPair, code]

theorem code_bit (j : ℕ) (b : Bool) : code (cidx (k := k) (State := State)) (Sym.bit j b) =
    Num.cbit (j, b) := rfl

theorem map_code_cellsL : (TM.sys tm w m).cellsL.map (code cidx) = (tabs tm).1 := by
  simp [Sys.cellsL, tabs, List.map_map, Function.comp_def, code_cell]

theorem map_code_alph :
    (TM.sys tm w m).alph.map (code cidx) = Num.alph ((tabs tm).1, m) := by
  simp only [Sys.alph, List.map_append, map_code_bitsL, map_code_cellsL, Num.alph]
  simp [Sys.dollarsL, List.map_map, Function.comp_def, code]

theorem map_code_notIn (l : List (Sym (TM.Letter k State))) :
    ((TM.sys tm w m).notIn l).map (code cidx) = Num.notIn (((tabs tm).1, m), l.map (code cidx)) := by
  rw [Num.notIn, ← map_code_alph tm w m, List.filter_map]
  unfold Sys.notIn
  congr 1
  apply List.filter_congr
  intro x _
  have : (code cidx x ∈ l.map (code cidx)) ↔ x ∈ l :=
    List.mem_map_of_injective (code_injective cidx_injective)
  simp only [Function.comp_apply, this]

theorem numPat_f1 : (TM.sys tm w m).f1Pats.map (numPat cidx) = Num.f1 ((tabs tm).1, m) := by
  simp only [Sys.f1Pats, Num.f1, List.map_append, List.map_cons, List.map_nil, List.map_map,
    numPat, map_code_notIn, map_code_bitPair, map_code_cellsL, List.map_append, Function.comp_def]
  simp [code]

theorem numPat_f23 : [(TM.sys tm w m).f2Pat, (TM.sys tm w m).f3Pat].map (numPat cidx) =
    Num.f23 ((tabs tm).1, m) := by
  simp only [Sys.f2Pat, Sys.f3Pat, Num.f23, List.map_cons, List.map_nil, numPat,
    map_code_bitsL, map_code_cellsL]
  simp [Sys.onesL, Sys.zerosL, List.map_map, Function.comp_def, code, Num.cbit]

theorem numPat_f4 : (TM.sys tm w m).f4Pats.map (numPat cidx) = Num.f4 ((tabs tm).1, m) := by
  simp only [Sys.f4Pats, Num.f4, List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    numPat]
  simp [Sys.f4aPat, Sys.f4bPat, Sys.f4cPat, Num.f4a, Num.f4b, Num.f4c, List.map_map,
    Function.comp_def, code, Num.cbit, map_code_bitsL, map_code_cellsL, map_code_bitPair]

theorem numPat_f56 :
    ((TM.sys tm w m).cells.map (TM.sys tm w m).f5Pat ++ (TM.sys tm w m).f6Pats).map (numPat cidx) =
      Num.f56 (((tabs tm).2.1, (tabs tm).2.2.1, (tabs tm).2.2.2.1), m) := by
  simp only [Sys.f5Pat, Sys.f6Pats, Num.f56, List.map_append, List.map_cons, List.map_nil,
    List.map_map, numPat, map_code_bitsL, Function.comp_def]
  simp [tabs, code_cell, List.map_map, Function.comp_def, code]
  rfl

theorem numPat_F : (TM.sys tm w m).Fpats.map (numPat cidx) = Num.F (tabs tm, m) := by
  have h56 := numPat_f56 tm w m
  simp only [List.map_append] at h56
  simp only [Sys.Fpats, Num.F, List.map_append, numPat_f1, numPat_f4, List.append_assoc, ← h56]
  rw [← numPat_f23 tm w m]

theorem map_code_nonSep : (TM.sys tm w m).nonSep.map (code cidx) = Num.notIn (((tabs tm).1, m), [2]) := by
  rw [Sys.nonSep, map_code_notIn]; rfl

theorem map_code_badL (x : TM.Letter k State) : ((TM.sys tm w m).badL x).map (code cidx) =
    (TM.cellList.filter fun y => (TM.sys tm [] 2).bad x y).map cC := by
  simp only [Sys.badL, List.map_map]; rfl

theorem numPat_G (j : ℕ) : ((TM.sys tm w m).Gpats j).map (numPat cidx) =
    (tabs tm).2.2.2.2.1.flatMap (fun q => [Num.gPat (((tabs tm).1, m), (j, q), false),
      Num.gPat (((tabs tm).1, m), (j, q), true)]) := by
  have ht : (tabs tm).2.2.2.2.1 = (TM.cellList : List (TM.Letter k State)).map
      (fun x => (cC x, (TM.cellList.filter fun y => (TM.sys tm [] 2).bad x y).map cC)) := rfl
  rw [ht, List.flatMap_map]
  simp only [Sys.Gpats, List.map_flatMap, List.map_cons, List.map_nil]
  apply List.flatMap_congr
  intro x _
  have hg : ∀ b, numPat cidx ((TM.sys tm w m).gPat j x b) =
      Num.gPat (((tabs tm).1, m), (j, (cC x, (TM.cellList.filter fun y =>
        (TM.sys tm [] 2).bad x y).map cC)), b) := by
    intro b
    unfold Sys.gPat Num.gPat
    split_ifs with h
    · subst h
      simp only [numPat, List.map_cons, List.map_nil, map_code_bitsL, map_code_nonSep,
        code_cell, map_code_badL, code_bit]
      rfl
    · simp only [numPat, List.map_cons, List.map_nil, map_code_bitsL, map_code_nonSep,
        map_code_bitPair, code_cell, map_code_badL, code_bit]
      rfl
  simp only [hg]

theorem numPats_L (j : ℕ) : numPats cidx ((TM.sys tm w m).Lpats j) = Num.L (tabs tm, m, j) := by
  rw [numPats_eq]
  simp only [Sys.Lpats, Num.L, List.map_append, numPat_F, numPat_G]
  simp [numPat, code]

/-! ### The pattern `K` -/

theorem hIdxW_lt : Num.hIdxW w < 3 := by
  unfold Num.hIdxW; split_ifs <;> omega

theorem ofH_hIdxW : ofH (Num.hIdxW w) = w.head? := by
  unfold Num.hIdxW
  rcases w with _ | ⟨b, w⟩
  · rfl
  · cases b <;> rfl

theorem sIdxW_lt (q : ℕ) : Num.sIdxW (w, q) < 5 := by
  unfold Num.sIdxW; split_ifs <;> omega

theorem ofS_sIdxW (q : ℕ) : ofS (Num.sIdxW (w, q)) = TM.insymAt w q := by
  unfold Num.sIdxW TM.insymAt
  simp only
  split_ifs <;> first | rfl | omega | skip
  all_goals rename_i h
  · rw [List.getD_eq_getElem?_getD] at h; simp [h, ofS]
  · rw [List.getD_eq_getElem?_getD] at h; simp at h; simp [h, ofS]

theorem g0'_eq : g0' tm (Num.hIdxW w) = TM.g0 tm w := by
  simp [g0', TM.g0, ofH_hIdxW]

theorem keyW_lt (q : ℕ) : Num.keyW (w, q) < 30 := by
  have := hIdxW_lt w; have := sIdxW_lt w q
  unfold Num.keyW; split_ifs <;> simp only <;> omega

theorem map_code_c0 :
    (((TM.sys tm w m).cells.filter (TM.sys tm w m).c0).map Sym.cell).map (code cidx) =
      (tabs tm).2.2.2.2.2.2.1.getD (Num.hIdxW w) [] := by
  have hl := hIdxW_lt w
  have ht : (tabs tm).2.2.2.2.2.2.1 = (List.range 3).map (fun h =>
      ((TM.cellList : List (TM.Letter k State)).filter fun x =>
        decide (x.g = g0' tm h ∧ x.c = TM.blankCont)).map cC) := rfl
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  simp only [Option.map_some, Option.getD_some, List.map_map, Function.comp_def, code_cell, g0'_eq]

theorem map_code_initSet {q : ℕ} (hq : q < w.length + 2) :
    (((TM.sys tm w m).initSets.getD q []).map Sym.cell).map (code cidx) =
      (tabs tm).2.2.2.2.2.2.2.1.getD (Num.keyW (w, q)) [] := by
  have hl := keyW_lt w q
  have ht : (tabs tm).2.2.2.2.2.2.2.1 = (List.range 30).map (fun key =>
      ((TM.cellList : List (TM.Letter k State)).filter fun x =>
        decide (x.g = g0' tm (key / 10) ∧
          x.c = initCont' (decide (key / 5 % 2 = 1)) (ofS (key % 5)))).map cC) := rfl
  rw [TM.initSets_getD hq]
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  simp only [Option.map_some, Option.getD_some]
  have h1 : Num.keyW (w, q) / 10 = Num.hIdxW w := by
    have := sIdxW_lt w q; unfold Num.keyW; split_ifs <;> simp only <;> omega
  have h2 : decide (Num.keyW (w, q) / 5 % 2 = 1) = decide (q = 1) := by
    have h5 : Num.keyW (w, q) / 5 % 2 = if q = 1 then 1 else 0 := by
      have := sIdxW_lt w q; unfold Num.keyW; simp only; split_ifs <;> omega
    by_cases hq1 : q = 1
    · rw [h5, if_pos hq1]; simp [hq1]
    · rw [h5, if_neg hq1]; simp [hq1]
  have h3 : Num.keyW (w, q) % 5 = Num.sIdxW (w, q) := by
    have := sIdxW_lt w q; unfold Num.keyW; split_ifs <;> simp only <;> omega
  rw [h1, h2, h3, g0'_eq, ofS_sIdxW]
  simp only [List.map_map, Function.comp_def, code_cell]
  rfl

theorem zipIdx_map_range {α : Type} (N : ℕ) (g : ℕ → α) :
    ((List.range N).map g).zipIdx = (List.range N).map fun q => (g q, q) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

theorem numPat_K : numPat cidx (TM.sys tm w m).Kpat = Num.Kp (tabs tm, w, m) := by
  have hc0 : (TM.sys tm w m).c0bitsL.map (code cidx) = Num.c0bits (tabs tm, w, m) := by
    simp only [Sys.c0bitsL, List.map_append, map_code_bitsL, Num.c0bits]
    rw [map_code_c0 tm w m]
  have hlen : (TM.sys tm w m).initSets.length = w.length + 2 := by simp [TM.sys]
  have hinit : (TM.sys tm w m).initSets = (List.range (w.length + 2)).map fun p =>
      (TM.cellList : List (TM.Letter k State)).filter fun x =>
        decide (x.g = TM.g0 tm w ∧ x.c = TM.initCont w p) := rfl
  simp only [Sys.Kpat, Num.Kp, numPat, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · congr 1
    · simp only [List.map_singleton, hc0]; rfl
    · rw [Sys.initPat, List.map_flatMap, hinit, zipIdx_map_range, List.flatMap_map]
      apply List.flatMap_congr
      intro q hq
      simp only [List.mem_range] at hq
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Num.initUnit]
      congr 1
      · simp only [Sys.bitsOf, List.map_map, Function.comp_def, List.map_singleton, code_bit]
        rfl
      · have hset := map_code_initSet tm w m hq
        rw [TM.initSets_getD (m := m) hq, List.map_map] at hset
        rw [hset, List.length_map, List.length_range]
        simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        split_ifs
        · exact hc0
        · rfl
  · simp only [Sys.midL, List.map_append, List.map_singleton, map_code_bitsL, map_code_cellsL,
      Sys.acc]
    simp only [List.map_map, Function.comp_def, code_cell]
    rfl

end

end Proof

namespace Proof

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

theorem redInstance_eq (tm : MultiTapeTM k Bool State) (K c : ℕ) (w : List Bool) :
    redInstance tm w (mOf K c w.length) = Num.instN K c (tabs tm, w) := by
  have hm : mOf K c w.length = Num.mN K c w.length := rfl
  have hK : kNFA tm w (Num.mN K c w.length) = Num.patsNFA' (Num.RN (Num.mN K c w.length) w.length,
      [Num.Kp (tabs tm, w, Num.mN K c w.length)]) := by
    unfold kNFA Num.patsNFA'
    rw [numPats_eq, List.map_singleton, numPat_K]
    rfl
  have hL : (List.range (Num.mN K c w.length)).map (lNFA tm w (Num.mN K c w.length)) =
      (List.range (Num.mN K c w.length)).map (fun j => Num.patsNFA' (Num.RN (Num.mN K c w.length)
        w.length, Num.L (tabs tm, Num.mN K c w.length, j))) := by
    apply List.map_congr_left
    intro j _
    unfold lNFA Num.patsNFA'
    rw [numPats_L]
    rfl
  unfold redInstance Num.instN
  rw [hm, hK, hL]
  rfl

theorem redInstance_polyTime (tm : MultiTapeTM k Bool State) (K c : ℕ) :
    ComputableInPolyTime (fun w : List Bool => redInstance tm w (mOf K c w.length))
      encBits Spec.enc := by
  simp only [redInstance_eq]
  have h := Num.instN_pt K c
  have hp : ComputableInPolyTime (fun w : List Bool => (tabs tm, w)) encBits
      (encPair Num.encTabs encBits) := by polytime
  exact h.comp hp

end Proof
