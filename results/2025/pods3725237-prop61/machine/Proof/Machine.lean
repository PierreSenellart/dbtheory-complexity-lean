import Proof.AutoMain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Tiles for the runs of a multi-tape machine

A tile is a wall or a column of a configuration: for every work tape its symbol and whether its
head is there, the input symbol (or none outside the input) and whether the input head is there,
and the *situation* of the configuration: its state, the symbols under the heads and what has been
output (the output of a decider has one symbol).
-/

namespace Proof.TM

open Turing

/-- What has been output: nothing, one symbol, or more. -/
inductive OV
  | e
  | o (b : Bool)
  | m
  deriving DecidableEq, Fintype

/-- The view of an output word. -/
def OV.ofList : List Bool → OV
  | [] => .e
  | [b] => .o b
  | _ :: _ :: _ => .m

/-- Appending an optional symbol. -/
def OV.app : OV → Option Bool → OV
  | v, none => v
  | .e, some b => .o b
  | _, some _ => .m

theorem OV.ofList_append (l : List Bool) (o : Option Bool) :
    OV.ofList (l ++ o.toList) = (OV.ofList l).app o := by
  rcases o with _ | b
  · simp [OV.app]
  · rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩ <;> simp [OV.ofList, OV.app]

theorem OV.ofList_eq_o (l : List Bool) (b : Bool) : OV.ofList l = .o b ↔ l = [b] := by
  rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩ <;> simp [OV.ofList]

/-- The situation of a configuration. -/
structure Sit (k : ℕ) (State : Type) where
  st : Option State
  inR : Option Bool
  wR : Fin k → Option Bool
  out : OV
  deriving DecidableEq, Fintype

/-- The local part of a column. -/
@[ext]
structure Loc (k : ℕ) where
  w : Fin k → Option Bool
  wh : Fin k → Bool
  i : Option (Option Bool)
  ih : Bool

/-- A column (a tile other than a wall). -/
@[ext]
structure NW (k : ℕ) (State : Type) where
  w : Fin k → Option Bool
  wh : Fin k → Bool
  i : Option (Option Bool)
  ih : Bool
  sit : Sit k State
  deriving DecidableEq, Fintype

/-- The local part of a column. -/
def NW.loc {k : ℕ} {State : Type} (nw : NW k State) : Loc k := ⟨nw.w, nw.wh, nw.i, nw.ih⟩

/-- Tiles: `none` is the wall. -/
abbrev Tile (k : ℕ) (State : Type) := Option (NW k State)

variable {k : ℕ} {State : Type}

/-- Whether the head of tape `i` is on the tile. -/
def hd (t : Tile k State) (i : Fin k) : Bool := match t with | some nt => nt.wh i | none => false
/-- Whether the input head is on the tile. -/
def ihd (t : Tile k State) : Bool := match t with | some nt => nt.ih | none => false
/-- Whether the tile is within the input tape. -/
def inR (t : Tile k State) : Bool := match t with | some nt => nt.i.isSome | none => false

/-- The local part of a column after an action, or `none` if a head would enter a wall. -/
def locNext (a : Action k Bool State) (l : Tile k State) (m : NW k State) (r : Tile k State) :
    Option (Loc k) :=
  if (∃ i, (m.wh i = true ∧ (a.workTapes i).2 = -1 ∧ l = none) ∨
      (m.wh i = true ∧ (a.workTapes i).2 = 1 ∧ r = none)) then none
  else some ⟨fun i => if m.wh i then ((a.workTapes i).1).getD (m.w i) else m.w i,
    fun i => (hd l i && decide ((a.workTapes i).2 = 1)) || (m.wh i && decide ((a.workTapes i).2 = 0))
      || (hd r i && decide ((a.workTapes i).2 = -1)),
    m.i,
    (ihd l && decide (a.inputTape = 1) && m.i.isSome) ||
      (m.ih && (decide (a.inputTape = 0) || (decide (a.inputTape = -1) && !inR l) ||
        (decide (a.inputTape = 1) && !inR r))) ||
      (ihd r && decide (a.inputTape = -1) && m.i.isSome)⟩

variable [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- The vertical constraint: the column `m'` below `m`, between `l` and `r`. -/
def VertOK (l m r m' : Tile k State) : Prop :=
  match m with
  | none => True
  | some nm => match m' with
    | none => False
    | some nm' => match nm.sit.st with
      | none => nm' = nm
      | some q =>
        locNext (tm.tr q nm.sit.inR nm.sit.wR) l nm r = some nm'.loc ∧
        nm'.sit.st = (tm.tr q nm.sit.inR nm.sit.wR).state ∧
        nm'.sit.out = nm.sit.out.app (tm.tr q nm.sit.inR nm.sit.wR).output

/-- The constraint on a single tile: the symbols under the heads are those of the situation. -/
def CellOK (t : Tile k State) : Prop :=
  match t with
  | none => True
  | some nt => (∀ i, nt.wh i = true → nt.w i = nt.sit.wR i) ∧ (nt.ih = true → nt.i = some nt.sit.inR)

/-- The horizontal constraint: neighbouring columns have the same situation. -/
def PairOK (t t' : Tile k State) : Prop :=
  match t, t' with
  | some a, some b => a.sit = b.sit
  | _, _ => True

/-- Accepting tiles: halted with output `[false]`. -/
def AccOK (t : Tile k State) : Prop :=
  match t with
  | some nt => nt.sit.st = none ∧ nt.sit.out = .o false
  | none => False

/-! ## The tiles of a configuration -/

variable {x : List Bool}

/-- The situation of a configuration. -/
def sitOf (cfg : Cfg k Bool State x) : Sit k State :=
  ⟨cfg.state, cfg.inputSymbol, cfg.workTapeSymbols, OV.ofList cfg.output⟩

/-- The column `c` of a configuration: work position `z` is column `z + Z0`, and input position
`p` is column `p + Z0 - 1`. -/
def nwAt (Z0 : ℕ) (cfg : Cfg k Bool State x) (c : ℕ) : NW k State where
  w i := cfg.workTapes i ((c : ℤ) - Z0)
  wh i := decide (cfg.workTapePos i = (c : ℤ) - Z0)
  i := if Z0 - 1 ≤ c ∧ c ≤ Z0 + x.length then some (inputAt x (c + 1 - Z0)) else none
  ih := decide (cfg.inputPos.val + (Z0 - 1) = c)
  sit := sitOf cfg

/-- The tile at column `c` of a row of width `W`. -/
def tileAt (W Z0 : ℕ) (cfg : Cfg k Bool State x) (c : ℕ) : Tile k State :=
  if c = 0 ∨ W ≤ c + 1 then none else some (nwAt Z0 cfg c)

/-- All heads on inner columns. -/
def InWin (W Z0 : ℕ) (cfg : Cfg k Bool State x) : Prop :=
  ∀ i, 1 ≤ cfg.workTapePos i + Z0 ∧ cfg.workTapePos i + Z0 + 2 ≤ W

section Lemmas

variable {W Z0 : ℕ}

omit [Fintype State] [DecidableEq State] in
theorem hd_tileAt {cfg : Cfg k Bool State x} (hw : InWin W Z0 cfg) (c : ℕ) (i : Fin k) :
    hd (tileAt W Z0 cfg c) i = decide (cfg.workTapePos i = (c : ℤ) - Z0) := by
  unfold tileAt
  split
  · rename_i h
    have := hw i
    simp only [hd]
    symm; rw [decide_eq_false_iff_not]; omega
  · rfl

variable (hZ : 2 ≤ Z0) (hZW : Z0 + x.length + 2 ≤ W)
include hZ hZW

omit [Fintype State] [DecidableEq State] in
theorem ihd_tileAt (cfg : Cfg k Bool State x) (c : ℕ) :
    ihd (tileAt W Z0 cfg c) = decide (cfg.inputPos.val + (Z0 - 1) = c) := by
  unfold tileAt
  split
  · rename_i h
    have := cfg.inputPos.isLt
    simp only [ihd]
    symm; rw [decide_eq_false_iff_not]; omega
  · rfl

omit [Fintype State] [DecidableEq State] in
theorem inR_tileAt (cfg : Cfg k Bool State x) (c : ℕ) :
    inR (tileAt W Z0 cfg c) = decide (Z0 - 1 ≤ c ∧ c ≤ Z0 + x.length) := by
  unfold tileAt
  split
  · rename_i h
    simp only [inR]
    symm; rw [decide_eq_false_iff_not]; omega
  · simp only [inR, nwAt]
    split <;> simp_all

end Lemmas

omit [Fintype State] [DecidableEq State] in
theorem tileAt_eq_none_iff {W Z0 : ℕ} (cfg : Cfg k Bool State x) (c : ℕ) :
    tileAt W Z0 cfg c = none ↔ c = 0 ∨ W ≤ c + 1 := by
  unfold tileAt; split <;> simp_all

section Step

variable {W Z0 : ℕ} (hZ : 2 ≤ Z0) (hZW : Z0 + x.length + 2 ≤ W)
include hZ hZW

theorem loc_step (cfg : Cfg k Bool State x) (q : State) (hq : cfg.state = some q)
    (hw : InWin W Z0 cfg) (hw' : InWin W Z0 (tm.step cfg)) (c : ℕ) (hc1 : 1 ≤ c)
    (hc2 : c + 2 ≤ W) :
    locNext (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (tileAt W Z0 cfg (c - 1))
      (nwAt Z0 cfg c) (tileAt W Z0 cfg (c + 1)) = some (nwAt Z0 (tm.step cfg) c).loc := by
  set a := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with ha
  have hs : tm.step cfg = a.apply cfg := MultiTapeTM.step_of_state hq
  have hpos : ∀ i, (tm.step cfg).workTapePos i = cfg.workTapePos i + ((a.workTapes i).2 : ℤ) := by
    intro i; rw [hs]; rfl
  unfold locNext
  rw [if_neg]
  · congr 1
    ext1
    · funext i
      dsimp only
      simp only [nwAt, NW.loc]
      rw [hs, Action.apply_workTapes_eq_ite]
      by_cases h : cfg.workTapePos i = (c : ℤ) - Z0
      · simp [h]
      · have h' : ((c : ℤ) - Z0) ≠ cfg.workTapePos i := fun e => h e.symm
        simp [h, h']
    · funext i
      dsimp only
      rw [hd_tileAt hw, hd_tileAt hw]
      simp only [nwAt, NW.loc, hpos]
      have hc1' : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      rw [hc1']
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      generalize (a.workTapes i).2 = d
      cases d <;> simp [SignType.cast] <;> omega
    · rfl
    · dsimp only
      rw [ihd_tileAt hZ hZW, ihd_tileAt hZ hZW, inR_tileAt hZ hZW, inR_tileAt hZ hZW]
      simp only [nwAt, NW.loc]
      rw [hs]
      simp only [Action.apply_inputPos]
      have hv := val_moveInputPos_eq cfg.inputPos a.inputTape
      have hlt := cfg.inputPos.isLt
      apply Bool.eq_iff_iff.2
      have hsome : ∀ (P : Prop) [Decidable P] (o : Option Bool),
          (if P then some o else none).isSome = decide P := by
        intro P _ o; by_cases h : P <;> simp [h]
      simp only [hsome, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      generalize a.inputTape = d at hv ⊢
      cases d <;> simp [SignType.cast] at hv ⊢ <;> omega
  · rintro ⟨i, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
    · rw [tileAt_eq_none_iff] at h3
      have := hw' i
      rw [hpos, h2] at this
      simp only [nwAt, decide_eq_true_eq] at h1
      simp only [SignType.coe_neg_one] at this
      omega
    · rw [tileAt_eq_none_iff] at h3
      have := hw' i
      rw [hpos, h2] at this
      simp only [nwAt, decide_eq_true_eq] at h1
      simp only [SignType.coe_one] at this
      omega

end Step

section Rows

variable {W Z0 : ℕ}

/-- The row of a configuration. -/
def encRow (W Z0 : ℕ) (cfg : Cfg k Bool State x) : List (Tile k State) :=
  (List.range W).map (tileAt W Z0 cfg)

theorem encRow_getElem? (cfg : Cfg k Bool State x) (c : ℕ) :
    (encRow W Z0 cfg)[c]? = if c < W then some (tileAt W Z0 cfg c) else none := by
  unfold encRow
  split
  · rename_i h; simp [h]
  · rename_i h; rw [List.getElem?_eq_none (by simp; omega)]

theorem tileAt_inner (cfg : Cfg k Bool State x) {c : ℕ} (h1 : 1 ≤ c) (h2 : c + 2 ≤ W) :
    tileAt W Z0 cfg c = some (nwAt Z0 cfg c) := by
  unfold tileAt; rw [if_neg (by omega)]

omit [Fintype State] [DecidableEq State] in
theorem cellOK_tileAt (hZ : 1 ≤ Z0) (cfg : Cfg k Bool State x) (c : ℕ) :
    CellOK (tileAt W Z0 cfg c) := by
  unfold tileAt
  split
  · trivial
  · refine ⟨fun i h => ?_, fun h => ?_⟩
    · simp only [nwAt, decide_eq_true_eq] at h
      simp only [nwAt, sitOf, Cfg.workTapeSymbols, ← h]
    · simp only [nwAt, decide_eq_true_eq] at h
      have hlt := cfg.inputPos.isLt
      simp only [nwAt, sitOf]
      rw [if_pos (by omega), Cfg.inputSymbol_eq_inputAt]
      congr 2; omega

omit [Fintype State] [DecidableEq State] in
theorem pairOK_tileAt (cfg : Cfg k Bool State x) (c c' : ℕ) :
    PairOK (tileAt W Z0 cfg c) (tileAt W Z0 cfg c') := by
  unfold tileAt
  split <;> split <;> simp [PairOK, nwAt]

variable (hZ : 2 ≤ Z0) (hZW : Z0 + x.length + 2 ≤ W)
include hZ hZW

theorem vert_complete (cfg : Cfg k Bool State x) (hw : InWin W Z0 cfg)
    (hw' : InWin W Z0 (tm.step cfg)) (c : ℕ) (hc : c + 3 ≤ W) :
    VertOK tm (tileAt W Z0 cfg c) (tileAt W Z0 cfg (c + 1)) (tileAt W Z0 cfg (c + 2))
      (tileAt W Z0 (tm.step cfg) (c + 1)) := by
  rw [tileAt_inner (c := c + 1) cfg (by omega) (by omega),
    tileAt_inner (c := c + 1) (tm.step cfg) (by omega) (by omega)]
  cases hq : cfg.state with
  | none =>
    have hst : (nwAt Z0 cfg (c + 1)).sit.st = none := hq
    simp only [VertOK, hst]
    rw [MultiTapeTM.step_of_halt hq]
  | some q =>
    have hst : (nwAt Z0 cfg (c + 1)).sit.st = some q := hq
    simp only [VertOK, hst]
    have hs : tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
      MultiTapeTM.step_of_state hq
    refine ⟨?_, by rw [hs]; rfl, by rw [hs]; exact (OV.ofList_append _ _)⟩
    exact loc_step tm hZ hZW cfg q hq hw hw' (c + 1) (by omega) (by omega)

/-- A row satisfying the constraints below the row of a configuration is the row of the next
configuration. -/
theorem vert_sound (cfg : Cfg k Bool State x) (hw : InWin W Z0 cfg)
    (hw' : InWin W Z0 (tm.step cfg)) (r' : List (Tile k State)) (hlen : r'.length = W)
    (h0 : r'[0]? = some none) (h1 : r'[W - 1]? = some none)
    (hnw : ∀ c t, 0 < c → c < W - 1 → r'[c]? = some t → t ≠ none)
    (hcell : ∀ t ∈ r', CellOK t)
    (hpair : ∀ c t t', r'[c]? = some t → r'[c + 1]? = some t' → PairOK t t')
    (hvert : ∀ c m', c + 3 ≤ W → r'[c + 1]? = some m' →
      VertOK tm (tileAt W Z0 cfg c) (tileAt W Z0 cfg (c + 1)) (tileAt W Z0 cfg (c + 2)) m') :
    r' = encRow W Z0 (tm.step cfg) := by
  -- the inner columns of `r'`
  have hinner : ∀ c, 1 ≤ c → c + 2 ≤ W → ∃ nm, r'[c]? = some (some nm) := by
    intro c hc1 hc2
    obtain ⟨t, ht⟩ : ∃ t, r'[c]? = some t := ⟨r'[c]'(by omega), by simp⟩
    have := hnw c t (by omega) (by omega) ht
    obtain ⟨nm, rfl⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨nm, ht⟩
  -- they all have the same situation
  obtain ⟨n1, hn1⟩ := hinner 1 le_rfl (by omega)
  have hsit : ∀ c, 1 ≤ c → c + 2 ≤ W → ∀ nm, r'[c]? = some (some nm) → nm.sit = n1.sit := by
    intro c hc1 hc2
    induction c with
    | zero => omega
    | succ c ih =>
      intro nm hnm
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [hn1] at hnm; cases hnm; rfl
      · obtain ⟨nm0, hnm0⟩ := hinner c hc (by omega)
        have := hpair c _ _ hnm0 hnm
        simp only [PairOK] at this
        rw [← this]; exact ih hc (by omega) nm0 hnm0
  -- each inner column, from the vertical constraint
  have hcol : ∀ c, 1 ≤ c → c + 2 ≤ W → ∀ nm', r'[c]? = some (some nm') →
      nm'.loc = (nwAt Z0 (tm.step cfg) c).loc ∧ nm'.sit.st = (tm.step cfg).state ∧
        nm'.sit.out = OV.ofList (tm.step cfg).output := by
    intro c hc1 hc2 nm' hnm'
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hv := hvert c' _ (by omega) hnm'
    rw [tileAt_inner (c := c' + 1) cfg (by omega) (by omega)] at hv
    cases hq : cfg.state with
    | none =>
      have hst : (nwAt Z0 cfg (c' + 1)).sit.st = none := hq
      simp only [VertOK, hst] at hv
      subst hv
      rw [MultiTapeTM.step_of_halt hq]
      exact ⟨rfl, rfl, rfl⟩
    | some q =>
      have hst : (nwAt Z0 cfg (c' + 1)).sit.st = some q := hq
      simp only [VertOK, hst] at hv
      obtain ⟨hl, hst, hout⟩ := hv
      have hs : tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
        MultiTapeTM.step_of_state hq
      have hloc := loc_step tm hZ hZW cfg q hq hw hw' (c' + 1) (by omega) (by omega)
      have : some nm'.loc = some (nwAt Z0 (tm.step cfg) (c' + 1)).loc := by
        rw [← hl]; exact hloc
      refine ⟨Option.some.inj this, by rw [hst, hs]; rfl,
        by rw [hout, hs]; exact (OV.ofList_append _ _).symm⟩
  -- the situation of the inner columns is that of the next configuration
  have hsit1 : n1.sit = sitOf (tm.step cfg) := by
    obtain ⟨-, hst, hout⟩ := hcol 1 le_rfl (by omega) n1 hn1
    have hwR : n1.sit.wR = (tm.step cfg).workTapeSymbols := by
      funext i
      have hwi := hw' i
      set ci := ((tm.step cfg).workTapePos i + Z0).toNat with hci
      obtain ⟨nm, hnm⟩ := hinner ci (by omega) (by omega)
      obtain ⟨hl, -, -⟩ := hcol ci (by omega) (by omega) nm hnm
      have hwh : nm.wh i = true := by
        have := congrArg (fun L => Loc.wh L i) hl
        simp only [NW.loc, nwAt] at this
        rw [this]; simp; omega
      have hw := congrArg (fun L => Loc.w L i) hl
      simp only [NW.loc, nwAt] at hw
      have hc := (hcell _ (List.mem_of_getElem? hnm)).1 i hwh
      rw [← hsit ci (by omega) (by omega) nm hnm, ← hc, hw]
      simp only [Cfg.workTapeSymbols]
      congr 1; omega
    have hinR : n1.sit.inR = (tm.step cfg).inputSymbol := by
      have hlt := (tm.step cfg).inputPos.isLt
      set ci := (tm.step cfg).inputPos.val + (Z0 - 1) with hci
      obtain ⟨nm, hnm⟩ := hinner ci (by omega) (by omega)
      obtain ⟨hl, -, -⟩ := hcol ci (by omega) (by omega) nm hnm
      have hih : nm.ih = true := by
        have := congrArg Loc.ih hl
        simp only [NW.loc, nwAt] at this
        rw [this]; simp [hci]
      have hi := congrArg Loc.i hl
      simp only [NW.loc, nwAt] at hi
      have hc := (hcell _ (List.mem_of_getElem? hnm)).2 hih
      rw [hc, if_pos (by omega)] at hi
      rw [← hsit ci (by omega) (by omega) nm hnm, Option.some.inj hi, Cfg.inputSymbol_eq_inputAt]
      congr 1; omega
    rcases n1 with ⟨w, wh, i, ih, ⟨st, inR', wR, out⟩⟩
    simp only at hst hout hwR hinR
    simp only [sitOf, hst, hout, hwR, hinR]
  apply List.ext_getElem?
  intro c
  rw [encRow_getElem?]
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [if_pos (by omega), h0]; rfl
  rcases Nat.lt_or_ge c (W - 1) with hc1 | hc1
  · rw [if_pos (by omega), tileAt_inner _ (by omega) (by omega)]
    obtain ⟨nm, hnm⟩ := hinner c (by omega) (by omega)
    rw [hnm]
    obtain ⟨hl, -, -⟩ := hcol c (by omega) (by omega) nm hnm
    congr 1
    have hs := hsit c (by omega) (by omega) nm hnm
    rw [hsit1] at hs
    simp only [NW.loc, Loc.mk.injEq] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hl
    exact congrArg some (NW.ext h1 h2 h3 h4 hs)
  · rcases Nat.lt_or_ge c W with hc2 | hc2
    · have : c = W - 1 := by omega
      subst this
      rw [if_pos hc2, h1]
      unfold tileAt; rw [if_pos (by omega)]
    · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]

end Rows

end Proof.TM
