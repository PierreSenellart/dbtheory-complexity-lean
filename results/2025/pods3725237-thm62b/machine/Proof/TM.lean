import Proof.Bridge
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Cslib.Computability.Machines.Turing.MultiTape.Space

/-!
# Encoding runs of a multi-tape machine as rows of cells

Row `t` encodes the configuration after `t` steps: cell `c` holds the input symbol at position
`c - 1` (`0`, `n + 1` are the boundary blanks), the work-tape symbols at position `c - s₀`, the
head marks, and a copy of the control: the state, the output written so far, and the symbols read
by the heads.
-/

namespace Red

open Turing

/-- Content of the input track. -/
inductive InS where
  | out
  | lend
  | rend
  | sym (b : Bool)
  deriving DecidableEq, Fintype

/-- The control copied in every cell. -/
@[ext]
structure Ctrl (k : ℕ) (St : Type) where
  st : Option St
  out : Option Bool
  rdIn : Option Bool
  rdW : Fin k → Option Bool
  deriving DecidableEq, Fintype

/-- A cell. -/
@[ext]
structure Cell (k : ℕ) (St : Type) where
  inS : InS
  inH : Bool
  w : Fin k → Option Bool
  wH : Fin k → Bool
  ctrl : Ctrl k St
  deriving DecidableEq, Fintype

variable {k : ℕ} {St : Type}

/-- The symbol read on the input track. -/
def readIn : InS → Option Bool
  | .sym b => some b
  | _ => none

/-- The input track at cell `c`. -/
def inSAt (x : List Bool) (c : ℕ) : InS :=
  if c = 1 then .lend else if c = x.length + 2 then .rend
  else if 2 ≤ c ∧ c ≤ x.length + 1 then .sym (x.getD (c - 2) false) else .out

theorem inSAt_eq_lend {x : List Bool} {c : ℕ} : inSAt x c = .lend ↔ c = 1 := by
  unfold inSAt; split_ifs <;> simp_all

theorem inSAt_eq_rend {x : List Bool} {c : ℕ} : inSAt x c = .rend ↔ c = x.length + 2 := by
  unfold inSAt; split_ifs <;> simp_all <;> omega

theorem inSAt_eq_out {x : List Bool} {c : ℕ} : inSAt x c = .out ↔ c = 0 ∨ x.length + 2 < c := by
  unfold inSAt; split_ifs <;> simp_all <;> omega

theorem out_eq_inSAt {x : List Bool} {c : ℕ} : InS.out = inSAt x c ↔ c = 0 ∨ x.length + 2 < c := by
  rw [eq_comm, inSAt_eq_out]

/-- The cell `c` of a configuration. -/
def cellOf (s0 : ℕ) {x : List Bool} (cfg : Cfg k Bool St x) (c : ℕ) : Cell k St where
  inS := inSAt x c
  inH := decide (cfg.inputPos.val + 1 = c)
  w i := cfg.workTapes i ((c : ℤ) - s0)
  wH i := decide (cfg.workTapePos i = (c : ℤ) - s0)
  ctrl := ⟨cfg.state, cfg.output.head?, cfg.inputSymbol, cfg.workTapeSymbols⟩

/-- Output written by a step. -/
def OutRel (o : Option Bool) (e : Option Bool) (o' : Option Bool) : Prop :=
  match e with
  | none => o' = o
  | some b => o = none ∧ o' = some b

/-- The new input head mark of the middle cell. -/
def newInH (l m r : Cell k St) (mv : SignType) : Prop :=
  (l.inH = true ∧ mv = .pos ∧ l.inS ≠ .rend) ∨
  (m.inH = true ∧ (mv = .zero ∨ (mv = .neg ∧ m.inS = .lend) ∨ (mv = .pos ∧ m.inS = .rend))) ∨
  (r.inH = true ∧ mv = .neg ∧ r.inS ≠ .lend)

/-- Writing on a work tape. -/
def wr (old : Option Bool) : Option (Option Bool) → Option Bool
  | none => old
  | some s => s

/-- The new work head mark of the middle cell. -/
def newWH (lh mh rh : Bool) (mv : SignType) : Prop :=
  (lh = true ∧ mv = .pos) ∨ (mh = true ∧ mv = .zero) ∨ (rh = true ∧ mv = .neg)

/-- The vertical rule for a given action. -/
def VAct (a : Action k Bool St) (l m r n : Cell k St) : Prop :=
  n.ctrl.st = a.state ∧ OutRel m.ctrl.out a.output n.ctrl.out ∧ n.inS = m.inS ∧
  (n.inH = true ↔ newInH l m r a.inputTape) ∧
  ∀ i, n.w i = (if m.wH i then wr (m.w i) (a.workTapes i).1 else m.w i) ∧
    (n.wH i = true ↔ newWH (l.wH i) (m.wH i) (r.wH i) (a.workTapes i).2)

/-- The local rules of a machine. -/
noncomputable def tmRules (tm : MultiTapeTM k Bool St) : Rules (Cell k St) where
  U γ := (γ.inH = true → γ.inS ≠ .out ∧ γ.ctrl.rdIn = readIn γ.inS) ∧
    ∀ i, γ.wH i = true → γ.ctrl.rdW i = γ.w i
  H γ γ' := γ.ctrl = γ'.ctrl
  D γ := γ.inS = .out ∧ γ.inH = false ∧ ∀ i, γ.w i = none ∧ γ.wH i = false
  V l m r n := ∃ q, m.ctrl.st = some q ∧ VAct (tm.tr q m.ctrl.rdIn m.ctrl.rdW) l m r n
  Fn γ := γ.ctrl.st = none ∧ γ.ctrl.out = some false

/-- Two cells agree except on the symbols read. -/
def Agree (n γ : Cell k St) : Prop :=
  n.inS = γ.inS ∧ n.inH = γ.inH ∧ n.w = γ.w ∧ n.wH = γ.wH ∧ n.ctrl.st = γ.ctrl.st ∧
    n.ctrl.out = γ.ctrl.out

/-! ### One step on cells -/

section Step

variable (tm : MultiTapeTM k Bool St) {x : List Bool} (s0 : ℕ)

theorem inputSymbol_eq_readIn (cfg : Cfg k Bool St x) :
    cfg.inputSymbol = readIn (inSAt x (cfg.inputPos.val + 1)) := by
  have hp := cfg.inputPos.isLt
  unfold Cfg.inputSymbol
  split_ifs with h0 h1
  · rw [h0]; simp [inSAt, readIn]
  · have : cfg.inputPos.val = x.length + 1 := h1
    simp [inSAt, readIn, this]
  · have h0' : cfg.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
    have h1' : cfg.inputPos.val ≠ x.length + 1 := h1
    simp only [inSAt, readIn]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [Option.some.injEq]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1

theorem inH_step {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) {c : ℕ} (hc : 1 ≤ c) :
    ((cellOf s0 (tm.step cfg) c).inH = true ↔
      newInH (cellOf s0 cfg (c - 1)) (cellOf s0 cfg c) (cellOf s0 cfg (c + 1))
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape) := by
  have hp := cfg.inputPos.isLt
  simp only [cellOf, decide_eq_true_eq, newInH, Ne, inSAt_eq_lend, inSAt_eq_rend]
  rw [MultiTapeTM.step_inputPos_of_state hq]
  generalize (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape = mv
  have hv := val_moveInputPos_eq cfg.inputPos mv
  generalize moveInputPos cfg.inputPos mv = m at hv ⊢
  rcases mv with _ | _ | _ <;> simp at hv ⊢ <;> omega

theorem w_step {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) (c : ℕ) (i : Fin k) :
    (cellOf s0 (tm.step cfg) c).w i =
      if (cellOf s0 cfg c).wH i then
        wr ((cellOf s0 cfg c).w i) ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1
      else (cellOf s0 cfg c).w i := by
  simp only [cellOf]
  rw [MultiTapeTM.step_workTapes_of_state hq]
  generalize ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 = o
  rcases o with _ | s
  · simp [wr]
  · simp only [wr, Function.update_apply]
    by_cases h : cfg.workTapePos i = (c : ℤ) - s0
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [if_neg (Ne.symm h)]

theorem wH_step {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) {c : ℕ} (hc : 1 ≤ c)
    (i : Fin k) :
    ((cellOf s0 (tm.step cfg) c).wH i = true ↔
      newWH ((cellOf s0 cfg (c - 1)).wH i) ((cellOf s0 cfg c).wH i) ((cellOf s0 cfg (c + 1)).wH i)
        ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2) := by
  simp only [cellOf, decide_eq_true_eq, newWH]
  rw [MultiTapeTM.step_workTapePos_of_state hq]
  generalize ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 = mv
  push_cast [Nat.cast_sub hc]
  rcases mv with _ | _ | _ <;> simp [SignType.cast] <;> omega

theorem st_step {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) (c : ℕ) :
    (cellOf s0 (tm.step cfg) c).ctrl.st = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state := by
  simp only [cellOf]
  rw [MultiTapeTM.step_of_state hq]
  rfl

theorem out_step {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) (c : ℕ) :
    (cellOf s0 (tm.step cfg) c).ctrl.out =
      (cfg.output ++ (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output.toList).head? := by
  simp only [cellOf]
  rw [MultiTapeTM.step_of_state hq]
  rfl

/-- The vertical rule holds on the cells of a step. -/
theorem VAct_cellOf {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) {c : ℕ}
    (hc : 1 ≤ c)
    (hout : ∀ b, (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output = some b → cfg.output = []) :
    VAct (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (cellOf s0 cfg (c - 1)) (cellOf s0 cfg c)
      (cellOf s0 cfg (c + 1)) (cellOf s0 (tm.step cfg) c) := by
  refine ⟨st_step tm s0 hq c, ?_, by simp [cellOf], inH_step tm s0 hq hc, fun i =>
    ⟨w_step tm s0 hq c i, wH_step tm s0 hq hc i⟩⟩
  rw [out_step tm s0 hq c]
  generalize he : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output = e at hout
  rcases e with _ | b
  · simp [OutRel, cellOf]
  · simp [OutRel, cellOf, hout b rfl]

/-- The vertical rule determines the cell below, except for the symbols read. -/
theorem agree_of_VAct {cfg : Cfg k Bool St x} {q : St} (hq : cfg.state = some q) {c : ℕ}
    (hc : 1 ≤ c) {n : Cell k St}
    (h : VAct (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (cellOf s0 cfg (c - 1))
      (cellOf s0 cfg c) (cellOf s0 cfg (c + 1)) n) :
    Agree n (cellOf s0 (tm.step cfg) c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [h3]; simp [cellOf], ?_, funext fun i => ?_, funext fun i => ?_, by
    rw [h1, st_step tm s0 hq c], ?_⟩
  · rw [Bool.eq_iff_iff, h4, inH_step tm s0 hq hc]
  · rw [(h5 i).1, w_step tm s0 hq c i]
  · rw [Bool.eq_iff_iff, (h5 i).2, wH_step tm s0 hq hc i]
  · rw [out_step tm s0 hq c]
    generalize he : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output = e at h2
    rcases e with _ | b
    · simp only [OutRel] at h2; simp [h2, cellOf]
    · simp only [OutRel, cellOf] at h2
      obtain ⟨h2a, h2b⟩ := h2
      rw [h2b, List.head?_eq_none_iff.1 h2a]
      rfl

end Step

end Red
