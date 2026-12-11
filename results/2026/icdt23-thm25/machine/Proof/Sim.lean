import Mathlib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Configurations of a multi-tape machine, column by column

A configuration of a machine with `k` work tapes on an input `x` is cut into `N = 2 * H`
*columns* `z < N`. Column `z` holds the input cell at input position `z` (when `z ≤ |x| + 1`), the
work cells at position `posOf H z` (`z` for `z < H`, `z - N` otherwise) and flags telling which
heads are there. The control state and a summary of the output are copied into every column.

One step of the machine is computed column by column (`colOf_step`): the new column `z` is a
function `upd` of the old columns `z - 1`, `z`, `z + 1` (cyclically) and of the columns under the
heads, as long as the work heads stay away from the cyclic boundary.
-/

namespace Proof

open Turing

/-- A summary of the output tape: empty, exactly `[true]`, or anything else. -/
inductive OutV
  | empty
  | one
  | other
  deriving DecidableEq

instance : Fintype OutV := ⟨{OutV.empty, OutV.one, OutV.other}, fun x => by cases x <;> simp⟩

namespace OutV

/-- The summary of an output word. -/
def ofList : List Bool → OutV
  | [] => empty
  | [true] => one
  | _ => other

/-- The summary after emitting an optional symbol. -/
def push : OutV → Option Bool → OutV
  | o, none => o
  | empty, some true => one
  | _, some _ => other

theorem ofList_append (l : List Bool) (o : Option Bool) :
    ofList (l ++ o.toList) = push (ofList l) o := by
  rcases o with _ | b
  · simp [push]
  · match l, b with
    | [], true => rfl
    | [], false => rfl
    | [true], _ => simp [ofList, push]
    | [false], _ => simp [ofList, push]
    | _ :: _ :: _, _ => simp [ofList, push]

theorem ofList_eq_one {l : List Bool} : ofList l = one ↔ l = [true] := by
  match l with
  | [] => simp [ofList]
  | [true] => simp [ofList]
  | [false] => simp [ofList]
  | _ :: _ :: _ => simp [ofList]

end OutV

/-- The contents of a column. -/
@[ext]
structure ColVal (k : ℕ) (State : Type) where
  inSym : Option Bool
  isL : Bool
  isR : Bool
  inHead : Bool
  cells : Fin k → Option Bool
  heads : Fin k → Bool
  state : Option State
  out : OutV

namespace ColVal

variable {k : ℕ} {State : Type}

/-- Columns as tuples. -/
def equiv : ColVal k State ≃
    (Option Bool × Bool × Bool × Bool) × ((Fin k → Option Bool) × (Fin k → Bool)) ×
      (Option State × OutV) where
  toFun v := ((v.inSym, v.isL, v.isR, v.inHead), (v.cells, v.heads), (v.state, v.out))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype State] : Fintype (ColVal k State) := Fintype.ofEquiv _ equiv.symm

noncomputable instance : DecidableEq (ColVal k State) := Classical.decEq _

end ColVal

variable {k : ℕ} {State : Type}

/-- The work-tape position of column `z`, for `2 * H` columns. -/
def posOf (H z : ℕ) : ℤ := if z < H then (z : ℤ) else (z : ℤ) - 2 * H

/-- The cyclic left neighbour of a column, for `N` columns. -/
def decC (N z : ℕ) : ℕ := if z = 0 then N - 1 else z - 1

/-- The cyclic right neighbour of a column, for `N` columns. -/
def incC (N z : ℕ) : ℕ := if z + 1 = N then 0 else z + 1

/-- The column of a work-tape position, for `2 * H` columns. -/
def colIdx (H : ℕ) (p : ℤ) : ℕ := if 0 ≤ p then p.toNat else (p + 2 * H).toNat

theorem posOf_colIdx {H : ℕ} {p : ℤ} (hp : |p| < H) : posOf H (colIdx H p) = p := by
  rw [abs_lt] at hp
  unfold posOf colIdx
  split_ifs <;> omega

theorem colIdx_lt {H : ℕ} {p : ℤ} (hp : |p| < H) : colIdx H p < 2 * H := by
  rw [abs_lt] at hp
  unfold colIdx
  split_ifs <;> omega

/-- The column `z` of a configuration, for `2 * H` columns. -/
def colOf (H : ℕ) {x : List Bool} (cfg : Cfg k Bool State x) (z : ℕ) : ColVal k State where
  inSym := inputAt x z
  isL := decide (z = 0)
  isR := decide (z = x.length + 1)
  inHead := decide (cfg.inputPos.val = z)
  cells j := cfg.workTapes j (posOf H z)
  heads j := decide (cfg.workTapePos j = posOf H z)
  state := cfg.state
  out := OutV.ofList cfg.output

@[simp] theorem colOf_state (H : ℕ) {x : List Bool} (cfg : Cfg k Bool State x) (z : ℕ) :
    (colOf H cfg z).state = cfg.state := rfl

/-- The new contents of a column, from the columns under the input head (`vin`) and the work
heads (`vs`), and the old contents of the column (`vC`) and of its neighbours (`vL`, `vR`). -/
noncomputable def upd (tm : MultiTapeTM k Bool State) (vin : ColVal k State)
    (vs : Fin k → ColVal k State) (vL vC vR : ColVal k State) : ColVal k State :=
  match vC.state with
  | none => vC
  | some q =>
    let act := tm.tr q vin.inSym (fun j => (vs j).cells j)
    { inSym := vC.inSym
      isL := vC.isL
      isR := vC.isR
      inHead := (vL.inHead && decide (act.inputTape = 1) && !vL.isR) ||
        (vC.inHead && (decide (act.inputTape = 0) || (decide (act.inputTape = -1) && vC.isL) ||
          (decide (act.inputTape = 1) && vC.isR))) ||
        (vR.inHead && decide (act.inputTape = -1) && !vR.isL)
      cells := fun j => if vC.heads j then ((act.workTapes j).1).getD (vC.cells j) else vC.cells j
      heads := fun j => (vL.heads j && decide ((act.workTapes j).2 = 1)) ||
        (vC.heads j && decide ((act.workTapes j).2 = 0)) ||
        (vR.heads j && decide ((act.workTapes j).2 = -1))
      state := act.state
      out := vC.out.push act.output }

theorem signType_cases (d : SignType) : d = 0 ∨ d = -1 ∨ d = 1 := by
  rcases d with _ | _ | _ <;> simp

/-- **One step, column by column.** -/
theorem colOf_step (tm : MultiTapeTM k Bool State) {x : List Bool} (H : ℕ)
    (cfg : Cfg k Bool State x) (hn : x.length + 2 < H)
    (hpos : ∀ j, |cfg.workTapePos j| + 2 ≤ H) {z : ℕ} (hz : z < 2 * H) (zi : ℕ)
    (zs : Fin k → ℕ) (hin : (colOf H cfg zi).inHead = true)
    (hhd : ∀ j, (colOf H cfg (zs j)).heads j = true) :
    colOf H (tm.step cfg) z =
      upd tm (colOf H cfg zi) (fun j => colOf H cfg (zs j)) (colOf H cfg (decC (2 * H) z))
        (colOf H cfg z) (colOf H cfg (incC (2 * H) z)) := by
  rcases hq : cfg.state with _ | q
  · rw [MultiTapeTM.step_of_halt hq]
    simp only [upd, colOf_state, hq]
  · have hzi : cfg.inputPos.val = zi := by simpa [colOf] using hin
    have hzs : ∀ j, cfg.workTapePos j = posOf H (zs j) := fun j => by simpa [colOf] using hhd j
    have hsym : (colOf H cfg zi).inSym = cfg.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt, hzi]
      rfl
    have hwork : (fun j => (colOf H cfg (zs j)).cells j) = cfg.workTapeSymbols := by
      funext j
      simp only [colOf, Cfg.workTapeSymbols, hzs j]
    rw [MultiTapeTM.step_of_state hq]
    simp only [upd, colOf_state, hq, hsym, hwork]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact
    have hp := cfg.inputPos.isLt
    ext
    · rfl
    · rfl
    · rfl
    · -- the input head
      dsimp only
      rw [Bool.eq_iff_iff]
      simp only [colOf, Action.apply_inputPos, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [val_moveInputPos_eq_moveInputPosNat]
      unfold moveInputPosNat decC incC
      rcases signType_cases act.inputTape with h | h | h <;> rw [h] <;>
        simp only [SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
        split_ifs <;> simp <;> omega
    · -- the work cells
      rename_i j
      dsimp only
      simp only [colOf, Action.apply_workTapes_eq_ite, decide_eq_true_eq]
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
    · -- the work heads
      rename_i j
      have hj := hpos j
      have hj1 := le_abs_self (cfg.workTapePos j)
      have hj2 := neg_abs_le (cfg.workTapePos j)
      dsimp only
      rw [Bool.eq_iff_iff]
      simp only [colOf, Action.apply_workTapePos, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      unfold posOf decC incC
      rcases signType_cases (act.workTapes j).2 with h | h | h <;> rw [h] <;>
        simp only [SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
        split_ifs <;> simp <;> omega
    · rfl
    · simp only [colOf, Action.apply_output, OutV.ofList_append]

end Proof
