import Proof.Tiling.Main
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Tiles for the runs of a multi-tape machine

A row of the tiling is a configuration of the machine. Cell `a` of a row of width `W = 2 c`
stands for the work-tape cell `a - c` of every work tape and for the input position `a - c`.
Each tile carries a copy of the global data (state, symbols read, view of the output), the
contents of its cell and which heads are on it, and which heads are on its two neighbours.
-/

set_option linter.unusedSectionVars false

namespace ProofMachine

open Turing ProofTiling

/-- Symbols of the input track. -/
inductive ISym where
  | out
  | lend
  | rend
  | inner (b : Bool)
  deriving DecidableEq, Fintype

/-- The symbol read on an input track cell. -/
def ISym.read : ISym → Option Bool
  | .inner b => some b
  | _ => none

/-- The tiles. -/
@[ext] structure Letter (k : ℕ) (State : Type) where
  st : Option State
  inR : Option Bool
  rd : Fin k → Option Bool
  ov : OutView
  isym : ISym
  ifl : Bool
  iflL : Bool
  iflR : Bool
  cnt : Fin k → Option Bool
  fl : Fin k → Bool
  flL : Fin k → Bool
  flR : Fin k → Bool

variable {k : ℕ} {State : Type}

/-- Tiles as tuples. -/
def Letter.equiv : Letter k State ≃ (Option State × Option Bool × (Fin k → Option Bool) × OutView ×
    ISym × Bool × Bool × Bool × (Fin k → Option Bool) × (Fin k → Bool) × (Fin k → Bool) ×
    (Fin k → Bool)) where
  toFun σ := (σ.st, σ.inR, σ.rd, σ.ov, σ.isym, σ.ifl, σ.iflL, σ.iflR, σ.cnt, σ.fl, σ.flL, σ.flR)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype State] [DecidableEq State] : Fintype (Letter k State) :=
  Fintype.ofEquiv _ Letter.equiv.symm

noncomputable instance : DecidableEq (Letter k State) := Classical.decEq _

section Sys

variable [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- Local consistency of a tile: the symbols read are those under the heads. -/
def Ok (σ : Letter k State) : Prop :=
  (∀ i, σ.fl i = true → σ.rd i = σ.cnt i) ∧ (σ.ifl = true → σ.inR = σ.isym.read)

/-- The next state. -/
noncomputable def nst (σ : Letter k State) : Option State :=
  match σ.st with
  | none => none
  | some q => (tm.tr q σ.inR σ.rd).state

/-- The next output view. -/
noncomputable def nov (σ : Letter k State) : OutView :=
  match σ.st with
  | none => σ.ov
  | some q => σ.ov.push (tm.tr q σ.inR σ.rd).output

/-- Whether the input head is on the cell after the step. -/
noncomputable def nifl (σ : Letter k State) : Bool :=
  match σ.st with
  | none => σ.ifl
  | some q =>
    let d := (tm.tr q σ.inR σ.rd).inputTape
    decide ((σ.iflL = true ∧ d = .pos ∧ σ.isym ≠ .out) ∨
      (σ.ifl = true ∧ (d = 0 ∨ (d = .neg ∧ σ.isym = .lend) ∨ (d = .pos ∧ σ.isym = .rend))) ∨
      (σ.iflR = true ∧ d = .neg ∧ σ.isym ≠ .out))

/-- The cell contents after the step. -/
noncomputable def ncnt (σ : Letter k State) (i : Fin k) : Option Bool :=
  match σ.st with
  | none => σ.cnt i
  | some q => if σ.fl i = true then ((tm.tr q σ.inR σ.rd).workTapes i).1.getD (σ.cnt i)
      else σ.cnt i

/-- Whether a work head is on the cell after the step. -/
noncomputable def nfl (σ : Letter k State) (i : Fin k) : Bool :=
  match σ.st with
  | none => σ.fl i
  | some q =>
    let d := ((tm.tr q σ.inR σ.rd).workTapes i).2
    decide ((σ.flL i = true ∧ d = .pos) ∨ (σ.fl i = true ∧ d = 0) ∨ (σ.flR i = true ∧ d = .neg))

/-- The vertical relation: the own part of the lower tile is the successor of the upper tile. -/
def V (σ σ' : Letter k State) : Prop :=
  σ'.st = nst tm σ ∧ σ'.ov = nov tm σ ∧ σ'.isym = σ.isym ∧ σ'.ifl = nifl tm σ ∧
    σ'.cnt = ncnt tm σ ∧ σ'.fl = nfl tm σ

/-- The horizontal relation. -/
def H (σ σ' : Letter k State) : Prop :=
  Ok σ ∧ Ok σ' ∧ σ.st = σ'.st ∧ σ.inR = σ'.inR ∧ σ.rd = σ'.rd ∧ σ.ov = σ'.ov ∧
    σ.flR = σ'.fl ∧ σ.iflR = σ'.ifl ∧ σ'.flL = σ.fl ∧ σ'.iflL = σ.ifl

/-- Left border. -/
def EL (σ : Letter k State) : Prop := σ.iflL = false ∧ σ.flL = fun _ => false

/-- Right border. -/
def ER (σ : Letter k State) : Prop := σ.iflR = false ∧ σ.flR = fun _ => false

/-- Halted with output `[false]`. -/
def Acc (σ : Letter k State) : Prop := σ.st = none ∧ σ.ov = OutView.one false

/-- The tile system of the machine. -/
noncomputable def sys : Sys (Letter k State) := ⟨V tm, H, EL, ER, Acc⟩

end Sys

/-! ### Rows of configurations -/

/-- The input track symbol at input position `z`. -/
def isymAt (x : List Bool) (z : ℤ) : ISym :=
  if z = 0 then .lend else if z = x.length + 1 then .rend
  else if 1 ≤ z ∧ z ≤ x.length then .inner (x.getD (z.toNat - 1) false) else .out

/-- The row of a configuration, with offset `c` and width `W`. -/
def rep {x : List Bool} (c W : ℕ) (cfg : Cfg k Bool State x) (a : ℕ) : Letter k State where
  st := cfg.state
  inR := cfg.inputSymbol
  rd := cfg.workTapeSymbols
  ov := OutView.ofList cfg.output
  isym := isymAt x ((a : ℤ) - c)
  ifl := decide ((cfg.inputPos.val : ℤ) = (a : ℤ) - c)
  iflL := decide (1 ≤ a ∧ (cfg.inputPos.val : ℤ) = (a : ℤ) - c - 1)
  iflR := decide (a + 1 < W ∧ (cfg.inputPos.val : ℤ) = (a : ℤ) - c + 1)
  cnt := fun i => cfg.workTapes i ((a : ℤ) - c)
  fl := fun i => decide (cfg.workTapePos i = (a : ℤ) - c)
  flL := fun i => decide (1 ≤ a ∧ cfg.workTapePos i = (a : ℤ) - c - 1)
  flR := fun i => decide (a + 1 < W ∧ cfg.workTapePos i = (a : ℤ) - c + 1)

/-- The tile at relative position `z` of the initial row. -/
def initLetter (q₀ : State) (x : List Bool) (z : ℤ) : Letter k State where
  st := some q₀
  inR := x.head?
  rd := fun _ => none
  ov := .empty
  isym := isymAt x z
  ifl := decide (z = 1)
  iflL := decide (z = 2)
  iflR := decide (z = 0)
  cnt := fun _ => none
  fl := fun _ => decide (z = 0)
  flL := fun _ => decide (z = 1)
  flR := fun _ => decide (z = -1)

/-- The blank tile of the initial row. -/
def blank (q₀ : State) (x : List Bool) : Letter k State := initLetter q₀ x (x.length + 3)

/-- The special part of the initial row, from relative position `-1` to `|x| + 2`. -/
def preL (q₀ : State) (x : List Bool) : List (Letter k State) :=
  (List.range (x.length + 4)).map (fun (j : ℕ) => initLetter q₀ x ((j : ℤ) - 1))

end ProofMachine
