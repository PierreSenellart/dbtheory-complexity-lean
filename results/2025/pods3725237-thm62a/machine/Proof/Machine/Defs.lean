import Proof.Succinct.Main
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Tables of runs of multi-tape machines

A configuration of a machine with `k` work tapes on an input `w` of length `n` is written as a row
of `2 ^ m` cells. Work tape cell `z` is at address `off + 1 + z`, where `off = 2 ^ (m - 1)`, and
input position `p` (`0` and `n + 1` are the end markers) at address `off + p`. Each cell holds,
for each work tape, its symbol and whether the head is on it, and for the input tape the input
symbol (or an end marker) and whether the input head is on it (`Proof.TM.Cont`). Each letter of
the encoding also holds the global information of the configuration (`Proof.TM.Glob`: state,
output view, symbols read) and the contents of the two neighbouring cells (`Proof.TM.Letter`).
-/

namespace Proof

namespace TM

open Turing

/-- The symbol of the input track. -/
inductive InSym
  | lend
  | rend
  | sym (b : Bool)
  | beyond
  deriving DecidableEq, Fintype

/-- The symbol read on the input track. -/
def InSym.read : InSym → Option Bool
  | sym b => some b
  | _ => none

/-- The contents of a cell. -/
structure Cont (k : ℕ) where
  work : Fin k → Option Bool × Bool
  inp : InSym
  inHd : Bool
  deriving DecidableEq, Fintype

/-- The global information of a configuration. -/
structure Glob (k : ℕ) (State : Type) where
  st : Option State
  out : OutView
  rd : Fin k → Option Bool
  ird : Option Bool
  deriving DecidableEq, Fintype

/-- The letters: global information, the cell and its two neighbours. -/
structure Letter (k : ℕ) (State : Type) where
  g : Glob k State
  l : Option (Cont k)
  c : Cont k
  r : Option (Cont k)
  deriving DecidableEq, Fintype

variable {k : ℕ} {State : Type}

/-- The new contents of a cell after an action. -/
def upd (act : Action k Bool State) (l : Option (Cont k)) (c : Cont k) (r : Option (Cont k)) :
    Cont k where
  work i :=
    (if (c.work i).2 then ((act.workTapes i).1.getD (c.work i).1) else (c.work i).1,
     decide ((∃ x, l = some x ∧ (x.work i).2 = true ∧ (act.workTapes i).2 = 1) ∨
       ((c.work i).2 = true ∧ (act.workTapes i).2 = 0) ∨
       (∃ x, r = some x ∧ (x.work i).2 = true ∧ (act.workTapes i).2 = -1)))
  inp := c.inp
  inHd := decide ((∃ x, l = some x ∧ x.inHd = true ∧ act.inputTape = 1 ∧ x.inp ≠ .rend) ∨
    (c.inHd = true ∧ (act.inputTape = 0 ∨ (act.inputTape = -1 ∧ c.inp = .lend) ∨
      (act.inputTape = 1 ∧ c.inp = .rend))) ∨
    (∃ x, r = some x ∧ x.inHd = true ∧ act.inputTape = -1 ∧ x.inp ≠ .lend))

/-- A head would leave the row. -/
def OffEdge (act : Action k Bool State) (x : Letter k State) : Prop :=
  (x.l = none ∧ ((∃ i, (x.c.work i).2 = true ∧ (act.workTapes i).2 = -1) ∨
      (x.c.inHd = true ∧ act.inputTape = -1 ∧ x.c.inp ≠ .lend))) ∨
  (x.r = none ∧ ((∃ i, (x.c.work i).2 = true ∧ (act.workTapes i).2 = 1) ∨
      (x.c.inHd = true ∧ act.inputTape = 1 ∧ x.c.inp ≠ .rend)))

/-- `y` cannot be below `x`. -/
noncomputable def BadP (tm : MultiTapeTM k Bool State) (x y : Letter k State) : Prop :=
  match x.g.st with
  | none => y.g.st ≠ none ∨ y.g.out ≠ x.g.out ∨ y.c ≠ x.c
  | some q =>
    y.g.st ≠ (tm.tr q x.g.ird x.g.rd).state ∨ y.g.out ≠ x.g.out.push (tm.tr q x.g.ird x.g.rd).output ∨
      y.c ≠ upd (tm.tr q x.g.ird x.g.rd) x.l x.c x.r ∨ OffEdge (tm.tr q x.g.ird x.g.rd) x

/-- The letters whose cell agrees with the symbols read. -/
def ValidL (x : Letter k State) : Prop :=
  (∀ i, (x.c.work i).2 = true → (x.c.work i).1 = x.g.rd i) ∧
    (x.c.inHd = true → x.c.inp.read = x.g.ird)

instance (x : Letter k State) : Decidable (ValidL x) := by unfold ValidL; infer_instance

/-- The input track symbol at input position `p`. -/
def insymAt (w : List Bool) (p : ℕ) : InSym :=
  if p = 0 then .lend else if p = w.length + 1 then .rend else
    if p ≤ w.length then .sym (w.getD (p - 1) false) else .beyond

/-- The initial global information. -/
def g0 (tm : MultiTapeTM k Bool State) (w : List Bool) : Glob k State :=
  ⟨some tm.q₀, .empty, fun _ => none, w.head?⟩

/-- A blank cell. -/
def blankCont : Cont k := ⟨fun _ => (none, false), .beyond, false⟩

/-- The initial cell at input position `p`. -/
def initCont (w : List Bool) (p : ℕ) : Cont k :=
  ⟨fun _ => (none, decide (p = 1)), insymAt w p, decide (p = 1)⟩

section Sys

variable [Fintype State] [DecidableEq State]

/-- All valid letters. -/
noncomputable def cellList : List (Letter k State) := (Finset.univ.filter ValidL).toList

/-- The system of the tables of runs of `tm` on `w`, with `m` address bits. -/
noncomputable abbrev sys (tm : MultiTapeTM k Bool State) (w : List Bool) (m : ℕ) : Sys where
  C := Letter k State
  cells := cellList
  adj x y := decide (x.g = y.g ∧ x.r = some y.c ∧ y.l = some x.c)
  first x := decide (x.l = none)
  last x := decide (x.r = none)
  bad x y := by classical exact decide (BadP tm x y)
  acc x := decide (x.g.st = none ∧ x.g.out = .one false)
  c0 x := decide (x.g = g0 tm w ∧ x.c = blankCont)
  a0 := 2 ^ (m - 1)
  initSets := (List.range (w.length + 2)).map fun p =>
    cellList.filter fun x => decide (x.g = g0 tm w ∧ x.c = initCont w p)
  m := m

end Sys

/-! ### Rows of configurations -/

/-- The input track symbol at address `a`. -/
def inSymAddr (w : List Bool) (off a : ℕ) : InSym := if off ≤ a then insymAt w (a - off) else .beyond

/-- The contents of the cell at address `a`. -/
noncomputable def contOf {w : List Bool} (off : ℕ) (cfg : Cfg k Bool State w) (a : ℕ) : Cont k :=
  ⟨fun i => (cfg.workTapes i ((a : ℤ) - off - 1), decide (cfg.workTapePos i = (a : ℤ) - off - 1)),
    inSymAddr w off a, decide (cfg.inputPos.val + off = a)⟩

/-- The global information of a configuration. -/
def globOf {w : List Bool} (cfg : Cfg k Bool State w) : Glob k State :=
  ⟨cfg.state, OutView.ofList cfg.output, cfg.workTapeSymbols, cfg.inputSymbol⟩

/-- The letter at address `a`. -/
noncomputable def letterOf {w : List Bool} (off W : ℕ) (cfg : Cfg k Bool State w) (a : ℕ) :
    Letter k State :=
  ⟨globOf cfg, if a = 0 then none else some (contOf off cfg (a - 1)), contOf off cfg a,
    if a + 1 < W then some (contOf off cfg (a + 1)) else none⟩

/-- The row of a configuration. -/
noncomputable def rowOf {w : List Bool} (off W : ℕ) (cfg : Cfg k Bool State w) :
    List (Letter k State) :=
  (List.range W).map (letterOf off W cfg)

end TM

end Proof
