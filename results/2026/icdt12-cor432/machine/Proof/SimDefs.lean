import Proof.Enc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Feature

/-!
# A Datalog program simulating a multi-tape machine

For a machine `tm`, an input word `x` and a width `m`, the program `simProg tm m x` derives the
features of the configurations of `tm` on `x` at the times `t < 2 ^ m`, written in binary with
`m` bits (least significant first, bits are the constants `0` and `1`). Work-tape cell `z` is
written as the column `z + 2 ^ m` with `m + 1` bits; the input head position `j` is part of the
predicate symbol. The answer predicate `acc` (of arity `0`) holds iff the machine has halted with
output `[true]` at some time `t < 2 ^ m`.
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type}

/-- The predicate symbols of the program, except those of the input head positions. -/
inductive FSym (k : ℕ) (State : Type) where
  | bit | tzero | tsucc | csucc | cdiff | coff | call | acc
  | st (q : Option State)
  | out (o : OutView)
  | sit (σ : Situation k State)
  | hd (i : Fin k)
  | nhd (i : Fin k)
  | wr (i : Fin k) (s : Option Bool)
  | cl (i : Fin k) (s : Option Bool)
  | inr (a : Option Bool)
  deriving DecidableEq, Fintype

section Syms
variable [Fintype State] [DecidableEq State]

noncomputable def fcode (s : FSym k State) : ℕ := Fintype.equivFin (FSym k State) s

noncomputable def N0 (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] : ℕ :=
  Fintype.card (FSym k State)

theorem fcode_lt (s : FSym k State) : fcode s < N0 k State := (Fintype.equivFin _ s).isLt

theorem fcode_injective : Function.Injective (fcode (k := k) (State := State)) := by
  intro a b h
  exact (Fintype.equivFin _).injective (Fin.ext h)

/-- Arities, for time width `m` and column width `m + 1`. -/
def arityF (m : ℕ) : FSym k State → ℕ
  | .bit => 1
  | .tzero => m
  | .tsucc => 2 * m
  | .csucc => 2 * (m + 1)
  | .cdiff => 2 * (m + 1)
  | .coff => m + 1
  | .call => m + 1
  | .acc => 0
  | .st _ => m
  | .out _ => m
  | .sit _ => m
  | .hd _ => m + (m + 1)
  | .nhd _ => m + (m + 1)
  | .wr _ _ => m
  | .cl _ _ => m + (m + 1)
  | .inr _ => m

noncomputable def symF (m : ℕ) (s : FSym k State) : IdbSym := ⟨fcode s, arityF m s⟩

/-- The symbol of input head position `j`. -/
noncomputable def symInp (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m j : ℕ) :
    IdbSym := ⟨N0 k State + j, m⟩

end Syms

/-! ### Literals -/

/-- The variables `base, …, base + len - 1`. -/
def vblk (base len : ℕ) : List ℕ := (List.range len).map (base + ·)

def tms (vs : List ℕ) : List Term := vs.map Term.var

def eqc (v c : ℕ) : Literal := .eq (.var v) (.const c)

def eqv (u v : ℕ) : Literal := .eq (.var u) (.var v)

section Rules
variable [Fintype State] [DecidableEq State]

noncomputable def atomF (m : ℕ) (s : FSym k State) (vs : List ℕ) : Literal :=
  .idb (symF (k := k) (State := State) m s) (tms vs)

noncomputable def atomI (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (m j : ℕ) (vs : List ℕ) : Literal := .idb (symInp k State m j) (tms vs)

/-- Time variables, next-time variables, column variables and next-column variables. -/
def vT (m : ℕ) : List ℕ := vblk 0 m
def vT' (m : ℕ) : List ℕ := vblk m m
def vC (m : ℕ) : List ℕ := vblk (2 * m) (m + 1)
def vC' (m : ℕ) : List ℕ := vblk (3 * m + 1) (m + 1)

noncomputable def bitAtom (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) (v : ℕ) : Literal := atomF (k := k) (State := State) m .bit [v]

/-- `bit(0)`, `bit(1)`. -/
noncomputable def bitRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : List Rule :=
  [⟨symF (k := k) (State := State) m .bit, [0], [eqc 0 0]⟩,
   ⟨symF (k := k) (State := State) m .bit, [0], [eqc 0 1]⟩]

/-- The all-zero tuple of width `w`. -/
def zeroRule (S : IdbSym) (w : ℕ) : Rule := ⟨S, vblk 0 w, (List.range w).map (fun i => eqc i 0)⟩

/-- Successor of width `w`, one rule for each position of the lowest `0`. -/
noncomputable def succRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) (S : IdbSym) (w : ℕ) : List Rule :=
  (List.range w).map (fun j => ⟨S, vblk 0 (2 * w), (List.range w).flatMap (fun i =>
    if i < j then [eqc i 1, eqc (w + i) 0]
    else if i = j then [eqc i 0, eqc (w + i) 1]
    else [bitAtom k State m i, eqv i (w + i)])⟩)

/-- Different tuples of width `w`. -/
noncomputable def diffRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) (S : IdbSym) (w : ℕ) : List Rule :=
  (List.range w).flatMap (fun j =>
    [⟨S, vblk 0 (2 * w), (List.range (2 * w)).map (bitAtom k State m) ++
      [eqc j 0, eqc (w + j) 1]⟩,
     ⟨S, vblk 0 (2 * w), (List.range (2 * w)).map (bitAtom k State m) ++
      [eqc j 1, eqc (w + j) 0]⟩])

/-- All tuples of bits of width `w`. -/
noncomputable def allRule (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) (S : IdbSym) (w : ℕ) : Rule :=
  ⟨S, vblk 0 w, (List.range w).map (bitAtom k State m)⟩

/-- The column `2 ^ m`, of the origin of the work tapes. -/
noncomputable def offRule (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : Rule :=
  ⟨symF (k := k) (State := State) m .coff, vblk 0 (m + 1),
    (List.range (m + 1)).map (fun i => eqc i (if i = m then 1 else 0))⟩

noncomputable def helperRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : List Rule :=
  bitRules k State m ++
  [zeroRule (symF (k := k) (State := State) m .tzero) m] ++
  succRules k State m (symF (k := k) (State := State) m .tsucc) m ++
  succRules k State m (symF (k := k) (State := State) m .csucc) (m + 1) ++
  diffRules k State m (symF (k := k) (State := State) m .cdiff) (m + 1) ++
  [offRule k State m,
   allRule k State m (symF (k := k) (State := State) m .call) (m + 1)]

/-- Every finite predicate symbol is the head of a rule (a loop). -/
noncomputable def loopRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : List Rule :=
  (Finset.univ : Finset (FSym k State)).toList.map (fun s =>
    ⟨symF (k := k) (State := State) m s, vblk 0 (arityF m s), [atomF (k := k) (State := State) m s (vblk 0 (arityF m s))]⟩)

noncomputable def inpLoopRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m n : ℕ) : List Rule :=
  (List.range (n + 2)).map (fun j => ⟨symInp k State m j, vT m, [atomI k State m j (vT m)]⟩)

/-- The literals moving a column by `d`. -/
noncomputable def mvLits (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : SignType → List Literal
  | .zero => [atomF (k := k) (State := State) m .call (vC m)] ++
      (List.range (m + 1)).map (fun l => eqv (2 * m + l) (3 * m + 1 + l))
  | .pos => [atomF (k := k) (State := State) m .csucc (vC m ++ vC' m)]
  | .neg => [atomF (k := k) (State := State) m .csucc (vC' m ++ vC m)]

noncomputable def tsuccAtom (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : Literal :=
  atomF (k := k) (State := State) m .tsucc (vT m ++ vT' m)

/-- The rules of one situation. -/
noncomputable def sitRules (tm : MultiTapeTM k Bool State) (m n : ℕ) (σ : Situation k State) :
    List Rule :=
  let A := tm.actionOf σ
  [⟨symF (k := k) (State := State) m (.sit σ), vT m, [atomF (k := k) (State := State) m (.st (some σ.1)) (vT m), atomF (k := k) (State := State) m (.inr σ.2.1) (vT m)] ++
      (List.finRange k).map (fun i => atomF (k := k) (State := State) m (.wr i (σ.2.2 i)) (vT m))⟩,
   ⟨symF (k := k) (State := State) m (.st A.state), vT' m, [atomF (k := k) (State := State) m (.sit σ) (vT m), tsuccAtom k State m]⟩] ++
  OutView.all.map (fun o => ⟨symF (k := k) (State := State) m (.out (o.push A.output)), vT' m,
    [atomF (k := k) (State := State) m (.sit σ) (vT m), atomF (k := k) (State := State) m (.out o) (vT m), tsuccAtom k State m]⟩) ++
  (List.range (n + 2)).map (fun j => ⟨symInp k State m (moveInputPosNat n j A.inputTape), vT' m,
    [atomF (k := k) (State := State) m (.sit σ) (vT m), atomI k State m j (vT m), tsuccAtom k State m]⟩) ++
  (List.finRange k).map (fun i => ⟨symF (k := k) (State := State) m (.hd i), vT' m ++ vC' m,
    [atomF (k := k) (State := State) m (.sit σ) (vT m), atomF (k := k) (State := State) m (.hd i) (vT m ++ vC m), tsuccAtom k State m] ++
      mvLits k State m (A.workTapes i).2⟩) ++
  (List.finRange k).flatMap (fun i => Feature.symbols.map (fun s => ⟨symF (k := k) (State := State) m (.cl i ((A.workTapes i).1.getD s)),
    vT' m ++ vC m, [atomF (k := k) (State := State) m (.sit σ) (vT m), atomF (k := k) (State := State) m (.hd i) (vT m ++ vC m),
      atomF (k := k) (State := State) m (.cl i s) (vT m ++ vC m), tsuccAtom k State m]⟩))

/-- The rules not depending on the action. -/
noncomputable def tapeRules (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m : ℕ) : List Rule :=
  (List.finRange k).flatMap (fun i => Feature.symbols.flatMap (fun s =>
    [⟨symF (k := k) (State := State) m (.cl i s), vT' m ++ vC m, [atomF (k := k) (State := State) m (.cl i s) (vT m ++ vC m),
        atomF (k := k) (State := State) m (.nhd i) (vT m ++ vC m), tsuccAtom k State m]⟩,
     ⟨symF (k := k) (State := State) m (.cl i s), vT' m ++ vC m, [atomF (k := k) (State := State) m (.cl i s) (vT m ++ vC m),
        atomF (k := k) (State := State) m (.st none) (vT m), tsuccAtom k State m]⟩,
     ⟨symF (k := k) (State := State) m (.wr i s), vT m, [atomF (k := k) (State := State) m (.hd i) (vT m ++ vC m), atomF (k := k) (State := State) m (.cl i s) (vT m ++ vC m)]⟩])) ++
  (List.finRange k).flatMap (fun i =>
    [⟨symF (k := k) (State := State) m (.nhd i), vT m ++ vC m, [atomF (k := k) (State := State) m (.hd i) (vT m ++ vC' m), atomF (k := k) (State := State) m .cdiff (vC m ++ vC' m)]⟩,
     ⟨symF (k := k) (State := State) m (.hd i), vT' m ++ vC m, [atomF (k := k) (State := State) m (.st none) (vT m), atomF (k := k) (State := State) m (.hd i) (vT m ++ vC m),
        tsuccAtom k State m]⟩,
     ⟨symF (k := k) (State := State) m (.hd i), vT m ++ vC m, [atomF (k := k) (State := State) m .tzero (vT m), atomF (k := k) (State := State) m .coff (vC m)]⟩,
     ⟨symF (k := k) (State := State) m (.cl i none), vT m ++ vC m, [atomF (k := k) (State := State) m .tzero (vT m), atomF (k := k) (State := State) m .call (vC m)]⟩])

/-- Halting, output and the input head. -/
noncomputable def ctrlRules (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) : List Rule :=
  [⟨symF (k := k) (State := State) m (.st none), vT' m, [atomF (k := k) (State := State) m (.st none) (vT m), tsuccAtom k State m]⟩,
   ⟨symF (k := k) (State := State) m (.st (some tm.q₀)), vT m, [atomF (k := k) (State := State) m .tzero (vT m)]⟩,
   ⟨symF (k := k) (State := State) m (.out .empty), vT m, [atomF (k := k) (State := State) m .tzero (vT m)]⟩,
   ⟨symInp k State m 1, vT m, [atomF (k := k) (State := State) m .tzero (vT m)]⟩,
   ⟨symF (k := k) (State := State) m .acc, [], [atomF (k := k) (State := State) m (.st none) (vT m), atomF (k := k) (State := State) m (.out (.one true)) (vT m)]⟩] ++
  OutView.all.map (fun o => ⟨symF (k := k) (State := State) m (.out o), vT' m,
    [atomF (k := k) (State := State) m (.st none) (vT m), atomF (k := k) (State := State) m (.out o) (vT m), tsuccAtom k State m]⟩) ++
  (List.range (x.length + 2)).flatMap (fun j =>
    [⟨symInp k State m j, vT' m, [atomF (k := k) (State := State) m (.st none) (vT m), atomI k State m j (vT m),
        tsuccAtom k State m]⟩,
     ⟨symF (k := k) (State := State) m (.inr (inputAt x j)), vT m, [atomI k State m j (vT m)]⟩])

/-- The program simulating `tm` on `x` for `2 ^ m` steps. -/
noncomputable def simRules (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) : List Rule :=
  helperRules k State m ++ loopRules k State m ++
  inpLoopRules k State m x.length ++
  (Finset.univ : Finset (Situation k State)).toList.flatMap (sitRules tm m x.length) ++
  tapeRules k State m ++ ctrlRules tm m x

noncomputable def simProg (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) : Program :=
  ⟨simRules tm m x, symF (k := k) (State := State) m .acc⟩

/-- The instance of `MA_dec` for `tm`, `m` and `x`. -/
noncomputable def simInst (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) :
    Problem.Instance := ⟨simProg tm m x, [], []⟩

end Rules

end ProofSim
