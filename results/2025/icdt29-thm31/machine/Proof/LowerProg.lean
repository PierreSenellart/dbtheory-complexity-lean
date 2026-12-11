import Proof.LowerBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# The FC-Datalog program simulating a multi-tape Turing machine

For a fixed machine `tm`, an input `x`, a counter width `m` and a tape offset `O`, the program
`prog tm x m O` derives `Ans()` on the word `[0]` iff `tm` halts on `x` with output `[true]`
(within the time allowed by the counters).

Blocks of variables: `0` time `t`, `1` time `t + 1`, `2` input head, `3` next input head, `4` a
tape position, `5 + i` the head of work tape `i`, `5 + k + i` its next position.
-/

namespace FCProof.Lower

open Problem FCProof Turing

inductive OA
  | nil
  | one (b : Bool)
  | many
  deriving DecidableEq, Fintype

def outAbs : List Bool → OA
  | [] => .nil
  | [b] => .one b
  | _ :: _ :: _ => .many

def outUpd : OA → Option Bool → OA
  | o, none => o
  | .nil, some b => .one b
  | .one _, some _ => .many
  | .many, some _ => .many

theorem outAbs_append (l : List Bool) (o : Option Bool) :
    outAbs (l ++ o.toList) = outUpd (outAbs l) o := by
  cases o with
  | none => cases l <;> simp [outUpd]
  | some b =>
    match l with
    | [] => rfl
    | [a] => rfl
    | _ :: _ :: _ => rfl

theorem outAbs_eq_one_true {l : List Bool} (h : outAbs l = .one true) : l = [true] := by
  match l with
  | [] => simp [outAbs] at h
  | [b] => simp only [outAbs, OA.one.injEq] at h; rw [h]
  | _ :: _ :: _ => simp [outAbs] at h

inductive Rel (k : ℕ) (State : Type)
  | ans
  | succ
  | neq
  | inSym (s : Option Bool)
  | moveIn (d : SignType)
  | ctl (q : Option State) (o : OA)
  | cell (i : Fin k) (s : Option Bool)
  deriving DecidableEq, Fintype

/-- Number of blocks of a relation symbol. -/
def Rel.nb {k : ℕ} {State : Type} : Rel k State → ℕ
  | .ans => 0
  | .succ => 2
  | .neq => 2
  | .inSym _ => 1
  | .moveIn _ => 2
  | .ctl _ _ => k + 2
  | .cell _ _ => 2

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

def rnum : Rel k State → ℕ := fun R => (Fintype.equivFin (Rel k State) R : ℕ)

omit [DecidableEq State] in
theorem rnum_injective : Function.Injective (rnum (k := k) (State := State)) := by
  intro a b h
  exact (Fintype.equivFin (Rel k State)).injective (Fin.ext h)

def NB (k : ℕ) : ℕ := 2 * k + 5

def hB (i : ℕ) : ℕ := 5 + i

def h'B (k i : ℕ) : ℕ := 5 + k + i

def ctlBs (k : ℕ) : List ℕ := 0 :: 2 :: (List.finRange k).map fun i : Fin k => hB i.val

variable (k State) in
def relA (m : ℕ) (R : Rel k State) (bs : List ℕ) : Atom := .rel (rnum R) (bargs (NB k) m bs)

variable (k State) in
def mkRule (m : ℕ) (R : Rel k State) (bs : List ℕ) (body : List Atom) : Rule :=
  ⟨rnum R, bargs (NB k) m bs, body⟩

/-! ### Rules -/

variable (tm : MultiTapeTM k Bool State) (x : List Bool) (m O : ℕ)

def initCtlRule : Rule :=
  mkRule k State m (.ctl (some tm.q₀) .nil) (ctlBs k)
    (constA (NB k) m 0 0 ++ constA (NB k) m 2 1 ++
      (List.finRange k).flatMap fun i : Fin k => constA (NB k) m (hB i.val) O)

variable (k State) in
def initCellRules : List Rule :=
  (List.finRange k).map fun i =>
    mkRule k State m (.cell i none) [0, 4] (constA (NB k) m 0 0 ++ trivA (NB k) m 4)

variable (k State) in
def inSymRules : List Rule :=
  (List.range (x.length + 2)).map fun j =>
    mkRule k State m (.inSym (inputAt x j)) [2] (constA (NB k) m 2 j)

def allDirs : List SignType := [-1, 0, 1]

variable (k State) in
def moveInRules : List Rule :=
  allDirs.flatMap fun d => (List.range (x.length + 2)).map fun j =>
    mkRule k State m (.moveIn d) [2, 3]
      (constA (NB k) m 2 j ++ constA (NB k) m 3 (moveInputPosNat x.length j d))

def succBody0 (NB m j : ℕ) : List Atom :=
  (List.range m).map fun i =>
    if i < j then eqBitA (vnum NB 0 i) true
    else if i = j then eqBitA (vnum NB 0 i) false
    else copyA (vnum NB 0 i) (vnum NB 0 i)

def succBody1 (NB m j : ℕ) : List Atom :=
  (List.range m).map fun i =>
    if i < j then eqBitA (vnum NB 1 i) false
    else if i = j then eqBitA (vnum NB 1 i) true
    else copyA (vnum NB 1 i) (vnum NB 0 i)

variable (k State) in
def succRules : List Rule :=
  (List.range m).map fun j =>
    mkRule k State m .succ [0, 1] (succBody0 (NB k) m j ++ succBody1 (NB k) m j)

variable (k State) in
def neqRules : List Rule :=
  (List.range m).flatMap fun j => [false, true].map fun b =>
    mkRule k State m .neq [0, 1]
      (trivA (NB k) m 0 ++ trivA (NB k) m 1 ++
        [eqBitA (vnum (NB k) 0 j) b, eqBitA (vnum (NB k) 1 j) (!b)])

def dir (a : Action k Bool State) (i : Fin k) : SignType := (a.workTapes i).2

def newHB (a : Action k Bool State) (i : Fin k) : ℕ := if dir a i = 0 then hB i else h'B k i

def moveAtoms (a : Action k Bool State) (i : Fin k) : List Atom :=
  if dir a i = 1 then [relA k State m .succ [hB i, h'B k i]]
  else if dir a i = -1 then [relA k State m .succ [h'B k i, hB i]]
  else []

/-- The data of one transition: state, input symbol, work-tape symbols, output abstraction. -/
abbrev TData (k : ℕ) (State : Type) := State × Option Bool × (Fin k → Option Bool) × OA

def TData.act (d : TData k State) : Action k Bool State := tm.tr d.1 d.2.1 d.2.2.1

def transBody (d : TData k State) : List Atom :=
  [relA k State m (.ctl (some d.1) d.2.2.2) (ctlBs k), relA k State m .succ [0, 1],
    relA k State m (.inSym d.2.1) [2]] ++
  (List.finRange k).map (fun i => relA k State m (.cell i (d.2.2.1 i)) [0, hB i]) ++
  [relA k State m (.moveIn (d.act tm).inputTape) [2, 3]] ++
  (List.finRange k).flatMap (moveAtoms m (d.act tm))

def transCtlRule (d : TData k State) : Rule :=
  mkRule k State m (.ctl (d.act tm).state (outUpd d.2.2.2 (d.act tm).output))
    (1 :: 3 :: (List.finRange k).map (newHB (d.act tm))) (transBody tm m d)

def transCellRule (d : TData k State) (i : Fin k) : Rule :=
  mkRule k State m (.cell i (((d.act tm).workTapes i).1.getD (d.2.2.1 i))) [1, hB i]
    (transBody tm m d)

def allTData : List (TData k State) := Finset.univ.toList

def transRules : List Rule :=
  allTData.flatMap fun d => transCtlRule tm m d :: (List.finRange k).map (transCellRule tm m d)

/-- The data of an inertia rule. -/
abbrev IData (k : ℕ) (State : Type) := Fin k × Option Bool × State × OA

def inertiaRule (e : IData k State) : Rule :=
  mkRule k State m (.cell e.1 e.2.1) [1, 4]
    [relA k State m (.cell e.1 e.2.1) [0, 4], relA k State m (.ctl (some e.2.2.1) e.2.2.2) (ctlBs k),
      relA k State m .neq [4, hB e.1], relA k State m .succ [0, 1]]

variable (k State) in
def inertiaRules : List Rule := (Finset.univ.toList : List (IData k State)).map (inertiaRule m)

variable (k State) in
def ansRule : Rule := mkRule k State m .ans [] [relA k State m (.ctl none (.one true)) (ctlBs k)]

def allRels : List (Rel k State) := Finset.univ.toList

def rules : List Rule :=
  [initCtlRule tm m O] ++ initCellRules k State m ++ inSymRules k State x m ++
    moveInRules k State x m ++ succRules k State m ++ neqRules k State m ++ transRules tm m ++
    inertiaRules k State m ++ [ansRule k State m]

def prog : Program where
  univ := 0
  rels := (allRels : List (Rel k State)).map fun R => (rnum R, m * R.nb)
  ans := rnum (Rel.ans : Rel k State)
  rules := rules tm x m O

def inst : Instance := ⟨prog tm x m O, w0⟩

end

end FCProof.Lower
