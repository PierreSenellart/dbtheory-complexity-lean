import Proof.NFA

/-!
# Succinct encodings of exponentially long tables

A *system* (`Proof.Sys`) describes tables of `T + 1` rows (blocks) of `2 ^ m` cells, by local
conditions: which cells may be adjacent in a row (`adj`), which may start or end a row (`first`,
`last`), which cell below a cell is wrong (`bad`), the cells of the first row and the last cell.

A table is written as a word (`Proof.Sys.wordOf`): the rows are separated by `sep`, between
`start` and `stop`, and each cell `c` at address `a` is written as the binary representation of
`a` (`bit j (a.testBit j)` for `j < m`) followed by the letter `cell c`.

We define the gapped patterns describing:
* `Kpat`: the words starting with the right first row and ending with an accepting cell;
* `Fpats`: the local errors (wrong letter order, wrong counters, wrong adjacent cells);
* `Gpats j`: the vertical errors, `bit j` of the two addresses being equal.

A word of `K` has no factor in `⋂ⱼ (F ∪ Gⱼ ∪ {dollar j})` iff it encodes a valid table
(`Proof.Sys.exists_good_iff`, in `Proof.Succinct.Main`).
-/

namespace Proof

/-- The letters of the encodings. -/
inductive Sym (C : Type) where
  | start
  | stop
  | sep
  | bit (j : ℕ) (b : Bool)
  | dollar (j : ℕ)
  | cell (c : C)
  deriving DecidableEq

namespace Sym

variable {C : Type}

/-- Bits. -/
def IsBit : Sym C → Prop
  | bit _ _ => True
  | _ => False

instance : DecidablePred (IsBit (C := C)) := fun s => by
  cases s <;> simp only [IsBit] <;> infer_instance

@[simp] theorem isBit_bit (j : ℕ) (b : Bool) : IsBit (bit j b : Sym C) := trivial
@[simp] theorem not_isBit_start : ¬ IsBit (start : Sym C) := id
@[simp] theorem not_isBit_stop : ¬ IsBit (stop : Sym C) := id
@[simp] theorem not_isBit_sep : ¬ IsBit (sep : Sym C) := id
@[simp] theorem not_isBit_dollar (j : ℕ) : ¬ IsBit (dollar j : Sym C) := id
@[simp] theorem not_isBit_cell (c : C) : ¬ IsBit (cell c : Sym C) := id

end Sym

/-- A system describing tables. -/
structure Sys where
  /-- The cells. -/
  C : Type
  [decC : DecidableEq C]
  /-- The list of all cells that may appear. -/
  cells : List C
  /-- Cells that may follow each other in a row. -/
  adj : C → C → Bool
  /-- Cells that may start a row. -/
  first : C → Bool
  /-- Cells that may end a row. -/
  last : C → Bool
  /-- `bad x y`: `y` cannot be below `x`. -/
  bad : C → C → Bool
  /-- Cells that may end the table. -/
  acc : C → Bool
  /-- The default cells of the first row. -/
  c0 : C → Bool
  /-- The address of the first explicit cell of the first row. -/
  a0 : ℕ
  /-- The allowed cells at the explicit addresses `a0, a0 + 1, …` of the first row. -/
  initSets : List (List C)
  /-- The number of address bits. -/
  m : ℕ

attribute [instance] Sys.decC

namespace Sys

variable (S : Sys)

/-! ### Letter sets -/

/-- All bits `bit j b`, `j < m`. -/
def bitsL : List (Sym S.C) := (List.range S.m).flatMap fun j => [.bit j false, .bit j true]

/-- All cell letters. -/
def cellsL : List (Sym S.C) := S.cells.map .cell

/-- All dollars. -/
def dollarsL : List (Sym S.C) := (List.range S.m).map .dollar

/-- The alphabet. -/
def alph : List (Sym S.C) := [.start, .stop, .sep] ++ S.bitsL ++ S.dollarsL ++ S.cellsL

/-- The letters of the alphabet outside `l`. -/
def notIn (l : List (Sym S.C)) : List (Sym S.C) := S.alph.filter fun x => x ∉ l

/-- Letters other than `sep`. -/
def nonSep : List (Sym S.C) := S.notIn [.sep]

/-- The bits `bit j true`, `j < m`. -/
def onesL : List (Sym S.C) := (List.range S.m).map fun j => .bit j true

/-- The bits `bit j false`, `j < m`. -/
def zerosL : List (Sym S.C) := (List.range S.m).map fun j => .bit j false

/-- The two letters `bit j false`, `bit j true`. -/
def bitPair (j : ℕ) : List (Sym S.C) := [.bit j false, .bit j true]

/-- The binary representation of an address, least significant bit first. -/
def bitsOf (a : ℕ) : List (Sym S.C) := (List.range S.m).map fun j => .bit j (a.testBit j)

/-! ### Patterns -/

/-- A gapped pattern over the letters. -/
abbrev Pat (S : Sys) := List (List (Sym S.C) × List (Sym S.C))

/-- Wrong letter orders. -/
def f1Pats : List S.Pat :=
  [[([.start], []), (S.notIn (S.bitPair 0), [])],
   [(S.bitPair (S.m - 1), []), (S.notIn S.cellsL, [])],
   [(S.cellsL, []), (S.notIn (S.bitPair 0 ++ [.sep, .stop]), [])],
   [([.sep], []), (S.notIn (S.bitPair 0), [])]] ++
  (List.range (S.m - 1)).map fun j => [(S.bitPair j, []), (S.notIn (S.bitPair (j + 1)), [])]

/-- A row starting with a non-zero address. -/
def f2Pat : S.Pat := [([.start, .sep], S.bitsL), (S.onesL, [])]

/-- A row ending with an address other than `2 ^ m - 1`. -/
def f3Pat : S.Pat := [(S.zerosL, S.bitsL), (S.cellsL, []), ([.sep, .stop], [])]

/-- The address of the next cell is wrong at bit `i`, there being a carry into bit `i`. -/
def f4aPat (i : ℕ) (x : Bool) : S.Pat :=
  (List.range i).map (fun j => ([.bit j true], [])) ++
    [([.bit i x], S.bitsL), (S.cellsL, S.bitsL), ([.bit i x], [])]

/-- The address of the next cell is wrong at bit `i`, there being no carry into bit `i`. -/
def f4bPat (j i : ℕ) (x : Bool) : S.Pat :=
  [([.bit j false], S.bitsL), ([.bit i x], S.bitsL), (S.cellsL, S.bitsL), ([.bit i (!x)], [])]

/-- A cell follows the address `2 ^ m - 1` in a row. -/
def f4cPat : S.Pat :=
  (List.range S.m).map (fun j => ([.bit j true], [])) ++ [(S.cellsL, []), (S.bitPair 0, [])]

/-- Wrong counters. -/
def f4Pats : List S.Pat :=
  ((List.range S.m).flatMap fun i => [S.f4aPat i false, S.f4aPat i true]) ++
  ((List.range S.m).flatMap fun i => (List.range i).flatMap fun j =>
    [S.f4bPat j i false, S.f4bPat j i true]) ++
  [S.f4cPat]

/-- Two cells of a row that cannot be adjacent. -/
def f5Pat (x : S.C) : S.Pat :=
  [([.cell x], S.bitsL), ((S.cells.filter fun y => !S.adj x y).map .cell, [])]

/-- Wrong first and last cells of rows. -/
def f6Pats : List S.Pat :=
  [[([.start, .sep], S.bitsL), ((S.cells.filter fun y => !S.first y).map .cell, [])],
   [((S.cells.filter fun y => !S.last y).map .cell, []), ([.sep, .stop], [])]]

/-- All local errors. -/
def Fpats : List S.Pat :=
  S.f1Pats ++ [S.f2Pat, S.f3Pat] ++ S.f4Pats ++ S.cells.map S.f5Pat ++ S.f6Pats

/-- The cells that cannot be below `x`. -/
def badL (x : S.C) : List (Sym S.C) := (S.cells.filter fun y => S.bad x y).map .cell

/-- A vertical error, at the cell `x`, the addresses agreeing on bit `j` (which is `b`). -/
def gPat (j : ℕ) (x : S.C) (b : Bool) : S.Pat :=
  if j = 0 then
    [([.bit 0 b], S.bitsL), ([.cell x], S.nonSep), ([.sep], S.nonSep), ([.bit 0 b], S.bitsL),
      (S.badL x, [])]
  else
    [(S.bitPair 0, S.bitsL), ([.bit j b], S.bitsL), ([.cell x], S.nonSep), ([.sep], S.nonSep),
      ([.bit j b], S.bitsL), (S.badL x, [])]

/-- The vertical errors, for bit `j`. -/
def Gpats (j : ℕ) : List S.Pat :=
  S.cells.flatMap fun x => [S.gPat j x false, S.gPat j x true]

/-- The language `Lⱼ`. -/
def Lpats (j : ℕ) : List S.Pat := S.Fpats ++ S.Gpats j ++ [[([.dollar j], [])]]

/-- Bits and default cells. -/
def c0bitsL : List (Sym S.C) := S.bitsL ++ (S.cells.filter S.c0).map .cell

/-- Letters of the middle of a word of `K`. -/
def midL : List (Sym S.C) := [.sep] ++ S.bitsL ++ S.cellsL

/-- The explicit cells of the first row. -/
def initPat : S.Pat :=
  S.initSets.zipIdx.flatMap fun s =>
    (S.bitsOf (S.a0 + s.2)).map (fun l => ([l], [])) ++
      [(s.1.map .cell, if s.2 + 1 = S.initSets.length then S.c0bitsL else [])]

/-- The pattern `K`. -/
def Kpat : S.Pat :=
  [([.start], S.c0bitsL)] ++ S.initPat ++
    [([.sep], S.midL), ((S.cells.filter S.acc).map .cell, []), ([.stop], [])]

/-! ### Words of tables -/

/-- The cells `cs` of a row, from address `a` on. -/
def blockFrom : List S.C → ℕ → List (Sym S.C)
  | [], _ => []
  | c :: cs, a => S.bitsOf a ++ .cell c :: blockFrom cs (a + 1)

/-- The rows `bs` following a row. -/
def after : List (List S.C) → List (Sym S.C)
  | [] => [.stop]
  | b :: bs => .sep :: (S.blockFrom b 0 ++ after bs)

/-- The word of the table `B`, from the cell at address `a` of row `t` on. -/
def tailFrom (B : List (List S.C)) (t a : ℕ) : List (Sym S.C) :=
  S.blockFrom ((B.getD t []).drop a) a ++ S.after (B.drop (t + 1))

/-- The word of the table `B`. -/
def wordOf (B : List (List S.C)) : List (Sym S.C) := .start :: S.tailFrom B 0 0

/-- The cell at address `a` of row `t`. -/
def cellAt (B : List (List S.C)) (t a : ℕ) : Option S.C := B[t]?.bind fun b => b[a]?

/-- Valid tables. -/
structure Valid (B : List (List S.C)) : Prop where
  two_le : 2 ≤ B.length
  length_eq : ∀ b ∈ B, b.length = 2 ^ S.m
  mem_cells : ∀ b ∈ B, ∀ c ∈ b, c ∈ S.cells
  adj : ∀ t a x y, S.cellAt B t a = some x → S.cellAt B t (a + 1) = some y → S.adj x y = true
  first : ∀ t x, S.cellAt B t 0 = some x → S.first x = true
  last : ∀ t x, S.cellAt B t (2 ^ S.m - 1) = some x → S.last x = true
  init : ∀ a x, S.cellAt B 0 a = some x →
    (S.a0 ≤ a → a < S.a0 + S.initSets.length → x ∈ S.initSets.getD (a - S.a0) []) ∧
    (¬ (S.a0 ≤ a ∧ a < S.a0 + S.initSets.length) → S.c0 x = true)
  bad : ∀ t a x y, S.cellAt B t a = some x → S.cellAt B (t + 1) a = some y → S.bad x y = false
  acc : ∀ x, S.cellAt B (B.length - 1) (2 ^ S.m - 1) = some x → S.acc x = true

end Sys

end Proof
