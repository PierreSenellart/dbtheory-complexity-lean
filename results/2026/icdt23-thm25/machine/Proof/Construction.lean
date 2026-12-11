import Proof.Ded
import Proof.Sim
import Proof.Bits

/-!
# A single full tgd simulating a machine

For a machine `tm` with `k` work tapes, an input `x` and a number of bits `m`, a full tgd
`lhsAtoms k m B → headAtom k m` and a database `DB tm x m` such that the least model contains the
facts `Col(τ, z, v)`: at time `τ < 2 ^ m`, the column `z < 2 ^ m` of the configuration of `tm`
has contents `v` (`trueFact`). Times and columns are written with `m` bits, least significant
first; `v` is the code of the column contents (`code`).

The rule has three modes, chosen by the variable `M` (scalar variable `0`):

* mode `0`: the column `z` at time `τ + 1` is computed from the columns `z - 1`, `z`, `z + 1` and
  the columns under the heads at time `τ` (table `UPD`);
* mode `1`: the initial blank columns `z > B`, for any `z` written with bits from `BIT`;
* mode `2`: if the column `z` at time `τ` is halted with output `[true]`, the fact
  `Col(0, 0, acc)` (`accAtom`), where `acc` is not the code of a column.

Bits are related by the tables `INC` (adding one with a carry), `GT` (comparison with `B`),
`TB`, `ZB` (selection by mode), `CO` (the modes, and no overflow of the time in mode `0`) and
`FIN` (the value written).
-/

namespace Proof

open Problem Turing

/-! ### Predicates and variables -/

abbrev pCOL : ℕ := 0
abbrev pINC : ℕ := 1
abbrev pGT : ℕ := 2
abbrev pBIT : ℕ := 3
abbrev pTB : ℕ := 4
abbrev pZB : ℕ := 5
abbrev pCO : ℕ := 6
abbrev pFIN : ℕ := 7
abbrev pUPD : ℕ := 8

section Layout

variable (k : ℕ)

/-- The number of slots: scalar variables are below `S k`, vector variables above. -/
def S : ℕ := 14 + k

/-- Bit `i` of the vector variable in slot `s`. Slots: `0` source time, `1` column, `2` left
column, `3` right column, `4` input-head column, `5` free column, `6` incremented time, `7`
target time, `8` target column, `9` time carries, `10` left carries, `11` right carries, `12`
comparison flags, `13 + j` column of work head `j`. -/
def vv (s i : ℕ) : ℕ := S k * (i + 1) + s

/-- The variable `vv s i` as a term. -/
def vT (s i : ℕ) : Term := .var (vv k s i)

/-- The term of a chain at position `i`: the constant `c0` at `0`. -/
def cT (s c0 i : ℕ) : Term := if i = 0 then .const c0 else .var (vv k s i)

/-- The `m` bits of the vector variable in slot `s`. -/
def vecT (s m : ℕ) : List Term := (List.range m).map (vT k s)

/-- A column atom with time in slot `ts`, column in slot `zs`, and value the scalar `v`. -/
def colA (m ts zs v : ℕ) : Atom := ⟨pCOL, vecT k ts m ++ vecT k zs m ++ [.var v]⟩

/-- The atoms for bit `i`. Scalar variable `0` is the mode. -/
def perBit (B i : ℕ) : List Atom :=
  [⟨pINC, [vT k 0 i, cT k 9 1 i, vT k 6 i, cT k 9 1 (i + 1)]⟩,
   ⟨pINC, [vT k 2 i, cT k 10 1 i, vT k 1 i, cT k 10 1 (i + 1)]⟩,
   ⟨pINC, [vT k 1 i, cT k 11 1 i, vT k 3 i, cT k 11 1 (i + 1)]⟩,
   ⟨pBIT, [vT k 5 i]⟩,
   ⟨pGT, [vT k 5 i, .const (bit B i), cT k 12 0 i, cT k 12 0 (i + 1)]⟩,
   ⟨pTB, [.var 0, vT k 6 i, vT k 7 i]⟩,
   ⟨pZB, [.var 0, vT k 1 i, vT k 5 i, vT k 8 i]⟩]

/-- The atom of the update table. Scalars: `1` new value, `3`, `4`, `5` left, centre and right
columns, `6` input-head column, `7 + j` column of work head `j`. -/
def updA : Atom :=
  ⟨pUPD, .var 6 :: ((List.finRange k).map (fun j => .var (7 + j.val)) ++
    [.var 3, .var 4, .var 5, .var 1])⟩

/-- The left-hand side of the tgd. Scalar `2` is the value written. -/
def lhsAtoms (m B : ℕ) : List Atom :=
  [colA k m 0 2 3, colA k m 0 1 4, colA k m 0 3 5, colA k m 0 4 6] ++
  (List.finRange k).map (fun j => colA k m 0 (13 + j.val) (7 + j.val)) ++
  [updA k, ⟨pFIN, [.var 0, .var 1, .var 4, cT k 12 0 m, .var 2]⟩, ⟨pCO, [.var 0, cT k 9 1 m]⟩] ++
  (List.range m).flatMap (perBit k B)

/-- The right-hand side of the tgd. -/
def headAtom (m : ℕ) : Atom := colA k m 7 8 2

end Layout

/-! ### Facts -/

/-- The fact `Col(τ, z, v)`. -/
def colFact (m τ z v : ℕ) : GAtom := ⟨pCOL, bitsL m τ ++ bitsL m z ++ [v]⟩

/-- The rows of the table `GT`. -/
def gtFact (z kk g : ℕ) : GAtom := ⟨pGT, [z, kk, g, gtRow z kk g]⟩

/-- The rows of the table `TB`: the target time bit is the incremented one in mode `0`. -/
def tbFact (M a : ℕ) : GAtom := ⟨pTB, [M, a, if M = 0 then a else 0]⟩

/-- The rows of the table `ZB`: the target column bit is the column in mode `0`, the free column
in mode `1`. -/
def zbFact (M s f : ℕ) : GAtom := ⟨pZB, [M, s, f, if M = 0 then s else if M = 1 then f else 0]⟩

/-- The constant tables that do not depend on the machine. -/
def baseTab : List GAtom :=
  ([(0, 0), (0, 1), (1, 0), (1, 1)].map fun p => (⟨pINC, incRow p.1 p.2⟩ : GAtom)) ++
  ([0, 1].flatMap fun z => [0, 1].flatMap fun kk => [0, 1].map fun g => gtFact z kk g) ++
  [⟨pBIT, [0]⟩, ⟨pBIT, [1]⟩] ++
  ([0, 1, 2].flatMap fun M => [0, 1].map fun a => tbFact M a) ++
  ([0, 1, 2].flatMap fun M => [0, 1].flatMap fun s => [0, 1].map fun f => zbFact M s f) ++
  [⟨pCO, [0, 0]⟩, ⟨pCO, [1, 0]⟩, ⟨pCO, [1, 1]⟩, ⟨pCO, [2, 0]⟩, ⟨pCO, [2, 1]⟩]

section Machine

variable {k : ℕ} {State : Type} [Fintype State]

/-- The code of a column. -/
noncomputable def code (v : ColVal k State) : ℕ := (Fintype.equivFin (ColVal k State) v : ℕ)

theorem code_injective : Function.Injective (code (k := k) (State := State)) := by
  intro a b h
  exact (Fintype.equivFin (ColVal k State)).injective (Fin.ext h)

theorem code_lt (v : ColVal k State) : code v < Fintype.card (ColVal k State) :=
  (Fintype.equivFin (ColVal k State) v).isLt

/-- The value of the accepting fact, the code of no column. -/
def accCode (k : ℕ) (State : Type) [Fintype State] : ℕ := Fintype.card (ColVal k State)

/-- An initial column outside the input. -/
def blankCol (q₀ : State) : ColVal k State :=
  ⟨none, false, false, false, fun _ => none, fun _ => false, some q₀, .empty⟩

/-- A column halted with output `[true]`. -/
def Accepting (c : ColVal k State) : Prop := c.state = none ∧ c.out = .one

open Classical in
/-- The rows of the table `FIN` for given new and centre columns. -/
noncomputable def finRowsOf (q₀ : State) (u c : ColVal k State) : List GAtom :=
  [⟨pFIN, [0, code u, code c, 0, code u]⟩, ⟨pFIN, [0, code u, code c, 1, code u]⟩,
    ⟨pFIN, [1, code u, code c, 1, code (blankCol (k := k) q₀)]⟩] ++
  (if Accepting c then
    [⟨pFIN, [2, code u, code c, 0, accCode k State]⟩, ⟨pFIN, [2, code u, code c, 1, accCode k State]⟩]
  else [])

/-- The table `FIN`. -/
noncomputable def finTab (q₀ : State) : List GAtom :=
  (Finset.univ : Finset (ColVal k State × ColVal k State)).toList.flatMap
    fun p => finRowsOf q₀ p.1 p.2

/-- The row of the table `UPD` for given columns. -/
noncomputable def updFact (tm : MultiTapeTM k Bool State) (vin : ColVal k State)
    (vs : Fin k → ColVal k State) (vL vC vR : ColVal k State) : GAtom :=
  ⟨pUPD, code vin :: ((List.finRange k).map (fun j => code (vs j)) ++
    [code vL, code vC, code vR, code (upd tm vin vs vL vC vR)])⟩

open Classical in
/-- The table `UPD`: the rows where the input-head column has the input head and the column of
work head `j` has work head `j`. -/
noncomputable def updTab (tm : MultiTapeTM k Bool State) : List GAtom :=
  (Finset.univ : Finset (ColVal k State × (Fin k → ColVal k State) × ColVal k State ×
      ColVal k State × ColVal k State)).toList.filterMap
    fun p => if p.1.inHead = true ∧ ∀ j, (p.2.1 j).heads j = true then
      some (updFact tm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) else none

/-- The constant part of the database. -/
noncomputable def constTab (tm : MultiTapeTM k Bool State) : List GAtom :=
  baseTab ++ finTab (k := k) tm.q₀ ++ updTab tm

/-- The number of columns given in the database: `0, …, B` with `B = |x| + 3`. -/
def bnd (x : List Bool) : ℕ := x.length + 3

/-- The half number of columns. -/
def half (m : ℕ) : ℕ := 2 ^ (m - 1)

/-- The configuration after `τ` steps. -/
noncomputable def run (tm : MultiTapeTM k Bool State) (x : List Bool) (τ : ℕ) :
    Cfg k Bool State x :=
  tm.runFrom (tm.initCfg x) τ

/-- The fact for column `z` at time `τ`. -/
noncomputable def trueFact (tm : MultiTapeTM k Bool State) (x : List Bool) (m τ z : ℕ) : GAtom :=
  colFact m τ z (code (colOf (half m) (run tm x τ) z))

/-- The initial columns `0, …, B` given in the database. -/
noncomputable def initCols (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : List GAtom :=
  (List.range (bnd x + 1)).map fun z => trueFact tm x m 0 z

/-- The database. -/
noncomputable def DB (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : List GAtom :=
  constTab tm ++ initCols tm x m

/-- The fact derived when the machine accepts. -/
def accAtom (k : ℕ) (State : Type) [Fintype State] (m : ℕ) : GAtom :=
  colFact m 0 0 (accCode k State)

/-- The facts of the run. -/
noncomputable def trueSet (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Finset GAtom :=
  (Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)).image fun p => trueFact tm x m p.1 p.2

/-- The least model when the machine does not accept. -/
noncomputable def cSet (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Finset GAtom :=
  (DB tm x m).toFinset ∪ trueSet tm x m

/-- The full-ded of the reduction. -/
noncomputable def theDed (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Instance :=
  ded (lhsAtoms k m (bnd x)) (headAtom k m) (DB tm x m) (accAtom k State m)

end Machine

end Proof
