import Mathlib
import DescriptiveComplexity.Problems.Wide.Corridor
import DescriptiveComplexity.Problems.Wide.Increment

/-!
# The automata of the reduction

The hard query of Proposition 3.10 (through Propositions 3.3 and 6.1 of the paper,
and the reduction of Figueira's Lemma 8 from the tiling of a corridor of width `2ⁿ`)
has one atom `x' —K→ y'` and atoms `x —L_j→ y`. All its languages are given by
automata whose states and letters are *tagged elements* of the tiling instance: a tag
from a fixed finite set, and an element of the instance (a coordinate, fixed to the
least element when the tag does not use one).

The transitions are given by a fixed finite list of *rules*: a rule has a source tag,
a letter tag and a target tag, and a condition on the coordinates (and on the index
`j` of the atom). The same rules are later written as first-order formulas.

## The words

A word of `K₀` encodes a tiling of the corridor row by row: `▷ R₀ $ R₁ $ … $ R_h ◁`,
each row a nonempty sequence of cells, a cell being the bits of its address, one
letter `bit b a` per element `a` of the instance in the ambient order, followed by a
letter `tile t`.

The languages `L_j` collect the *errors* of such a word: a factor showing that a row
does not start at address `0` (E1), does not end at the full address (E2), reaches
the full address too early (E3), does not increment the address (E4), breaks the
horizontal (E5), left-edge (E6), right-edge (E7), corner (E8) or bottom-row (E9)
constraints, or has no accepting tile in its last row (E10); and the vertical errors,
split as in Figueira's construction into one language per digit (`G_a`: the two
cells agree on digit `a`) and one checking the tiles (`G_*`).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Tags -/

/-- Kinds of atoms: `K`, `L_*`, and `L_a` for a digit `a`. -/
inductive Kind | K | Ls | Ld
  deriving DecidableEq, Repr

/-- Letter tags. -/
inductive LTag
  | bit (b : Bool) | tile | sep | beg | fin | hash | atS | atD
  deriving DecidableEq, Repr

/-- State tags. -/
inductive STag
  | kS | kF | qI | qB | qT | qE | qF
  | e1i | e1s | e1f
  | e2i | e2s | e2t | e2f
  | e3i | e3c | e3t | e3f
  | e4i | e4pre (f : Bool) | e4post (b f : Bool) | e4nxt (e : Bool) | e4f
  | e5i | e5h | e5f
  | e6i | e6s | e6f
  | e7i | e7t | e7f
  | e8i | e8s | e8f
  | e9i | e9p | e9a | e9b (f : Bool) | e9f
  | e10i | e10s | e10f
  | gs0 | gs1 | gs2 | gs3 | gs4
  | ga0 | ga1 (b : Bool) | ga2 (b : Bool) | ga3 (b : Bool) | ga4 | ga5
  | aS | aF
  deriving DecidableEq, Repr

/-- The two booleans. -/
def bools : List Bool := [false, true]

instance : Fintype Kind := Fintype.ofList [.K, .Ls, .Ld] (by intro x; cases x <;> decide)

instance : Fintype LTag :=
  Fintype.ofList ([.tile, .sep, .beg, .fin, .hash, .atS, .atD] ++ bools.map .bit)
    (by intro x; cases x <;> decide +revert)

/-- All state tags. -/
def STag.all : List STag :=
  [.kS, .kF, .qI, .qB, .qT, .qE, .qF, .e1i, .e1s, .e1f, .e2i, .e2s, .e2t, .e2f,
    .e3i, .e3c, .e3t, .e3f, .e4i, .e4f, .e5i, .e5h, .e5f, .e6i, .e6s, .e6f, .e7i, .e7t, .e7f,
    .e8i, .e8s, .e8f, .e9i, .e9p, .e9a, .e9f, .e10i, .e10s, .e10f, .gs0, .gs1, .gs2, .gs3, .gs4,
    .ga0, .ga4, .ga5, .aS, .aF] ++ bools.map .e4pre ++ bools.flatMap (fun b => bools.map (.e4post b))
    ++ bools.map .e4nxt ++ bools.map .e9b ++ bools.map .ga1 ++ bools.map .ga2 ++ bools.map .ga3

instance : Fintype STag := Fintype.ofList STag.all (by intro x; cases x <;> decide +revert)

/-- Letter tags carrying a coordinate. -/
def LTag.coord : LTag → Bool
  | .bit _ | .tile | .atD => true
  | _ => false

/-- State tags carrying a coordinate. -/
def STag.coord : STag → Bool
  | .qB | .e4pre _ | .e4post _ _ | .e4nxt _ | .e5h | .e9a | .e9b _ | .gs2 | .gs3 => true
  | _ => false

/-- The rules. -/
inductive Rule
  -- the `K` atom
  | kh1 | kbeg | kbit (b : Bool) | kbitL (b : Bool) | ktile | ktileE | ksep | kfin | kh2
  -- E1: a row does not start at address 0
  | e1beg | e1sep | e1loop (b : Bool) | e1hit
  -- E2: a row does not end at the full address
  | e2start | e2loop (b : Bool) | e2tile | e2sep | e2fin
  -- E3: the full address before the end of a row
  | e3start (b : Bool) | e3loop (b : Bool) | e3tile | e3next (b : Bool)
  -- E4: an increment error
  | e4sPre (bb f' : Bool) | e4sPost (bb : Bool) | e4pre (f bb f' : Bool) | e4toPost (f bb : Bool)
  | e4post (b f bb f' : Bool) | e4tile (b f : Bool) | e4nxt (e bb : Bool) | e4hit (e : Bool)
  -- E5: a horizontal error
  | e5start | e5loop (b : Bool) | e5hit
  -- E6: a left-edge error
  | e6beg | e6sep | e6loop (b : Bool) | e6hit
  -- E7: a right-edge error
  | e7start | e7sep | e7fin
  -- E8: a corner error
  | e8beg | e8loop (b : Bool) | e8hit
  -- E9: a bottom-row error
  | e9beg | e9loopB (b : Bool) | e9loopT | e9aStart (bb : Bool) | e9aLoop (bb : Bool) | e9aHit
  | e9bStart (bb f' : Bool) | e9bLoop (f bb f' : Bool) | e9bHit
  -- E10: no accepting tile in the last row
  | e10beg | e10sep | e10loopB (b : Bool) | e10loopT | e10fin
  -- G_*: the tiles of a vertical error
  | gsStart (b : Bool) | gs1loop (b : Bool) | gs1tile | gs2loopB (b : Bool) | gs2loopT | gs2sep
  | gs3loopB (b : Bool) | gs3loopT | gsHit
  -- G_a: the digit `a` of a vertical error
  | ga0loop (b : Bool) | ga0hit (b : Bool) | ga1loop (b c : Bool) | ga1tile (b : Bool)
  | ga2loopB (b c : Bool) | ga2loopT (b : Bool) | ga2sep (b : Bool) | ga3loopB (b c : Bool)
  | ga3loopT (b : Bool) | ga3hit (b : Bool) | ga4loop (c : Bool) | ga4tile
  -- the letters `@_j`
  | atS | atD
  deriving DecidableEq, Repr

namespace Rule

/-- All rules. -/
def all : List Rule :=
  [kh1, kbeg, ktile, ktileE, ksep, kfin, kh2, e1beg, e1sep, e1hit, e2start, e2tile, e2sep, e2fin,
    e3tile, e5start, e5hit, e6beg, e6sep, e6hit, e7start, e7sep, e7fin, e8beg, e8hit, e9beg,
    e9loopT, e9aHit, e9bHit, e10beg, e10sep, e10loopT, e10fin, gs1tile, gs2loopT, gs2sep,
    gs3loopT, gsHit, ga4tile, atS, atD] ++
  bools.map kbit ++ bools.map kbitL ++ bools.map e1loop ++ bools.map e2loop ++
  bools.map e3start ++ bools.map e3loop ++ bools.map e3next ++
  bools.flatMap (fun a => bools.map (e4sPre a)) ++ bools.map e4sPost ++
  bools.flatMap (fun a => bools.flatMap (fun b => bools.map (e4pre a b))) ++
  bools.flatMap (fun a => bools.map (e4toPost a)) ++
  bools.flatMap (fun a => bools.flatMap (fun b => bools.flatMap (fun c => bools.map (e4post a b c)))) ++
  bools.flatMap (fun a => bools.map (e4tile a)) ++ bools.flatMap (fun a => bools.map (e4nxt a)) ++
  bools.map e4hit ++ bools.map e5loop ++ bools.map e6loop ++ bools.map e8loop ++
  bools.map e9loopB ++ bools.map e9aStart ++ bools.map e9aLoop ++
  bools.flatMap (fun a => bools.map (e9bStart a)) ++
  bools.flatMap (fun a => bools.flatMap (fun b => bools.map (e9bLoop a b))) ++
  bools.map e10loopB ++ bools.map gsStart ++ bools.map gs1loop ++ bools.map gs2loopB ++
  bools.map gs3loopB ++ bools.map ga0loop ++ bools.map ga0hit ++
  bools.flatMap (fun a => bools.map (ga1loop a)) ++ bools.map ga1tile ++
  bools.flatMap (fun a => bools.map (ga2loopB a)) ++ bools.map ga2loopT ++ bools.map ga2sep ++
  bools.flatMap (fun a => bools.map (ga3loopB a)) ++ bools.map ga3loopT ++ bools.map ga3hit ++
  bools.map ga4loop

instance : Fintype Rule := Fintype.ofList all (by intro x; cases x <;> decide +revert)

/-- Source tag, letter tag, target tag. -/
def tags : Rule → STag × LTag × STag
  | kh1 => (.kS, .hash, .qI)
  | kbeg => (.qI, .beg, .qB)
  | kbit b => (.qB, .bit b, .qB)
  | kbitL b => (.qB, .bit b, .qT)
  | ktile => (.qT, .tile, .qB)
  | ktileE => (.qT, .tile, .qE)
  | ksep => (.qE, .sep, .qB)
  | kfin => (.qE, .fin, .qF)
  | kh2 => (.qF, .hash, .kF)
  | e1beg => (.e1i, .beg, .e1s)
  | e1sep => (.e1i, .sep, .e1s)
  | e1loop b => (.e1s, .bit b, .e1s)
  | e1hit => (.e1s, .bit true, .e1f)
  | e2start => (.e2i, .bit false, .e2s)
  | e2loop b => (.e2s, .bit b, .e2s)
  | e2tile => (.e2s, .tile, .e2t)
  | e2sep => (.e2t, .sep, .e2f)
  | e2fin => (.e2t, .fin, .e2f)
  | e3start b => (.e3i, .bit b, .e3c)
  | e3loop b => (.e3c, .bit b, .e3c)
  | e3tile => (.e3c, .tile, .e3t)
  | e3next b => (.e3t, .bit b, .e3f)
  | e4sPre bb f' => (.e4i, .bit bb, .e4pre f')
  | e4sPost bb => (.e4i, .bit bb, .e4post bb true)
  | e4pre f bb f' => (.e4pre f, .bit bb, .e4pre f')
  | e4toPost f bb => (.e4pre f, .bit bb, .e4post bb f)
  | e4post b f bb f' => (.e4post b f, .bit bb, .e4post b f')
  | e4tile b f => (.e4post b f, .tile, .e4nxt (xor b f))
  | e4nxt e bb => (.e4nxt e, .bit bb, .e4nxt e)
  | e4hit e => (.e4nxt e, .bit (!e), .e4f)
  | e5start => (.e5i, .tile, .e5h)
  | e5loop b => (.e5h, .bit b, .e5h)
  | e5hit => (.e5h, .tile, .e5f)
  | e6beg => (.e6i, .beg, .e6s)
  | e6sep => (.e6i, .sep, .e6s)
  | e6loop b => (.e6s, .bit b, .e6s)
  | e6hit => (.e6s, .tile, .e6f)
  | e7start => (.e7i, .tile, .e7t)
  | e7sep => (.e7t, .sep, .e7f)
  | e7fin => (.e7t, .fin, .e7f)
  | e8beg => (.e8i, .beg, .e8s)
  | e8loop b => (.e8s, .bit b, .e8s)
  | e8hit => (.e8s, .tile, .e8f)
  | e9beg => (.e9i, .beg, .e9p)
  | e9loopB b => (.e9p, .bit b, .e9p)
  | e9loopT => (.e9p, .tile, .e9p)
  | e9aStart bb => (.e9p, .bit bb, .e9a)
  | e9aLoop bb => (.e9a, .bit bb, .e9a)
  | e9aHit => (.e9a, .tile, .e9f)
  | e9bStart bb f' => (.e9p, .bit bb, .e9b f')
  | e9bLoop f bb f' => (.e9b f, .bit bb, .e9b f')
  | e9bHit => (.e9b true, .tile, .e9f)
  | e10beg => (.e10i, .beg, .e10s)
  | e10sep => (.e10i, .sep, .e10s)
  | e10loopB b => (.e10s, .bit b, .e10s)
  | e10loopT => (.e10s, .tile, .e10s)
  | e10fin => (.e10s, .fin, .e10f)
  | gsStart b => (.gs0, .bit b, .gs1)
  | gs1loop b => (.gs1, .bit b, .gs1)
  | gs1tile => (.gs1, .tile, .gs2)
  | gs2loopB b => (.gs2, .bit b, .gs2)
  | gs2loopT => (.gs2, .tile, .gs2)
  | gs2sep => (.gs2, .sep, .gs3)
  | gs3loopB b => (.gs3, .bit b, .gs3)
  | gs3loopT => (.gs3, .tile, .gs3)
  | gsHit => (.gs3, .tile, .gs4)
  | ga0loop b => (.ga0, .bit b, .ga0)
  | ga0hit b => (.ga0, .bit b, .ga1 b)
  | ga1loop b c => (.ga1 b, .bit c, .ga1 b)
  | ga1tile b => (.ga1 b, .tile, .ga2 b)
  | ga2loopB b c => (.ga2 b, .bit c, .ga2 b)
  | ga2loopT b => (.ga2 b, .tile, .ga2 b)
  | ga2sep b => (.ga2 b, .sep, .ga3 b)
  | ga3loopB b c => (.ga3 b, .bit c, .ga3 b)
  | ga3loopT b => (.ga3 b, .tile, .ga3 b)
  | ga3hit b => (.ga3 b, .bit b, .ga4)
  | ga4loop c => (.ga4, .bit c, .ga4)
  | ga4tile => (.ga4, .tile, .ga5)
  | atS => (.aS, .atS, .aF)
  | atD => (.aS, .atD, .aF)

/-- Rules of the `K` atom. -/
def isK : Rule → Bool
  | kh1 | kbeg | kbit _ | kbitL _ | ktile | ktileE | ksep | kfin | kh2 => true
  | _ => false

/-- Rules of `G_*` and of `@_*`. -/
def isGs : Rule → Bool
  | gsStart _ | gs1loop _ | gs1tile | gs2loopB _ | gs2loopT | gs2sep | gs3loopB _ | gs3loopT
  | gsHit | atS => true
  | _ => false

/-- Rules of `G_a` and of `@_a`. -/
def isGa : Rule → Bool
  | ga0loop _ | ga0hit _ | ga1loop _ _ | ga1tile _ | ga2loopB _ _ | ga2loopT _ | ga2sep _
  | ga3loopB _ _ | ga3loopT _ | ga3hit _ | ga4loop _ | ga4tile | atD => true
  | _ => false

/-- The kinds of atoms a rule belongs to. -/
def applies : Kind → Rule → Bool
  | .K, r => r.isK
  | .Ls, r => !r.isK && !r.isGa
  | .Ld, r => !r.isK && !r.isGs

end Rule

/-- Initial state tags of an atom kind. -/
def inits : Kind → List STag
  | .K => [.kS]
  | .Ls => [.e1i, .e2i, .e3i, .e4i, .e5i, .e6i, .e7i, .e8i, .e9i, .e10i, .gs0, .aS]
  | .Ld => [.e1i, .e2i, .e3i, .e4i, .e5i, .e6i, .e7i, .e8i, .e9i, .e10i, .ga0, .aS]

/-- Final state tags of an atom kind. -/
def finals : Kind → List STag
  | .K => [.kF]
  | .Ls => [.e1f, .e2f, .e3f, .e4f, .e5f, .e6f, .e7f, .e8f, .e9f, .e10f, .gs4, .aF]
  | .Ld => [.e1f, .e2f, .e3f, .e4f, .e5f, .e6f, .e7f, .e8f, .e9f, .e10f, .ga5, .aF]

/-! ### The conditions of the rules -/

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The least element of the instance in the ambient order (the coordinate of tags
without one). -/
noncomputable def amin (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

/-- The greatest element. -/
noncomputable def amax (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.max' Finset.univ_nonempty

/-- `r` is the successor of `p` in the ambient order. -/
def ANext (p r : A) : Prop := p < r ∧ ∀ z, ¬ (p < z ∧ z < r)

/-- Being a digit. -/
abbrev Dg (a : A) : Prop := WTDig a

/-- The strict order of the instance. -/
def Pr (a b : A) : Prop := WTLe a b ∧ ¬ WTLe b a

/-- The carry update of rule E4: the flag stays up while the digits above `a` read
so far are `1`. -/
def Upd (f : Bool) (a y : A) (bb : Bool) : Prop :=
  f = true ∧ ((Dg y ∧ Pr a y) → bb = true)

/-- Rule E9, branch B: `m` is the greatest element of the address. -/
def OkB (m y : A) (bb : Bool) : Prop := (y = m → bb = true) ∧ (Pr m y → bb = false)

/-- Rule E9, branch B: a violation of the file-segment shape below `m`. -/
def Viol (m y : A) (bb : Bool) : Prop := WTLe y m ∧ (bb = true ↔ ¬ WTHasFirst y)

/-- The condition of a rule on the atom index `j` and the coordinates `p`, `ℓ`, `r` of
the source state, the letter and the target state. -/
def Rule.sem : Rule → (j p l r : A) → Prop
  | .kh1, _, _, _, _ => True
  | .kbeg, _, _, _, r => r = amin A
  | .kbit b, _, p, l, r => l = p ∧ ANext p r ∧ (b = true → Dg l)
  | .kbitL b, _, p, l, _ => l = p ∧ p = amax A ∧ (b = true → Dg l)
  | .ktile, _, _, l, r => WTTile l ∧ r = amin A
  | .ktileE, _, _, l, _ => WTTile l
  | .ksep, _, _, _, r => r = amin A
  | .kfin, _, _, _, _ => True
  | .kh2, _, _, _, _ => True
  | .e1beg, _, _, _, _ => True
  | .e1sep, _, _, _, _ => True
  | .e1loop _, _, _, _, _ => True
  | .e1hit, _, _, _, _ => True
  | .e2start, _, _, l, _ => Dg l
  | .e2loop _, _, _, _, _ => True
  | .e2tile, _, _, _, _ => True
  | .e2sep, _, _, _, _ => True
  | .e2fin, _, _, _, _ => True
  | .e3start b, _, _, l, _ => l = amin A ∧ (b = true ↔ Dg l)
  | .e3loop b, _, _, l, _ => (b = true ↔ Dg l)
  | .e3tile, _, _, _, _ => True
  | .e3next _, _, _, _, _ => True
  | .e4sPre bb f', _, _, l, r => l = amin A ∧ l ≠ r ∧ Dg r ∧ (f' = true ↔ Upd true r l bb)
  | .e4sPost _, _, _, l, r => l = amin A ∧ l = r ∧ Dg r
  | .e4pre f bb f', _, p, l, r => r = p ∧ l ≠ p ∧ (f' = true ↔ Upd f p l bb)
  | .e4toPost _ _, _, p, l, r => r = p ∧ l = p
  | .e4post _ f bb f', _, p, l, r => r = p ∧ (f' = true ↔ Upd f p l bb)
  | .e4tile _ _, _, p, _, r => r = p
  | .e4nxt _ _, _, p, l, r => r = p ∧ l ≠ p
  | .e4hit _, _, p, l, _ => l = p
  | .e5start, _, _, l, r => r = l
  | .e5loop _, _, p, _, r => r = p
  | .e5hit, _, p, l, _ => ¬ WTHoriz p l
  | .e6beg, _, _, _, _ => True
  | .e6sep, _, _, _, _ => True
  | .e6loop _, _, _, _, _ => True
  | .e6hit, _, _, l, _ => ¬ WTEdgeL l
  | .e7start, _, _, l, _ => ¬ WTEdgeR l
  | .e7sep, _, _, _, _ => True
  | .e7fin, _, _, _, _ => True
  | .e8beg, _, _, _, _ => True
  | .e8loop _, _, _, _, _ => True
  | .e8hit, _, _, l, _ => ¬ WTStart l
  | .e9beg, _, _, _, _ => True
  | .e9loopB _, _, _, _, _ => True
  | .e9loopT, _, _, _, _ => True
  | .e9aStart bb, _, _, l, r => l = amin A ∧ WTHasFirst r ∧ (bb = true ↔ (WTLe l r ∧ WTHasFirst l))
  | .e9aLoop bb, _, p, l, r => r = p ∧ (bb = true ↔ (WTLe l p ∧ WTHasFirst l))
  | .e9aHit, _, p, l, _ => ¬ WTFirst p l
  | .e9bStart bb f', _, _, l, r => l = amin A ∧ OkB r l bb ∧ (f' = true ↔ Viol r l bb)
  | .e9bLoop f bb f', _, p, l, r => r = p ∧ OkB p l bb ∧ (f' = true ↔ (f = true ∨ Viol p l bb))
  | .e9bHit, _, _, l, _ => ¬ WTBase l
  | .e10beg, _, _, _, _ => True
  | .e10sep, _, _, _, _ => True
  | .e10loopB _, _, _, _, _ => True
  | .e10loopT, _, _, l, _ => ¬ WTAcc l
  | .e10fin, _, _, _, _ => True
  | .gsStart _, _, _, l, _ => l = amin A
  | .gs1loop _, _, _, _, _ => True
  | .gs1tile, _, _, l, r => r = l
  | .gs2loopB _, _, p, _, r => r = p
  | .gs2loopT, _, p, _, r => r = p
  | .gs2sep, _, p, _, r => r = p
  | .gs3loopB _, _, p, _, r => r = p
  | .gs3loopT, _, p, _, r => r = p
  | .gsHit, _, p, l, _ => ¬ WTVert p l
  | .ga0loop _, _, _, _, _ => True
  | .ga0hit _, j, _, l, _ => l = j
  | .ga1loop _ _, _, _, _, _ => True
  | .ga1tile _, _, _, _, _ => True
  | .ga2loopB _ _, _, _, _, _ => True
  | .ga2loopT _, _, _, _, _ => True
  | .ga2sep _, _, _, _, _ => True
  | .ga3loopB _ _, _, _, _, _ => True
  | .ga3loopT _, _, _, _, _ => True
  | .ga3hit _, j, _, l, _ => l = j
  | .ga4loop _, _, _, _, _ => True
  | .ga4tile, _, _, _, _ => True
  | .atS, _, _, _, _ => True
  | .atD, j, _, l, _ => l = j

/-- A tagged element is well formed when its coordinate is the least element unless its
tag carries a coordinate. -/
def OkS (q : STag × A) : Prop := q.1.coord = true ∨ q.2 = amin A

/-- Well-formed letters. -/
def OkL (l : LTag × A) : Prop := l.1.coord = true ∨ l.2 = amin A

variable (A) in
/-- **The automaton of an atom** of kind `κ` and index `j`. -/
def nfa (κ : Kind) (j : A) : NFA (LTag × A) (STag × A) where
  step q l := {r | ∃ n : Rule, n.applies κ = true ∧ n.tags = (q.1, l.1, r.1) ∧
    OkS q ∧ OkL l ∧ OkS r ∧ n.sem j q.2 l.2 r.2}
  start := {q | q.1 ∈ inits κ ∧ q.2 = amin A}
  accept := {q | q.1 ∈ finals κ ∧ q.2 = amin A}

end Sem

end Proof
