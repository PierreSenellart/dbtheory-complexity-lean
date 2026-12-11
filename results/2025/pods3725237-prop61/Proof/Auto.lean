import Proof.Cond
import Mathlib.Computability.NFA

/-! # The automata of the reduction

All automata share the state space `StTag × B × B`: a tag and two coordinates, a *slot* (an element
remembered) and a *cursor* (the position of the block just read). Blocks are scanned in decreasing
order of the instance's order `WTLe`. The letters are `Fin 8`:
`0 = $`, `1 = !`, `2 = H` (first block of a row), `3 = D` (other block), and `4 + 2b + m` for a cell
with address bit `b` and tile mark `m`. -/

namespace Proof



/-! ### Letters -/

/-- `$` -/
def LDol : Fin 8 := 0
/-- `!` -/
def LBang : Fin 8 := 1
/-- `H` -/
def LH : Fin 8 := 2
/-- `D` -/
def LD : Fin 8 := 3

/-- The letter of a cell. -/
def cellL (b m : Bool) : Fin 8 := ⟨4 + 2 * b.toNat + m.toNat, by cases b <;> cases m <;> decide⟩

/-- Being a cell letter. -/
def isCell (c : Fin 8) : Bool := decide (4 ≤ c.val)
/-- The address bit of a cell letter. -/
def bitOf (c : Fin 8) : Bool := decide (6 ≤ c.val)
/-- The tile mark of a cell letter. -/
def markOf (c : Fin 8) : Bool := decide (c.val % 2 = 1)

@[simp] theorem isCell_cellL (b m : Bool) : isCell (cellL b m) = true := by
  cases b <;> cases m <;> decide
@[simp] theorem bitOf_cellL (b m : Bool) : bitOf (cellL b m) = b := by
  cases b <;> cases m <;> decide
@[simp] theorem markOf_cellL (b m : Bool) : markOf (cellL b m) = m := by
  cases b <;> cases m <;> decide
@[simp] theorem cellL_ne_dol (b m : Bool) : cellL b m ≠ LDol := by cases b <;> cases m <;> decide
@[simp] theorem cellL_ne_bang (b m : Bool) : cellL b m ≠ LBang := by cases b <;> cases m <;> decide
@[simp] theorem cellL_ne_H (b m : Bool) : cellL b m ≠ LH := by cases b <;> cases m <;> decide
@[simp] theorem cellL_ne_D (b m : Bool) : cellL b m ≠ LD := by cases b <;> cases m <;> decide
@[simp] theorem isCell_dol : isCell LDol = false := by decide
@[simp] theorem isCell_bang : isCell LBang = false := by decide
@[simp] theorem isCell_H : isCell LH = false := by decide
@[simp] theorem isCell_D : isCell LD = false := by decide

theorem eq_cellL {c : Fin 8} (h : isCell c = true) : c = cellL (bitOf c) (markOf c) := by
  revert c h; decide

/-! ### Tags -/

/-- Owners: the automaton for `K`, for `L₀`, and for `L_y`. -/
inductive OTag | K | L0 | Ly
  deriving DecidableEq

/-- Tags of `K`. -/
inductive KT
  | start | dollar | fin
  | bs (r0 f a : Bool)
  | blk (r0 f mk on a : Bool)
  deriving DecidableEq

/-- Tags of the gadget `{$!}`. -/
inductive ZT | z0 | z1 | z2
  deriving DecidableEq

/-- Tags of the increment gadget. -/
inductive IT
  | i0 | bs1
  | a (carry : Bool)
  | b (e : Bool)
  | cs (e : Bool) | c (e : Bool)
  | d
  deriving DecidableEq

/-- The violation status in the bottom-row gadget. -/
inductive FV | none | seen1 | done
  deriving DecidableEq

/-- Tags of the bottom-row gadget. -/
inductive FT
  | f0 | f1 | skip | bs
  | a0 (mk : Bool) | a1 (pend : Bool)
  | b (v : FV) (mk : Bool)
  deriving DecidableEq

/-- Tags of the bit gadget `G_y`. -/
inductive GT
  | g0 | dol | bs1 | g1 | g1' (b : Bool) | sk0 (b : Bool) | sk1 (b : Bool) | bs2 (b : Bool)
  | g2 (b : Bool) | g2'
  deriving DecidableEq

/-- Tags of the vertical gadget `G₀`. -/
inductive VT
  | v0 | bang | bs1 | v1 | v1' | sk0 | sk1 | bs2 | v2 | v2'
  deriving DecidableEq

/-- All state tags. -/
inductive StTag
  | K (t : KT) | Z (t : ZT) | I (t : IT) | F (t : FT) | G (t : GT) | V (t : VT)
  deriving DecidableEq

/-! ### Finiteness of the tags -/

instance : Finite OTag :=
  Finite.of_surjective (fun i : Fin 3 => match i with | 0 => OTag.K | 1 => .L0 | _ => .Ly)
    (by intro t; cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

instance : Finite KT :=
  Finite.of_surjective
    (fun x : Fin 5 × Bool × Bool × Bool × Bool × Bool => match x with
      | (0, _) => KT.start | (1, _) => .dollar | (2, _) => .fin
      | (3, a, b, c, _) => .bs a b c | (_, a, b, c, d, e) => .blk a b c d e)
    (by
      intro t
      cases t
      exacts [⟨(0, default), rfl⟩, ⟨(1, default), rfl⟩, ⟨(2, default), rfl⟩,
        ⟨(3, _, _, _, default), rfl⟩, ⟨(4, _, _, _, _, _), rfl⟩])

instance : Finite ZT :=
  Finite.of_surjective (fun i : Fin 3 => match i with | 0 => ZT.z0 | 1 => .z1 | _ => .z2)
    (by intro t; cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

instance : Finite IT :=
  Finite.of_surjective
    (fun x : Fin 7 × Bool => match x with
      | (0, _) => IT.i0 | (1, _) => .bs1 | (2, b) => .a b | (3, b) => .b b
      | (4, b) => .cs b | (5, b) => .c b | (_, _) => .d)
    (by
      intro t
      cases t
      exacts [⟨(0, default), rfl⟩, ⟨(1, default), rfl⟩, ⟨(2, _), rfl⟩, ⟨(3, _), rfl⟩,
        ⟨(4, _), rfl⟩, ⟨(5, _), rfl⟩, ⟨(6, default), rfl⟩])

instance : Finite FV :=
  Finite.of_surjective (fun i : Fin 3 => match i with | 0 => FV.none | 1 => .seen1 | _ => .done)
    (by intro t; cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

instance : Finite FT :=
  Finite.of_surjective
    (fun x : Fin 7 × FV × Bool => match x with
      | (0, _) => FT.f0 | (1, _) => .f1 | (2, _) => .skip | (3, _) => .bs
      | (4, _, b) => .a0 b | (5, _, b) => .a1 b | (_, v, b) => .b v b)
    (by
      intro t
      cases t
      exacts [⟨(0, .none, default), rfl⟩, ⟨(1, .none, default), rfl⟩, ⟨(2, .none, default), rfl⟩,
        ⟨(3, .none, default), rfl⟩, ⟨(4, .none, _), rfl⟩, ⟨(5, .none, _), rfl⟩, ⟨(6, _, _), rfl⟩])

instance : Finite GT :=
  Finite.of_surjective
    (fun x : Fin 10 × Bool => match x with
      | (0, _) => GT.g0 | (1, _) => .dol | (2, _) => .bs1 | (3, _) => .g1 | (4, b) => .g1' b
      | (5, b) => .sk0 b | (6, b) => .sk1 b | (7, b) => .bs2 b | (8, b) => .g2 b | (_, _) => .g2')
    (by
      intro t
      cases t
      exacts [⟨(0, default), rfl⟩, ⟨(1, default), rfl⟩, ⟨(2, default), rfl⟩, ⟨(3, default), rfl⟩,
        ⟨(4, _), rfl⟩, ⟨(5, _), rfl⟩, ⟨(6, _), rfl⟩, ⟨(7, _), rfl⟩, ⟨(8, _), rfl⟩,
        ⟨(9, default), rfl⟩])

instance : Finite VT :=
  Finite.of_surjective
    (fun i : Fin 10 => match i with
      | 0 => VT.v0 | 1 => .bang | 2 => .bs1 | 3 => .v1 | 4 => .v1' | 5 => .sk0 | 6 => .sk1
      | 7 => .bs2 | 8 => .v2 | _ => .v2')
    (by
      intro t
      cases t
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
        ⟨8, rfl⟩, ⟨9, rfl⟩])

instance : Finite StTag :=
  Finite.of_surjective
    (fun x : KT ⊕ ZT ⊕ IT ⊕ FT ⊕ GT ⊕ VT => match x with
      | .inl t => StTag.K t | .inr (.inl t) => .Z t | .inr (.inr (.inl t)) => .I t
      | .inr (.inr (.inr (.inl t))) => .F t | .inr (.inr (.inr (.inr (.inl t)))) => .G t
      | .inr (.inr (.inr (.inr (.inr t)))) => .V t)
    (by
      intro t
      cases t
      exacts [⟨.inl _, rfl⟩, ⟨.inr (.inl _), rfl⟩, ⟨.inr (.inr (.inl _)), rfl⟩,
        ⟨.inr (.inr (.inr (.inl _))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl _)))), rfl⟩,
        ⟨.inr (.inr (.inr (.inr (.inr _)))), rfl⟩])

/-! ### Building blocks of the conditions

Variables of a transition: `0` the owner coordinate, `1, 2` the slot and cursor of the source,
`3, 4` those of the target. -/

/-- A Boolean as a condition. -/
def bc (b : Bool) : Cond (Fin 5) := if b then .tru else .fal
/-- `b → φ`. -/
def bimp (b : Bool) (φ : Cond (Fin 5)) : Cond (Fin 5) := if b then φ else .tru
/-- `b ↔ φ`. -/
def biff (b : Bool) (φ : Cond (Fin 5)) : Cond (Fin 5) := if b then φ else .not φ
/-- Conjunction. -/
infixr:35 " ⋏ " => Cond.and

/-- Source slot and cursor are pinned to the ambient minimum. -/
def pads : Cond (Fin 5) := .amin 1 ⋏ .amin 2
/-- Target slot and cursor are pinned to the ambient minimum. -/
def padt : Cond (Fin 5) := .amin 3 ⋏ .amin 4
/-- The target cursor is the next scanned position (blocks are scanned in decreasing order). -/
def nxt (atStart : Bool) : Cond (Fin 5) :=
  if atStart then .amin 2 ⋏ .wlast 4 else .wsucc 4 2
/-- The source cursor is the last scanned position of a block. -/
def endB : Cond (Fin 5) := .wfirst 2
/-- Start letters `H` or `D`. -/
def isStart (c : Fin 8) : Bool := c = LH || c = LD

/-! ### `K` -/

/-- Reading a cell in `K`. -/
def cellK (r0 f mk on a : Bool) (b m : Bool) (mk' on' a' : Bool) : Cond (Fin 5) :=
  bimp b (.dig 4) ⋏ bc (!(f && b)) ⋏
  biff on' (if on then (if b then .tru else .not (.dig 4)) else .fal) ⋏
  (if m then
    bc (!mk && mk') ⋏ .tile 4 ⋏ (if f then .edgeL 4 else .horiz 1 4) ⋏ bimp (r0 && f) (.start 4) ⋏
      .eq 3 4 ⋏ biff a' (if a then .tru else .acc 4)
  else bc (mk' == mk && a' == a) ⋏ .eq 3 1)

/-- Transitions of `K`. -/
def kStep : KT → Fin 8 → KT → Cond (Fin 5)
  | .start, c, .dollar => bc (c = LDol) ⋏ pads ⋏ padt
  | .dollar, c, .fin => bc (c = LBang) ⋏ pads ⋏ padt
  | .dollar, c, .bs r0 f a => bc (c = LH && r0 && f && !a) ⋏ pads ⋏ padt ⋏ .lin
  | .bs r0 f a, c, .blk r0' f' mk' on' a' =>
      bc (isCell c && r0' == r0 && f' == f) ⋏ nxt true ⋏
        cellK r0 f false true a (bitOf c) (markOf c) mk' on' a'
  | .blk r0 f mk on a, c, .blk r0' f' mk' on' a' =>
      bc (isCell c && r0' == r0 && f' == f) ⋏ nxt false ⋏
        cellK r0 f mk on a (bitOf c) (markOf c) mk' on' a'
  | .blk r0 _f mk on a, c, .bs r0' f' a' =>
      .or (bc (c = LD && mk && !on && r0' == r0 && !f' && a' == a) ⋏ endB ⋏ .eq 3 1 ⋏ .amin 4)
        (bc (c = LH && mk && on && !r0' && f' && !a') ⋏ endB ⋏ .edgeR 1 ⋏ .eq 3 1 ⋏ .amin 4)
  | .blk _ _ mk on a, c, .fin => bc (c = LBang && mk && on && a) ⋏ endB ⋏ .edgeR 1 ⋏ padt
  | _, _, _ => .fal

/-! ### `{$!}` -/

/-- Transitions of the gadget `{$!}`. -/
def zStep : ZT → Fin 8 → ZT → Cond (Fin 5)
  | .z0, c, .z1 => bc (c = LDol) ⋏ pads ⋏ padt
  | .z1, c, .z2 => bc (c = LBang) ⋏ pads ⋏ padt
  | _, _, _ => .fal

/-! ### Increments -/

/-- A cell read in the first block before the digit is chosen (`st`: at block start). -/
def incA (st carry : Bool) (c : Fin 8) : IT → Cond (Fin 5)
  | .a carry' => bc (isCell c) ⋏ .amin 1 ⋏ nxt st ⋏ .amin 3 ⋏
      biff carry' (if carry then (if bitOf c then .tru else .not (.dig 4)) else .fal)
  | .b e => bc (isCell c && e == (bitOf c ^^ carry)) ⋏ .amin 1 ⋏ nxt st ⋏ .dig 4 ⋏ .eq 3 4
  | _ => .fal

/-- A cell read in the second block (`st`: at block start). -/
def incC (st e : Bool) (c : Fin 8) : IT → Cond (Fin 5)
  | .c e' => bc (isCell c && e' == e) ⋏ nxt st ⋏ .eq 3 1 ⋏ .not (.eq 4 1)
  | .d => bc (isCell c && bitOf c != e) ⋏ nxt st ⋏ .eq 4 1 ⋏ .amin 3
  | _ => .fal

/-- Transitions of the increment gadget. -/
def iStep : IT → Fin 8 → IT → Cond (Fin 5)
  | .i0, c, .bs1 => bc (isStart c) ⋏ pads ⋏ padt
  | .bs1, c, t => incA true true c t
  | .a carry, c, t => incA false carry c t
  | .b e, c, .b e' => bc (isCell c && e' == e) ⋏ nxt false ⋏ .eq 3 1
  | .b e, c, .cs e' => bc (c = LD && e' == e) ⋏ endB ⋏ .eq 3 1 ⋏ .amin 4
  | .cs e, c, t => incC true e c t
  | .c e, c, t => incC false e c t
  | .d, c, .d => bc (isCell c) ⋏ nxt false ⋏ .amin 1 ⋏ .amin 3
  | _, _, _ => .fal

/-! ### The bottom row -/

/-- Branch A of the bottom-row gadget, before the largest bit `x` (`st`: at block start). -/
def firstA0 (st mk : Bool) (c : Fin 8) : FT → Cond (Fin 5)
  | .a0 mk' => bc (isCell c && !bitOf c) ⋏ nxt st ⋏
      (if markOf c then bc (!mk && mk') ⋏ .eq 3 4 else bc (mk' == mk) ⋏ .eq 3 1)
  | .a1 p => bc (isCell c && bitOf c) ⋏ nxt st ⋏ .has 4 ⋏
      (match mk, markOf c, p with
        | false, false, true => .eq 3 4
        | false, true, false => .not (.wtf 4 4) ⋏ .amin 3
        | true, false, false => .not (.wtf 4 1) ⋏ .amin 3
        | _, _, _ => .fal)
  | _ => .fal

/-- The violation status of branch B. -/
def fvStep (b : Bool) : FV → FV → Cond (Fin 5)
  | .none, .done => bc b ⋏ .not (.has 4)
  | .none, .seen1 => bc b ⋏ .has 4
  | .none, .none => bc (!b)
  | .seen1, .done => biff b (.not (.has 4))
  | .seen1, .seen1 => biff b (.has 4)
  | .done, .done => .tru
  | _, _ => .fal

/-- Branch B of the bottom-row gadget (`st`: at block start). -/
def firstB (st : Bool) (v : FV) (mk : Bool) (c : Fin 8) : FT → Cond (Fin 5)
  | .b v' mk' => bc (isCell c) ⋏ nxt st ⋏ .amin 1 ⋏ .amin 3 ⋏ fvStep (bitOf c) v v' ⋏
      (if markOf c then bc (!mk && mk') ⋏ .not (.base 4) else bc (mk' == mk))
  | _ => .fal

/-- Transitions of the bottom-row gadget. -/
def fStep : FT → Fin 8 → FT → Cond (Fin 5)
  | .f0, c, .f1 => bc (c = LDol) ⋏ pads ⋏ padt
  | .f1, c, .skip => bc (c = LH) ⋏ pads ⋏ padt
  | .skip, c, .skip => bc (isCell c || c = LD) ⋏ pads ⋏ padt
  | .skip, c, .bs => bc (c = LD) ⋏ pads ⋏ padt
  | .bs, c, t => .or (.amin 1 ⋏ firstA0 true false c t) (firstB true .none false c t)
  | .a0 mk, c, t => firstA0 false mk c t
  | .a1 p, c, .a1 p' => bc (isCell c) ⋏ nxt false ⋏ biff (bitOf c) (.has 4) ⋏
      (match p, markOf c, p' with
        | true, true, false => .not (.wtf 1 4) ⋏ .amin 3
        | true, false, true => .eq 3 1
        | false, false, false => .amin 1 ⋏ .amin 3
        | _, _, _ => .fal)
  | .b v mk, c, t => firstB false v mk c t
  | _, _, _ => .fal

/-! ### The bit gadget `G_y` (owner coordinate `0` is `y`) -/

/-- A cell of the first block. -/
def bitG1 (st : Bool) (c : Fin 8) : GT → Cond (Fin 5)
  | .g1 => bc (isCell c) ⋏ nxt st ⋏ .not (.eq 4 0) ⋏ .amin 1 ⋏ .amin 3
  | .g1' b => bc (isCell c && b == bitOf c) ⋏ nxt st ⋏ .eq 4 0 ⋏ .amin 1 ⋏ .amin 3
  | _ => .fal

/-- A cell of the second block. -/
def bitG2 (st b : Bool) (c : Fin 8) : GT → Cond (Fin 5)
  | .g2 b' => bc (isCell c && b' == b) ⋏ nxt st ⋏ .not (.eq 4 0) ⋏ .amin 1 ⋏ .amin 3
  | .g2' => bc (isCell c && bitOf c == b) ⋏ nxt st ⋏ .eq 4 0 ⋏ .amin 1 ⋏ .amin 3
  | _ => .fal

/-- Transitions of `G_y`. -/
def gStep : GT → Fin 8 → GT → Cond (Fin 5)
  | .g0, c, .dol => bc (c = LDol) ⋏ pads ⋏ padt
  | .g0, c, .bs1 => bc (isStart c) ⋏ pads ⋏ padt
  | .bs1, c, t => bitG1 true c t
  | .g1, c, t => bitG1 false c t
  | .g1' b, c, .g1' b' => bc (isCell c && b' == b) ⋏ nxt false ⋏ .amin 1 ⋏ .amin 3
  | .g1' b, c, .sk0 b' => bc (c = LD && b' == b) ⋏ endB ⋏ .amin 1 ⋏ padt
  | .g1' b, c, .sk1 b' => bc (c = LH && b' == b) ⋏ endB ⋏ .amin 1 ⋏ padt
  | .g1' b, c, .bs2 b' => bc (c = LH && b' == b) ⋏ endB ⋏ .amin 1 ⋏ padt
  | .sk0 b, c, .sk0 b' => bc ((isCell c || c = LD) && b' == b) ⋏ pads ⋏ padt
  | .sk0 b, c, .sk1 b' => bc (c = LH && b' == b) ⋏ pads ⋏ padt
  | .sk0 b, c, .bs2 b' => bc (c = LH && b' == b) ⋏ pads ⋏ padt
  | .sk1 b, c, .sk1 b' => bc ((isCell c || c = LD) && b' == b) ⋏ pads ⋏ padt
  | .sk1 b, c, .bs2 b' => bc (c = LD && b' == b) ⋏ pads ⋏ padt
  | .bs2 b, c, t => bitG2 true b c t
  | .g2 b, c, t => bitG2 false b c t
  | .g2', c, .g2' => bc (isCell c) ⋏ nxt false ⋏ .amin 1 ⋏ .amin 3
  | _, _, _ => .fal

/-! ### The vertical gadget `G₀` -/

/-- A cell of the first block. -/
def vertV1 (st : Bool) (c : Fin 8) : VT → Cond (Fin 5)
  | .v1 => bc (isCell c && !markOf c) ⋏ nxt st ⋏ .amin 1 ⋏ .amin 3
  | .v1' => bc (isCell c && markOf c) ⋏ nxt st ⋏ .amin 1 ⋏ .eq 3 4
  | _ => .fal

/-- A cell of the second block. -/
def vertV2 (st : Bool) (c : Fin 8) : VT → Cond (Fin 5)
  | .v2 => bc (isCell c && !markOf c) ⋏ nxt st ⋏ .eq 3 1
  | .v2' => bc (isCell c && markOf c) ⋏ nxt st ⋏ .not (.vert 1 4) ⋏ .amin 3
  | _ => .fal

/-- Transitions of `G₀`. -/
def vStep : VT → Fin 8 → VT → Cond (Fin 5)
  | .v0, c, .bang => bc (c = LBang) ⋏ pads ⋏ padt
  | .v0, c, .bs1 => bc (isStart c) ⋏ pads ⋏ padt
  | .bs1, c, t => vertV1 true c t
  | .v1, c, t => vertV1 false c t
  | .v1', c, .v1' => bc (isCell c && !markOf c) ⋏ nxt false ⋏ .eq 3 1
  | .v1', c, .sk0 => bc (c = LD) ⋏ endB ⋏ .eq 3 1 ⋏ .amin 4
  | .v1', c, .sk1 => bc (c = LH) ⋏ endB ⋏ .eq 3 1 ⋏ .amin 4
  | .v1', c, .bs2 => bc (c = LH) ⋏ endB ⋏ .eq 3 1 ⋏ .amin 4
  | .sk0, c, .sk0 => bc (isCell c || c = LD) ⋏ .eq 3 1 ⋏ .amin 2 ⋏ .amin 4
  | .sk0, c, .sk1 => bc (c = LH) ⋏ .eq 3 1 ⋏ .amin 2 ⋏ .amin 4
  | .sk0, c, .bs2 => bc (c = LH) ⋏ .eq 3 1 ⋏ .amin 2 ⋏ .amin 4
  | .sk1, c, .sk1 => bc (isCell c || c = LD) ⋏ .eq 3 1 ⋏ .amin 2 ⋏ .amin 4
  | .sk1, c, .bs2 => bc (c = LD) ⋏ .eq 3 1 ⋏ .amin 2 ⋏ .amin 4
  | .bs2, c, t => vertV2 true c t
  | .v2, c, t => vertV2 false c t
  | .v2', c, .v2' => bc (isCell c && !markOf c) ⋏ nxt false ⋏ .amin 1 ⋏ .amin 3
  | _, _, _ => .fal

/-! ### All transitions, initial and final states -/

/-- Transitions of the automaton of an owner. -/
def stepCond : OTag → StTag → Fin 8 → StTag → Cond (Fin 5)
  | .K, .K s, c, .K t => kStep s c t
  | .L0, .Z s, c, .Z t => zStep s c t
  | .Ly, .Z s, c, .Z t => zStep s c t
  | .L0, .I s, c, .I t => iStep s c t
  | .Ly, .I s, c, .I t => iStep s c t
  | .L0, .F s, c, .F t => fStep s c t
  | .Ly, .F s, c, .F t => fStep s c t
  | .L0, .V s, c, .V t => vStep s c t
  | .Ly, .G s, c, .G t => gStep s c t
  | _, _, _, _ => .fal

/-- Pinned coordinates of a state. -/
def pads3 : Cond (Fin 3) := .amin 1 ⋏ .amin 2

/-- Initial states. -/
def initCond : OTag → StTag → Cond (Fin 3)
  | .K, .K .start => pads3
  | .L0, .Z .z0 => pads3
  | .Ly, .Z .z0 => pads3
  | .L0, .I .i0 => pads3
  | .Ly, .I .i0 => pads3
  | .L0, .F .f0 => pads3
  | .Ly, .F .f0 => pads3
  | .L0, .V .v0 => pads3
  | .Ly, .G .g0 => pads3
  | _, _ => .fal

/-- At the end of a block, with an empty slot. -/
def endS : Cond (Fin 3) := .amin 1 ⋏ .wfirst 2

/-- Final states. -/
def finalCond : OTag → StTag → Cond (Fin 3)
  | .K, .K .fin => pads3
  | .L0, .Z .z2 => pads3
  | .Ly, .Z .z2 => pads3
  | .L0, .I .d => endS
  | .Ly, .I .d => endS
  | .L0, .F (.a1 false) => endS
  | .Ly, .F (.a1 false) => endS
  | .L0, .F (.b .done true) => endS
  | .Ly, .F (.b .done true) => endS
  | .L0, .V .v2' => endS
  | .L0, .V .bang => pads3
  | .Ly, .G .g2' => endS
  | .Ly, .G .dol => pads3
  | _, _ => .fal

/-! ### The automata -/

section Semantics

variable {B : Type} [FirstOrder.Language.wtile.Structure B] [LinearOrder B]

/-- The automaton of an owner, with owner coordinate `y`. -/
def semNFA (o : OTag) (y : B) : NFA (Fin 8) (StTag × B × B) where
  step s c := {t | (stepCond o s.1 c t.1).eval ![y, s.2.1, s.2.2, t.2.1, t.2.2]}
  start := {s | (initCond o s.1).eval ![y, s.2.1, s.2.2]}
  accept := {s | (finalCond o s.1).eval ![y, s.2.1, s.2.2]}

end Semantics

end Proof
