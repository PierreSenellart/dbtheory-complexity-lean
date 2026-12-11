import Mathlib

/-!
# The multi-stack machine computing `δ`

Phase A computes the gaps (highest differing bit) between consecutive elements, as
entries on stack `G`.  Phase B makes one pass over `G` per bit level `j`, maintaining the
automaton of `β` and a binary accumulator for `Pw` split between `AL` (bits below `j`) and
`AH` (bits from `j` on).
-/

namespace Proof.TM

/-- Stacks. -/
inductive K | I | O | G | H | P | Q | X | AH | AL | T
deriving DecidableEq

instance : Fintype K where
  elems := {K.I, K.O, K.G, K.H, K.P, K.Q, K.X, K.AH, K.AL, K.T}
  complete := by intro x; cases x <;> simp

/-- Stack alphabets. -/
abbrev Γ : K → Type := fun _ => Option Bool

/-- Internal state. -/
structure St where
  reg : Option (Option Bool)
  reg2 : Option (Option Bool)
  gc : Fin 3
  mc : Fin 3
  z : Bool
  j4 : Fin 4
  j0 : Bool
  hJ : Bool
  h0 : Bool
  occ : Bool
  more : Bool
  sc : Fin 3
  bS : Bool
  bC : Fin 3
  bO : Bool
deriving DecidableEq

/-- Flattening of the state. -/
def St.toP (s : St) : Option (Option Bool) × Option (Option Bool) × Fin 3 × Fin 3 × Bool × Fin 4 ×
    Bool × Bool × Bool × Bool × Bool × Fin 3 × Bool × Fin 3 × Bool :=
  (s.reg, s.reg2, s.gc, s.mc, s.z, s.j4, s.j0, s.hJ, s.h0, s.occ, s.more, s.sc, s.bS, s.bC, s.bO)

noncomputable instance : Fintype St :=
  Fintype.ofInjective St.toP (by
    intro a b h
    cases a; cases b
    simp only [St.toP, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    subst_vars; rfl)

/-- Initial state. -/
def init : St := ⟨none, none, 0, 0, false, 0, false, false, false, false, false, 0, false, 0, false⟩

/-- Labels. -/
inductive Lab | A0 | A1 | A2 | A3 | A4 | A5 | A6 | C0 | D0 | E0 | E1 | E2 | B0 | B1 | B2 | B3
  | INC | INC2 | B5 | B6 | B7 | B8 | F0 | F1 | F2 | F3
deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.A0, Lab.A1, Lab.A2, Lab.A3, Lab.A4, Lab.A5, Lab.A6, Lab.C0, Lab.D0, Lab.E0,
    Lab.E1, Lab.E2, Lab.B0, Lab.B1, Lab.B2, Lab.B3, Lab.INC, Lab.INC2, Lab.B5, Lab.B6, Lab.B7,
    Lab.B8, Lab.F0, Lab.F1, Lab.F2, Lab.F3}
  complete := by intro x; cases x <;> simp

open Turing.TM2.Stmt

/-- Statements. -/
abbrev Stmt := Turing.TM2.Stmt Γ Lab St

/-- Saturating increment. -/
def inc3 (m : Fin 3) : Fin 3 := if m = 0 then 1 else 2

/-- Saturating addition of a bit. -/
def addb (m : Fin 3) (b : Bool) : Fin 3 := if b then inc3 m else m

/-- Saturating addition. -/
def add3 (m n : Fin 3) : Fin 3 := if h : m.val + n.val ≥ 2 then 2 else ⟨m.val + n.val, by omega⟩

/-- The symbol in the register. -/
def regv (s : St) : Option Bool := s.reg.getD none

/-- The register holds a bit (not a separator). -/
def isBit (s : St) : Bool := match s.reg with | some (some _) => true | _ => false

/-- Xor of the two registers. -/
def xorb (s : St) : Bool := (s.reg == some (some true)) != (s.reg2 == some (some true))

/-- Closing a segment. -/
def closeSeg (s : St) : St := { s with sc := addb s.sc (s.hJ && s.h0), hJ := false, h0 := false }

/-- One step of the automaton of `β`. -/
def bupd (s : St) : St :=
  if s.j4 = 1 then
    (if s.occ then { s with bS := true, bC := 0, bO := s.bO && (!s.bS || s.bC == 1) } else s)
  else if s.j4 = 2 then
    (if s.sc ≠ 0 then { s with bC := add3 s.bC s.sc, bO := s.bO && s.bS } else s)
  else s

/-- Final test of the automaton. -/
def bfinS (s : St) : Bool := s.bO && (!s.bS || s.bC == 1)

/-- Initialization of phase B. -/
def b0upd (s : St) : St :=
  { s with j4 := 0, j0 := true, hJ := false, h0 := false, occ := false,
           more := false, sc := 0, bS := false, bC := 0, bO := true }

/-- Next level. -/
def b7upd (s : St) : St :=
  { s with j4 := s.j4 + 1, j0 := false, occ := false, hJ := false, h0 := false, sc := 0 }

/-- The program. -/
def prog : Lab → Stmt
  | .A0 => pop .I (fun s v => { s with reg := v }) <|
      branch isBit (push .P regv (goto fun _ => .A0))
        (branch (fun s => s.reg.isSome) (goto fun _ => .A1) (goto fun _ => .C0))
  | .A1 => peek .I (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (goto fun _ => .A2) (goto fun _ => .C0)
  | .A2 => pop .P (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .Q regv (goto fun _ => .A2)) (goto fun _ => .A3)
  | .A3 => pop .I (fun s v => { s with reg := v }) <|
      branch isBit
        (pop .Q (fun s v => { s with reg2 := v }) <| push .P regv <|
          push .X (fun s => some (xorb s)) <| goto fun _ => .A3)
        (goto fun _ => .A4)
  | .A4 => pop .Q (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .X regv (goto fun _ => .A4)) (goto fun _ => .A5)
  | .A5 => peek .X (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg == some (some false)) (pop .X (fun s _ => s) (goto fun _ => .A5))
        (load (fun s => { s with mc := 0 }) (goto fun _ => .A6))
  | .A6 => pop .X (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome)
        (push .G (fun _ => some true) <| load (fun s => { s with mc := inc3 s.mc }) <|
          goto fun _ => .A6)
        (push .G (fun s => if s.mc = 1 then some false else none) <|
          load (fun s => { s with gc := inc3 s.gc }) <| goto fun _ => .A1)
  | .C0 => pop .P (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (goto fun _ => .C0) (goto fun _ => .D0)
  | .D0 => goto fun s => if s.gc = 0 then .E0 else if s.gc = 1 then .E1 else .B0
  | .E0 => push .O (fun _ => none) <| push .O (fun _ => some true) <| push .O (fun _ => none) <|
      load (fun _ => init) halt
  | .E1 => push .O (fun _ => none) <| push .O (fun _ => some true) <| push .O (fun _ => none) <|
      pop .G (fun s _ => s) <| goto fun _ => .E2
  | .E2 => pop .G (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .O (fun _ => some true) (goto fun _ => .E2))
        (load (fun _ => init) halt)
  | .B0 => load b0upd <| goto fun _ => .B1
  | .B1 => pop .G (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome)
        (push .H regv <| load (fun s => { s with z := (s.reg == some (some false)), mc := 0 }) <|
          goto fun _ => .B2)
        (goto fun _ => .B5)
  | .B2 => peek .G (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg == some (some true))
        (pop .G (fun s _ => s) <|
          branch (fun s => s.mc == 0) (load (fun s => { s with mc := inc3 s.mc }) <|
            goto fun _ => .B2)
          (push .H (fun _ => some true) <| load (fun s => { s with mc := inc3 s.mc }) <|
            goto fun _ => .B2))
        (goto fun _ => .B3)
  | .B3 => branch (fun s => s.mc == 2)
      (load (fun s => { (closeSeg s) with more := true }) <| goto fun _ => .B1)
      (branch (fun s => s.mc == 1)
        (load (fun s => { s with occ := true, hJ := true, h0 := s.h0 || s.z }) <|
          goto fun s => if s.j0 then .B1 else .INC)
        (load (fun s => { s with h0 := s.h0 || s.z }) <| goto fun _ => .B1))
  | .INC => pop .AH (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg == some (some true)) (push .T (fun _ => some false) <| goto fun _ => .INC)
        (push .AH (fun _ => some true) <| goto fun _ => .INC2)
  | .INC2 => pop .T (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .AH regv <| goto fun _ => .INC2) (goto fun _ => .B1)
  | .B5 => load (fun s => bupd (closeSeg s)) <| goto fun s => if s.j0 then .B7 else .B6
  | .B6 => pop .AH (fun s v => { s with reg := v }) <|
      push .AL (fun s => match s.reg with | some v => v | none => some false) <| goto fun _ => .B7
  | .B7 => load b7upd <|
      branch (fun s => s.more) (load (fun s => { s with more := false }) <| goto fun _ => .B8)
        (goto fun _ => .F0)
  | .B8 => pop .H (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .G regv <| goto fun _ => .B8) (goto fun _ => .B1)
  | .F0 => pop .H (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (goto fun _ => .F0) (goto fun _ => .F1)
  | .F1 => push .O (fun _ => none) <| push .O (fun _ => some true) <| push .O (fun _ => none) <|
      goto fun _ => .F2
  | .F2 => pop .AH (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .AL regv <| goto fun _ => .F2) (goto fun _ => .F3)
  | .F3 => pop .AL (fun s v => { s with reg := v }) <|
      branch (fun s => s.reg.isSome) (push .O regv <| goto fun _ => .F3)
        (push .O (fun s => some (bfinS s)) <| load (fun _ => init) halt)

/-- The machine. -/
noncomputable def tm : Turing.FinTM2 where
  K := K
  k₀ := .I
  k₁ := .O
  Γ := Γ
  Λ := Lab
  main := .A0
  σ := St
  initialState := init
  m := prog

end Proof.TM
