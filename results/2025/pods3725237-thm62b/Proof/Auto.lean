import Proof.Basic

/-!
# The automata of the reduction

All automata read words over `Proof.Lt`. Their states are a tag together with two
elements of the instance (a position in a block, and a parameter); transitions are
given by guards (`Proof.Gd`) on the atom's tuple, the source and the target.

* `Proof.ENFA`: the *error* automaton, anchored at `▷`: it accepts a prefix of an
  encoding as soon as it witnesses a violation of the format or of a local tiling
  constraint.
* `Proof.GNFA k`: the automata whose intersection detects vertical errors.
* `Proof.KNFA`: the fixed language `▷ (Σ ∖ {▷, ◁, z₁, z₂})* ◁`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- Scanner kinds of the error automaton. -/
inductive ESc | rz | lr | sl | re | el | er | ix | iy | io | hx | hy | f0 | fa | fb
  deriving DecidableEq

instance : Finite ESc := by
  refine Finite.of_surjective (fun i : Fin 14 =>
    [ESc.rz, .lr, .sl, .re, .el, .er, .ix, .iy, .io, .hx, .hy, .f0, .fa, .fb].getD i.val .rz) ?_
  intro x
  cases x
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
    ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩]

/-- Flags carried by a scanner. -/
abbrev Dat := Fin 4 → Bool

/-- States of the error automaton. -/
inductive EQ | a0 | h | f | fr | acc | scan (s : ESc) (d : Dat) | out (s : ESc) (d : Dat)
  deriving DecidableEq

instance : Finite EQ := by
  refine Finite.of_injective (β := Fin 5 ⊕ (ESc × Dat) ⊕ (ESc × Dat)) (fun q => match q with
    | .a0 => Sum.inl 0 | .h => Sum.inl 1 | .f => Sum.inl 2 | .fr => Sum.inl 3 | .acc => Sum.inl 4
    | .scan s d => Sum.inr (Sum.inl (s, d)) | .out s d => Sum.inr (Sum.inr (s, d))) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

/-- Kinds of the vertical-check atoms. -/
inductive LK | d1 | d2 | tl | dg
  deriving DecidableEq

instance : Finite LK := by
  refine Finite.of_surjective (fun i : Fin 4 => [LK.d1, .d2, .tl, .dg].getD i.val .d1) ?_
  intro x
  cases x
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- States of the vertical-check automata. -/
inductive GQ | g0 | gx (d : Dat) | gm (d : Dat) | gy (d : Dat) | gout (d : Dat)
  deriving DecidableEq

instance : Finite GQ := by
  refine Finite.of_injective (β := Option (Fin 4 × Dat)) (fun q => match q with
    | .g0 => none | .gx d => some (0, d) | .gm d => some (1, d) | .gy d => some (2, d)
    | .gout d => some (3, d)) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

/-- Variables of transition guards: the atom's tuple, the source's, the target's. -/
abbrev V3 := Fin 3 × Fin 2

/-- The atom's first coordinate. -/
abbrev aE : V3 := (0, 0)
/-- The source's position. -/
abbrev sE : V3 := (1, 0)
/-- The source's parameter. -/
abbrev sX : V3 := (1, 1)
/-- The target's position. -/
abbrev tE : V3 := (2, 0)
/-- The target's parameter. -/
abbrev tX : V3 := (2, 1)

/-- Variables of guards on two tuples: the atom's and the source's (or the other
argument's). -/
abbrev V2 := Fin 2 × Fin 2

/-- The atom's first coordinate, among two tuples. -/
abbrev aE2 : V2 := (0, 0)
/-- The source's position, among two tuples. -/
abbrev sE2 : V2 := (1, 0)
/-- The source's parameter, among two tuples. -/
abbrev sX2 : V2 := (1, 1)

/-- Two tuples among three. -/
def emb (p : V2) : V3 := (Fin.castSucc p.1, p.2)

open Gd

/-- Being a digit. -/
abbrev gDig {V : Type} (x : V) : Gd V := r1 wtDig x

/-- The iff of two guards. -/
def giff {V : Type} (g h : Gd V) : Gd V := or (and g h) (and (not g) (not h))

@[simp] theorem sem_giff {V A : Type} [Language.wtile.Structure A] [LinearOrder A] (g h : Gd V)
    (v : V → A) : (giff g h).sem v ↔ (g.sem v ↔ h.sem v) := by
  simp only [giff, sem]; tauto

/-! ### The error automaton -/

/-- The flags of a scanner of the error automaton after reading a letter `bl b m` at
the source's position. -/
def eUpd : ESc → Dat → Bool → Bool → Fin 4 → Gd V2
  | .rz, d, b, _, 0 => or (ofBool (d 0)) (and (ofBool b) (gDig sE2))
  | .lr, d, _, m, 0 => or (ofBool (d 0)) (and (ofBool m) (r1 wtAcc sE2))
  | .sl, d, _, m, 0 => or (ofBool (d 0)) (ofBool m)
  | .sl, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r1 wtTile sE2)))
  | .re, d, b, _, 0 => and (ofBool (d 0)) (or (not (gDig sE2)) (ofBool b))
  | .el, d, b, _, 0 => and (ofBool (d 0)) (or (not (gDig sE2)) (ofBool !b))
  | .el, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r1 wtEdgeL sE2)))
  | .er, d, b, _, 0 => and (ofBool (d 0)) (or (not (gDig sE2)) (ofBool b))
  | .er, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r1 wtEdgeR sE2)))
  | .ix, d, b, _, 0 => or (and (eq sE2 sX2) (ofBool b)) (and (not (eq sE2 sX2)) (ofBool (d 0)))
  | .ix, d, b, _, 1 => and (ofBool (d 1)) (or (not (and (ofBool (d 2)) (gDig sE2))) (ofBool b))
  | .ix, d, _, _, 2 => or (ofBool (d 2)) (eq sE2 sX2)
  | .iy, d, b, _, 3 => or (ofBool (d 3)) (and (eq sE2 sX2) (ofBool (b != (d 0 ^^ d 1))))
  | .io, d, b, _, 0 => and (ofBool (d 0)) (or (not (gDig sE2)) (ofBool b))
  | .hx, d, _, m, 0 => or (ofBool (d 0)) (and (ofBool m) (eq sE2 sX2))
  | .hy, d, _, m, 0 => or (ofBool (d 0)) (and (ofBool m) (not (r2 wtHoriz sX2 sE2)))
  | .f0, d, b, _, 0 => and (ofBool (d 0)) (or (not (gDig sE2)) (ofBool !b))
  | .f0, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r1 wtStart sE2)))
  | .fa, d, b, _, 0 =>
    and (ofBool (d 0)) (giff (and (gDig sE2) (ofBool b)) (and (r2 wtLe sE2 sX2) (hasFirst sE2)))
  | .fa, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r2 wtFirst sX2 sE2)))
  | .fb, d, b, _, 0 => or (ofBool (d 0)) (and (hasFirst sE2) (not (and (gDig sE2) (ofBool b))))
  | .fb, d, b, _, 1 =>
    or (ofBool (d 1)) (and (and (gDig sE2) (ofBool b)) (or (not (hasFirst sE2)) (ofBool (d 0))))
  | .fb, d, _, m, 2 => or (ofBool (d 2)) (and (ofBool m) (not (r1 wtBase sE2)))
  | _, d, _, _, i => ofBool (d i)

/-- The guard saying that the new flags are `d'`. -/
def updG (u : Fin 4 → Gd V2) (d' : Dat) : Gd V3 :=
  (and (iff (d' 0) (u 0)) (and (iff (d' 1) (u 1)) (and (iff (d' 2) (u 2)) (iff (d' 3) (u 3))))).map
    emb

/-- The initial flags of each scanner. -/
def eInit0 : ESc → Dat
  | .re => ![true, false, false, false]
  | .el => ![true, false, false, false]
  | .er => ![true, false, false, false]
  | .ix => ![false, true, false, false]
  | .io => ![true, false, false, false]
  | .f0 => ![true, false, false, false]
  | .fa => ![true, false, false, false]
  | _ => ![false, false, false, false]

/-- The scanners entered from the floating state `f`. -/
def fEntry : ESc → Bool
  | .sl | .re | .el | .er | .ix | .io | .hx => true
  | _ => false

/-- The scanners entered after a row boundary. -/
def hEntry : ESc → Bool
  | .rz | .lr => true
  | _ => false

/-- The scanners entered in the first row. -/
def frEntry : ESc → Bool
  | .f0 | .fa | .fb => true
  | _ => false

/-- The guard on the parameter guessed on entering a scanner. -/
def entryG : ESc → Gd V3
  | .ix => gDig tX
  | .fa => hasFirst tX
  | _ => tt

/-- The flags carried from the first to the second block of an increment check. -/
def ixToIy (d : Dat) : Dat := ![d 0, d 1, false, false]

/-- Transitions out of the end of a scanner. -/
def outNext : ESc → Dat → Lt → EQ → Gd V3
  | .lr, d, .cel, .scan .lr d' =>
    if d 0 = false ∧ d' = eInit0 .lr then minW tE else ff
  | .lr, d, .stop, .acc => ofBool (!d 0)
  | .sl, _, .bl _ _, .acc => tt
  | .re, d, .sep, .acc => ofBool (!d 0)
  | .re, d, .stop, .acc => ofBool (!d 0)
  | .ix, d, .cel, .scan .iy d' => if d' = ixToIy d then and (minW tE) (eq tX sX) else ff
  | .io, d, .cel, .acc => ofBool (d 0)
  | .hx, d, .cel, .scan .hy d' =>
    if d 0 = true ∧ d' = eInit0 .hy then and (minW tE) (eq tX sX) else ff
  | _, _, _, _ => ff

/-- Being a block letter, as a Boolean. -/
def Lt.isBlB : Lt → Bool
  | .bl _ _ => true
  | _ => false

/-- Transitions of the error automaton. -/
def eNext : EQ → Lt → EQ → Gd V3
  | .a0, .start, .h => tt
  | .a0, .start, .f => tt
  | .a0, .start, .fr => tt
  | .a0, .start, .acc => not lin
  | .f, _, .f => tt
  | .f, .sep, .h => tt
  | .f, .cel, .scan s d => if fEntry s ∧ d = eInit0 s then and (minW tE) (entryG s) else ff
  | .h, ℓ, .acc => if ℓ = .cel then ff else tt
  | .h, .cel, .scan s d => if hEntry s ∧ d = eInit0 s then minW tE else ff
  | .fr, ℓ, .fr => if ℓ = .sep then ff else tt
  | .fr, .cel, .scan s d => if frEntry s ∧ d = eInit0 s then and (minW tE) (entryG s) else ff
  | .scan s d, .bl b m, .scan s' d' =>
    if s = s' then
      and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX) (updG (eUpd s d b m) d')))
    else ff
  | .scan s d, .bl b m, .out s' d' =>
    if s = s' then and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (eUpd s d b m) d')))
    else ff
  | .scan .sl _, ℓ, .acc => if ℓ.isBlB then ff else tt
  | .out s d, ℓ, q' => outNext s d ℓ q'
  | _, _, _ => ff

/-- Accepting ends of scanners. -/
def eFinB : ESc → Dat → Bool
  | .rz, d => d 0
  | .sl, d => !d 0 || d 1
  | .el, d => d 0 && d 1
  | .er, d => d 0 && d 1
  | .f0, d => d 0 && d 1
  | .fa, d => d 0 && d 1
  | .fb, d => d 1 && d 2
  | .iy, d => d 3
  | .hy, d => d 0
  | _, _ => false

/-- Accepting states of the error automaton. -/
def eFinal : EQ → Bool
  | .acc => true
  | .out s d => eFinB s d
  | _ => false

/-! ### The vertical-check automata -/

/-- The flags of the scanners of a vertical check: `y = false` for the first block,
`y = true` for the second. -/
def gUpd : LK → Bool → Dat → Bool → Bool → Fin 4 → Gd V2
  | .tl, false, d, _, m, 0 => or (ofBool (d 0)) (and (ofBool m) (eq sE2 sX2))
  | .dg, false, d, b, _, 0 =>
    or (and (eq sE2 aE2) (ofBool b)) (and (not (eq sE2 aE2)) (ofBool (d 0)))
  | .tl, true, d, _, m, 1 => or (ofBool (d 1)) (and (ofBool m) (not (r2 wtVert sX2 sE2)))
  | .dg, true, d, b, _, 1 => or (ofBool (d 1)) (and (eq sE2 aE2) (ofBool (b == d 0)))
  | _, _, d, _, _, i => ofBool (d i)

/-- The flags between the two blocks of a vertical check: the second flag counts the
row separators, the last two record the poison letters. -/
def gmUpd (d : Dat) : Lt → Dat
  | .sep => ![d 0, true, d 2, d 3]
  | .z1 => ![d 0, d 1, true, d 3]
  | .z2 => ![d 0, d 1, d 2, true]
  | _ => d

/-- A letter between the two blocks is allowed: at most one row separator. -/
def gmOk (d : Dat) : Lt → Bool
  | .sep => !d 1
  | _ => true

/-- Transitions of the vertical check of kind `k`. -/
def gNext (k : LK) : GQ → Lt → GQ → Gd V3
  | .g0, .cel, .gx d => if d = ![false, false, false, false] then minW tE else ff
  | .gx d, .bl b m, .gx d' =>
    and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX) (updG (gUpd k false d b m) d')))
  | .gx d, .bl b m, .gm d' =>
    and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (gUpd k false d b m) d')))
  | .gm d, ℓ, .gm d' =>
    if d' = gmUpd d ℓ ∧ gmOk d ℓ = true then and (eq tE sE) (eq tX sX) else ff
  | .gm d, .cel, .gy d' =>
    if d 1 = true ∧ d' = ![d 0, false, d 2, d 3] then and (minW tE) (eq tX sX) else ff
  | .gy d, .bl b m, .gy d' =>
    and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX) (updG (gUpd k true d b m) d')))
  | .gy d, .bl b m, .gout d' =>
    and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (gUpd k true d b m) d')))
  | _, _, _ => ff

/-- Accepting ends of the vertical checks. -/
def gFinB : LK → Dat → Bool
  | .d1, d => !d 2
  | .d2, d => !d 3
  | .tl, d => (d 0 && d 1) || d 2
  | .dg, d => d 1 || d 2

/-- Accepting states of the vertical check of kind `k`. -/
def gFinal (k : LK) : GQ → Bool
  | .gout d => gFinB k d
  | _ => false

/-! ### The automata, on an instance -/

section Instance

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The assignment of the variables of a transition guard. -/
def asg3 (va vs vt : Fin 2 → A) : V3 → A := fun p => ![va, vs, vt] p.1 p.2

@[simp] theorem asg3_a (va vs vt : Fin 2 → A) (i : Fin 2) : asg3 va vs vt (0, i) = va i := rfl
@[simp] theorem asg3_s (va vs vt : Fin 2 → A) (i : Fin 2) : asg3 va vs vt (1, i) = vs i := rfl
@[simp] theorem asg3_t (va vs vt : Fin 2 → A) (i : Fin 2) : asg3 va vs vt (2, i) = vt i := rfl

/-- The assignment of the variables of a guard on two tuples. -/
def asg2 (va vs : Fin 2 → A) : V2 → A := fun p => ![va, vs] p.1 p.2

@[simp] theorem asg2_a (va vs : Fin 2 → A) (i : Fin 2) : asg2 va vs (0, i) = va i := rfl
@[simp] theorem asg2_s (va vs : Fin 2 → A) (i : Fin 2) : asg2 va vs (1, i) = vs i := rfl

@[simp] theorem asg3_emb (va vs vt : Fin 2 → A) : asg3 va vs vt ∘ emb = asg2 va vs := by
  funext ⟨i, j⟩
  fin_cases i <;> rfl

variable (A) in
/-- States of the automata built on `A`. -/
abbrev St (Q : Type) := Q × (Fin 2 → A)

/-- The error automaton, for the atom with tuple `va`. -/
def ENFA (va : Fin 2 → A) : NFA Lt (St A EQ) where
  step s ℓ := {t | (eNext s.1 ℓ t.1).sem (asg3 va s.2 t.2)}
  start := {s | s.1 = .a0}
  accept := {s | eFinal s.1 = true}

/-- The vertical check of kind `k`, for the atom with tuple `va`. -/
def GNFA (k : LK) (va : Fin 2 → A) : NFA Lt (St A GQ) where
  step s ℓ := {t | (gNext k s.1 ℓ t.1).sem (asg3 va s.2 t.2)}
  start := {s | s.1 = .g0}
  accept := {s | gFinal k s.1 = true}

end Instance

/-! ### The fixed automaton of `K` -/

/-- The letters allowed inside a word of `K`. -/
def kInner : Lt → Bool
  | .start | .stop | .z1 | .z2 => false
  | _ => true

/-- Transitions of the automaton of `K`. -/
def kNext : Fin 3 → Lt → Fin 3 → Bool
  | 0, .start, 1 => true
  | 1, ℓ, 1 => kInner ℓ
  | 1, .stop, 2 => true
  | _, _, _ => false

/-- The automaton of `K`, on states carrying an arbitrary tuple. -/
def KNFA (A : Type) : NFA Lt (St A (Fin 3)) where
  step s ℓ := {t | kNext s.1 ℓ t.1 = true}
  start := {s | s.1 = 0}
  accept := {s | s.1 = 2}

/-- The automaton of `Σ*`. -/
def SNFA (A : Type) : NFA Lt (St A Unit) where
  step _ _ := Set.univ
  start := Set.univ
  accept := Set.univ

end Proof
