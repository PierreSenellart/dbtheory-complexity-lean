import Proof.Hard.TileEq

/-!
# Hardness, part 4: the instance produced from a wide tile system

The reduction produces, from a wide tile system with digit set `D`, the instance with:
* `q = q⊥`, the Boolean CQ with one atom `R(x, …, x)` per relation symbol `R`;
* one positive example per digit `d`: the disjoint union of a gadget `I_d` on four values
  (a bit of the column and a bit of the row of a cell) and of the structure `J` of the tiles
  with a flag;
* the candidate `q' = J`, read as a Boolean CQ.

The product of the examples contains the product of the gadgets, whose elements are the
cells; a homomorphism from it to `J` is a solution of `Tile.Cons`.

Elements are tagged `4`-tuples. This file describes them and their relations in Lean; the
interpretation of `Proof.Hard.Interp` defines the same by formulas.
-/

namespace HSpec

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Tags -/

/-- The relation symbols of the produced instance. -/
inductive SK
  | T | S | EL | ER | TR | F | R1 | R2 | H | V | W
  deriving DecidableEq

instance : Fintype SK :=
  ⟨{.T, .S, .EL, .ER, .TR, .F, .R1, .R2, .H, .V, .W}, fun x => by cases x <;> simp⟩

/-- Arity of a symbol. -/
def SK.ar : SK → ℕ
  | .H => 2
  | .V => 2
  | .W => 2
  | _ => 1

/-- Number of parameters of a symbol (elements of the tile system it is indexed by). -/
def SK.np : SK → ℕ
  | .F => 1
  | .R1 => 1
  | .R2 => 2
  | .H => 1
  | .V => 1
  | .W => 1
  | _ => 0

/-- Kinds of numbers. -/
inductive NK
  /-- the variable of `q` -/
  | xv
  /-- the value of a gadget: a column bit and a row bit -/
  | iv (bx bY : Bool)
  /-- the value of `J` for a tile (the parameter) and a flag -/
  | jv (b : Bool)
  /-- a relation symbol -/
  | sym (σ : SK)
  deriving DecidableEq

instance : Finite NK := by
  refine Finite.of_surjective (fun x : Unit ⊕ (Bool × Bool) ⊕ Bool ⊕ SK =>
    match x with
    | .inl _ => NK.xv
    | .inr (.inl (a, b)) => NK.iv a b
    | .inr (.inr (.inl b)) => NK.jv b
    | .inr (.inr (.inr σ)) => NK.sym σ) ?_
  intro ν
  cases ν with
  | xv => exact ⟨.inl (), rfl⟩
  | iv a b => exact ⟨.inr (.inl (a, b)), rfl⟩
  | jv b => exact ⟨.inr (.inr (.inl b)), rfl⟩
  | sym σ => exact ⟨.inr (.inr (.inr σ)), rfl⟩

def NK.np : NK → ℕ
  | .xv => 0
  | .iv _ _ => 0
  | .jv _ => 1
  | .sym σ => σ.np

/-- Kinds of indices: the two argument positions, two coordinates, and one per kind of
number. -/
inductive IK
  | p0 | p1 | c0 | c1
  | tb (ν : NK)
  deriving DecidableEq

instance : Finite IK := by
  refine Finite.of_surjective (fun x : Fin 4 ⊕ NK =>
    match x with
    | .inl 0 => IK.p0
    | .inl 1 => IK.p1
    | .inl 2 => IK.c0
    | .inl _ => IK.c1
    | .inr ν => IK.tb ν) ?_
  intro k
  cases k with
  | p0 => exact ⟨.inl 0, rfl⟩
  | p1 => exact ⟨.inl 1, rfl⟩
  | c0 => exact ⟨.inl 2, rfl⟩
  | c1 => exact ⟨.inl 3, rfl⟩
  | tb ν => exact ⟨.inr ν, rfl⟩

def IK.np : IK → ℕ
  | .c0 => 1
  | .c1 => 1
  | _ => 0

/-- The tags of the elements. -/
inductive OT
  | idx (k : IK)
  | num (ν : NK)
  | qa (σ : SK)
  | ca (σ : SK) (f1 f2 : Bool)
  | ex
  | fj (σ : SK) (f1 f2 : Bool)
  | fi (σ : SK) (bx1 by1 bx2 by2 : Bool) (cs : Fin 3)
  deriving DecidableEq

instance : Finite OT := by
  refine Finite.of_surjective (fun x : IK ⊕ NK ⊕ SK ⊕ (SK × Bool × Bool) ⊕ Unit ⊕
      (SK × Bool × Bool) ⊕ (SK × Bool × Bool × Bool × Bool × Fin 3) =>
    match x with
    | .inl k => OT.idx k
    | .inr (.inl ν) => OT.num ν
    | .inr (.inr (.inl σ)) => OT.qa σ
    | .inr (.inr (.inr (.inl (σ, a, b)))) => OT.ca σ a b
    | .inr (.inr (.inr (.inr (.inl _)))) => OT.ex
    | .inr (.inr (.inr (.inr (.inr (.inl (σ, a, b)))))) => OT.fj σ a b
    | .inr (.inr (.inr (.inr (.inr (.inr (σ, a, b, c, d, e)))))) => OT.fi σ a b c d e) ?_
  intro τ
  cases τ with
  | idx k => exact ⟨.inl k, rfl⟩
  | num ν => exact ⟨.inr (.inl ν), rfl⟩
  | qa σ => exact ⟨.inr (.inr (.inl σ)), rfl⟩
  | ca σ a b => exact ⟨.inr (.inr (.inr (.inl (σ, a, b)))), rfl⟩
  | ex => exact ⟨.inr (.inr (.inr (.inr (.inl ())))), rfl⟩
  | fj σ a b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (σ, a, b)))))), rfl⟩
  | fi σ a b c d e => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (σ, a, b, c, d, e)))))), rfl⟩

/-- Number of coordinates used by a tag. -/
def OT.np : OT → ℕ
  | .idx k => k.np
  | .num ν => ν.np
  | .qa σ => σ.np
  | .ca σ _ _ => σ.np + σ.ar
  | .ex => 1
  | .fj σ _ _ => 1 + σ.np + σ.ar
  | .fi σ _ _ _ _ _ => 1 + σ.np

/-- A coordinate given by a number. -/
def ix (k : ℕ) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The tuple shifted by one coordinate. -/
def shift {A : Type} (w : Fin 4 → A) : Fin 4 → A := fun k => w (ix (k.1 + 1))

/-! ### Static data -/

/-- Validity of the values of a gadget fact for a symbol, in a case. -/
def valid : SK → Bool → Bool → Bool → Bool → Fin 3 → Prop
  | .T, _, _, x2, y2, cs => cs = 0 ∧ x2 = false ∧ y2 = false
  | .S, x1, y1, x2, y2, cs => cs = 0 ∧ x1 = false ∧ y1 = false ∧ x2 = false ∧ y2 = false
  | .EL, x1, _, x2, y2, cs => cs = 0 ∧ x1 = false ∧ x2 = false ∧ y2 = false
  | .ER, x1, _, x2, y2, cs => cs = 0 ∧ x1 = true ∧ x2 = false ∧ y2 = false
  | .TR, x1, y1, x2, y2, cs => cs = 0 ∧ x1 = true ∧ y1 = true ∧ x2 = false ∧ y2 = false
  | .F, x1, y1, x2, y2, cs => x2 = false ∧ y2 = false ∧ y1 = false ∧
      ((cs = 0 ∧ x1 = true) ∨ (cs = 1 ∧ x1 = false))
  | .R1, x1, y1, x2, y2, cs => x2 = false ∧ y2 = false ∧ y1 = false ∧
      ((cs = 0 ∧ x1 = true) ∨ cs = 1)
  | .R2, x1, y1, x2, y2, cs => x2 = false ∧ y2 = false ∧ y1 = false ∧
      ((cs = 0 ∧ x1 = true) ∨ (cs = 1 ∧ x1 = false) ∨ cs = 2)
  | .H, x1, y1, x2, y2, cs => y1 = y2 ∧
      ((cs = 0 ∧ x1 = x2) ∨ (cs = 1 ∧ x1 = false ∧ x2 = true) ∨
        (cs = 2 ∧ x1 = true ∧ x2 = false))
  | .V, x1, y1, x2, y2, cs => x1 = x2 ∧
      ((cs = 0 ∧ y1 = y2) ∨ (cs = 1 ∧ y1 = false ∧ y2 = true) ∨
        (cs = 2 ∧ y1 = true ∧ y2 = false))
  | .W, x1, y1, x2, y2, cs => x1 = true ∧ x2 = false ∧
      ((cs = 0 ∧ y1 = y2) ∨ (cs = 1 ∧ y1 = false ∧ y2 = true) ∨
        (cs = 2 ∧ y1 = true ∧ y2 = false))

instance (σ : SK) (a b c d : Bool) (cs : Fin 3) : Decidable (valid σ a b c d cs) := by
  cases σ <;> unfold valid <;> infer_instance

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- Least elements, which fill the unused coordinates. -/
def IsMin' (a : A) : Prop := ∀ y, a ≤ y

/-- The order of the tile system is linear. -/
def Lin (A : Type) [Language.wtile.Structure A] : Prop := IsLinOrd (WTLe (A := A))

/-- The symbol with these parameters exists. -/
def symCond : SK → A → A → Prop
  | .F, p, _ => SymF p
  | .R1, p, _ => SymR1 p
  | .R2, p, p' => SymR2 p p'
  | .H, p, _ => WTDig p
  | .V, p, _ => WTDig p
  | .W, p, _ => WTDig p
  | _, _, _ => True

/-- The relation of `J` for a symbol: flags `f1 f2`, parameter `p`, tiles `t1 t2`. -/
def jrel : SK → Bool → Bool → A → A → A → Prop
  | .T, _, _, _, _, _ => True
  | .S, f1, _, _, t1, _ => WTStart t1 ∧ (f1 = true → WTAcc t1)
  | .EL, _, _, _, t1, _ => WTEdgeL t1
  | .ER, _, _, _, t1, _ => WTEdgeR t1
  | .TR, f1, _, _, _, _ => f1 = true
  | .F, _, _, p, t1, _ => WTFirst p t1
  | .R1, _, _, _, t1, _ => WTBase t1
  | .R2, _, _, _, t1, _ => WTBase t1
  | .H, f1, f2, _, t1, t2 => WTHoriz t1 t2 ∧ (f2 = true → f1 = true ∨ WTAcc t2)
  | .V, _, _, _, t1, t2 => WTVert t1 t2
  | .W, f1, f2, _, _, t2 => f2 = true → f1 = true ∨ WTAcc t2

/-- The case of a digit `d` with respect to the parameters of a symbol. -/
def caseCond : SK → Fin 3 → A → A → A → Prop
  | .F, cs, d, z, _ => (cs = 0 ∧ Seg z d) ∨ (cs = 1 ∧ ¬Seg z d)
  | .R1, cs, d, p, _ => (cs = 0 ∧ d = p) ∨ (cs = 1 ∧ d ≠ p)
  | .R2, cs, d, p, p' => (cs = 0 ∧ d = p') ∨ (cs = 1 ∧ d = p) ∨ (cs = 2 ∧ d ≠ p ∧ d ≠ p')
  | .H, cs, d, j, _ => (cs = 0 ∧ Lt' WTLe d j) ∨ (cs = 1 ∧ d = j) ∨ (cs = 2 ∧ Lt' WTLe j d)
  | .V, cs, d, j, _ => (cs = 0 ∧ Lt' WTLe d j) ∨ (cs = 1 ∧ d = j) ∨ (cs = 2 ∧ Lt' WTLe j d)
  | .W, cs, d, j, _ => (cs = 0 ∧ Lt' WTLe d j) ∨ (cs = 1 ∧ d = j) ∨ (cs = 2 ∧ Lt' WTLe j d)
  | _, cs, _, _, _ => cs = 0

/-- The condition on the coordinates of an atom of `q'` (or a fact of `J`). -/
def caCond (σ : SK) (f1 f2 : Bool) (u : Fin 4 → A) : Prop :=
  symCond σ (u 0) (u 1) ∧ Lin A ∧ WTTile (u (ix σ.np)) ∧
    (σ.ar = 2 → WTTile (u (ix (σ.np + 1)))) ∧
    jrel σ f1 f2 (u 0) (u (ix σ.np)) (u (ix (σ.np + 1))) ∧ (σ.ar = 1 → f2 = false)

/-- The existence condition of an element. -/
def cond : OT → (Fin 4 → A) → Prop
  | .idx _, _ => True
  | .num .xv, _ => True
  | .num (.iv _ _), _ => ∃ d : A, WTDig d
  | .num (.jv _), w => Lin A ∧ WTTile (w 0)
  | .num (.sym σ), w => symCond σ (w 0) (w 1)
  | .qa σ, w => symCond σ (w 0) (w 1)
  | .ca σ f1 f2, w => caCond σ f1 f2 w
  | .ex, w => WTDig (w 0)
  | .fj σ f1 f2, w => WTDig (w 0) ∧ caCond σ f1 f2 (shift w)
  | .fi σ x1 y1 x2 y2 cs, w => WTDig (w 0) ∧ symCond σ (w 1) (w 2) ∧
      valid σ x1 y1 x2 y2 cs ∧ caseCond σ cs (w 0) (w 1) (w 2)

/-- The domain: the condition, and the unused coordinates are least. -/
def condD (τ : OT) (w : Fin 4 → A) : Prop :=
  (∀ k : Fin 4, τ.np ≤ k.1 → IsMin' (w k)) ∧ cond τ w

end Sem

/-! ### The relations, statically -/

/-- The position of an index kind in the order of the indices. -/
def NK.code : NK → ℕ
  | .xv => 0
  | .iv false false => 1
  | .iv false true => 2
  | .iv true false => 3
  | .iv true true => 4
  | .jv false => 5
  | .jv true => 6
  | .sym .S => 7
  | .sym .EL => 8
  | .sym .ER => 9
  | .sym .TR => 10
  | .sym .F => 11
  | .sym .R1 => 12
  | .sym .R2 => 13
  | .sym .H => 14
  | .sym .V => 15
  | .sym .W => 16
  | .sym .T => 17

def IK.key : IK → ℕ
  | .p0 => 0
  | .p1 => 1
  | .c0 => 2
  | .c1 => 3
  | .tb ν => 4 + ν.code

/-- The symbol of an atom or a fact, and the coordinate where its parameters start. -/
def relSpec : OT → Option (SK × ℕ)
  | .qa σ => some (σ, 0)
  | .ca σ _ _ => some (σ, 0)
  | .fj σ _ _ => some (σ, 1)
  | .fi σ _ _ _ _ _ => some (σ, 1)
  | _ => none

/-- The kind of the `k`-th argument of an atom or a fact, and the coordinate of its
parameter, if any. -/
def argSpec : OT → Fin 2 → Option (NK × Option ℕ)
  | .qa σ, k => if k.1 < σ.ar then some (.xv, none) else none
  | .ca σ f1 f2, k =>
    if k.1 < σ.ar then some (.jv (if k = 0 then f1 else f2), some (σ.np + k.1)) else none
  | .fj σ f1 f2, k =>
    if k.1 < σ.ar then some (.jv (if k = 0 then f1 else f2), some (1 + σ.np + k.1)) else none
  | .fi σ x1 y1 x2 y2 _, k =>
    if k.1 < σ.ar then some (if k = 0 then .iv x1 y1 else .iv x2 y2, none) else none
  | _, _ => none

/-- The argument position of an index kind. -/
def posOf : IK → Option (Fin 2)
  | .p0 => some 0
  | .p1 => some 1
  | _ => none

def OT.isIdx : OT → Prop
  | .idx _ => True
  | _ => False
def OT.isNum : OT → Prop
  | .num _ => True
  | _ => False
def OT.isQA : OT → Prop
  | .qa _ => True
  | _ => False
def OT.isCA : OT → Prop
  | .ca _ _ _ => True
  | _ => False
def OT.isEx : OT → Prop
  | .ex => True
  | _ => False
def OT.isFct : OT → Prop
  | .fj _ _ _ => True
  | .fi _ _ _ _ _ _ => True
  | _ => False

section Rel

variable {A : Type} [LinearOrder A]

/-- Order of indices. -/
def LtS (τ : OT) (w : Fin 4 → A) (τ' : OT) (w' : Fin 4 → A) : Prop :=
  match τ, τ' with
  | .idx k, .idx k' => k.key < k'.key ∨ (k = k' ∧ k.np = 1 ∧ w 0 < w' 0)
  | _, _ => False

/-- Bits of numbers. -/
def BitS (τ : OT) (w : Fin 4 → A) (τ' : OT) (w' : Fin 4 → A) : Prop :=
  match τ, τ' with
  | .num ν, .idx k => k = .tb ν ∨ (k = .c0 ∧ 0 < ν.np ∧ w' 0 = w 0) ∨
      (k = .c1 ∧ 1 < ν.np ∧ w' 0 = w 1)
  | _, _ => False

/-- Relation symbols of atoms and facts. -/
def RelS (τ : OT) (w : Fin 4 → A) (τ' : OT) (w' : Fin 4 → A) : Prop :=
  match relSpec τ with
  | some (σ, o) => τ' = .num (.sym σ) ∧ ∀ k : Fin 4, k.1 < σ.np → w' k = w (ix (o + k.1))
  | none => False

/-- Arguments of atoms and facts. -/
def ArgS (τ : OT) (w : Fin 4 → A) (τi : OT) (τn : OT) (wn : Fin 4 → A) : Prop :=
  match τi with
  | .idx k =>
    match posOf k with
    | some p =>
      match argSpec τ p with
      | some (ν, o) => τn = .num ν ∧ ∀ c, o = some c → wn 0 = w (ix c)
      | none => False
    | none => False
  | _ => False

/-- Facts of examples. -/
def FactOfS (τ : OT) (w : Fin 4 → A) (τ' : OT) (w' : Fin 4 → A) : Prop :=
  τ.isFct ∧ τ' = .ex ∧ w 0 = w' 0

end Rel

end HSpec
