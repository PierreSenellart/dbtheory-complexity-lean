import Spec

/-!
# The reduction from 3-colorability: tags, semantics, formulas

An ordered first-order interpretation of `Language.kmsr` in ordered graphs. Given a graph
`A` (every element is a vertex) with a linear order, the interpreted structure has:

* coordinates: the *rails* `(v, col, b)` for each vertex `v`, color `col` and `b : Bool`
  (`b = true` means "`v` has color `col`", `b = false` means "`v` does not"); a *switch*
  coordinate `sw`; coordinates `fco h` (`2 ≤ h < m`) that tell the positive points apart; and
  one *private* coordinate `eco g i w` for each negative clone `(g, i, w)`;
* positive points `pos h` (`h < m`), mirror negative points `mir h` (the same vector with the
  switch bit flipped), and negative clones `neg g i w` (`i < m`) of the "bad patterns" `g`.

All coordinates exist only when the graph has no self-loop. The vector `x̄` is zero and
`X = {sw}`.
-/

namespace KMSR

open FirstOrder Language Structure DescriptiveComplexity

/-- The kinds of bad patterns. -/
inductive NK : Type
  /-- both rails of `(v, col)` set -/
  | b11 (c : Fin 3)
  /-- both rails of `(v, col)` unset (all other rails set) -/
  | b00 (c : Fin 3)
  /-- vertex `v` has no color -/
  | vc
  /-- edge `(u, v)` is monochromatic in `col` -/
  | ec (c : Fin 3)
  deriving DecidableEq, Fintype

/-- The tags of the interpretation. -/
inductive KT (m : ℕ) : Type
  | rail (c : Fin 3) (b : Bool)
  | sw
  | fco (h : Fin m)
  | eco (g : NK) (i : Fin m)
  | pos (h : Fin m)
  | mir (h : Fin m)
  | neg (g : NK) (i : Fin m)
  deriving DecidableEq, Fintype

instance (m : ℕ) : Nonempty (KT m) := ⟨KT.sw⟩

/-- The ordered graph language. -/
abbrev GLo : Language := Language.graph.sum Language.order

section Sem

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- Adjacency. -/
def Adj (u v : A) : Prop := RelMap (L := Language.graph) adj ![u, v]

/-- No self-loop. -/
def NoLoop (A : Type) [Language.graph.Structure A] : Prop := ∀ v : A, ¬ Adj v v

/-- Minimum element. -/
def IsMin' (a : A) : Prop := ∀ b : A, a ≤ b

/-- The tuple is the constant tuple `(min, min)`. -/
def IsC (w : Fin 2 → A) : Prop := IsMin' (w 0) ∧ IsMin' (w 1)

/-- The negative clones of kind `g` at tuple `w` exist. -/
def NegEx : NK → (Fin 2 → A) → Prop
  | .ec _, w => Adj (w 0) (w 1)
  | _, w => w 0 = w 1

variable {m : ℕ}

/-- Coordinates. -/
def DimS : KT m → (Fin 2 → A) → Prop
  | .rail _ _, w => NoLoop A ∧ w 0 = w 1
  | .sw, w => NoLoop A ∧ IsC w
  | .fco h, w => NoLoop A ∧ 2 ≤ h.val ∧ IsC w
  | .eco g _, w => NoLoop A ∧ NegEx g w
  | _, _ => False

/-- Positive points. -/
def PosS : KT m → (Fin 2 → A) → Prop
  | .pos _, w => IsC w
  | _, _ => False

/-- Negative points. -/
def NegS : KT m → (Fin 2 → A) → Prop
  | .mir _, w => IsC w
  | .neg g _, w => NegEx g w
  | _, _ => False

/-- The set `X`. -/
def InXS : KT m → (Fin 2 → A) → Prop
  | .sw, w => NoLoop A ∧ IsC w
  | _, _ => False

/-- The rail bits of a bad pattern `g` at tuple `(p0, p1)`, at rail `(v, col, b)`. -/
def RailPat : NK → Fin 3 → Bool → A → A → A → Prop
  | .b11 c', col, _, p0, _, v => v = p0 ∧ col = c'
  | .b00 c', col, _, p0, _, v => ¬(v = p0 ∧ col = c')
  | .vc, _, b, p0, _, v => v = p0 ∧ b = false
  | .ec c', col, b, p0, p1, v => (v = p0 ∨ v = p1) ∧ col = c' ∧ b = true

/-- The bits of the points. -/
def BitS : KT m → (Fin 2 → A) → KT m → (Fin 2 → A) → Prop
  | .pos h, _, .rail _ _, _ => h.val = 1
  | .mir h, _, .rail _ _, _ => h.val = 1
  | .pos _, _, .sw, _ => True
  | .pos h, _, .fco h', _ => h' = h
  | .mir h, _, .fco h', _ => h' = h
  | .neg g _, wp, .rail col b, wc => RailPat g col b (wp 0) (wp 1) (wc 0)
  | .neg _ _, _, .sw, _ => True
  | .neg g i, wp, .eco g' i', wc => g' = g ∧ i' = i ∧ wc 0 = wp 0 ∧ wc 1 = wp 1
  | _, _, _, _ => False

end Sem

/-! ### Formulas -/

/-- The adjacency symbol of the ordered language. -/
abbrev adjSym : GLo.Relations 2 := Sum.inl adj

section Formulas

variable {α : Type}

/-- Equality. -/
def eqF (x y : α) : GLo.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Adjacency. -/
def adjF (x y : α) : GLo.Formula α :=
  Relations.formula₂ adjSym (Term.var x) (Term.var y)

/-- No self-loop. -/
noncomputable def noLoopF : GLo.Formula α :=
  Formula.iAlls (Fin 1) (∼(adjF (Sum.inr 0) (Sum.inr 0) : GLo.Formula (α ⊕ Fin 1)))

/-- Constant tuple. -/
noncomputable def isCF (x0 x1 : α) : GLo.Formula α :=
  DescriptiveComplexity.minF x0 ⊓ DescriptiveComplexity.minF x1

/-- Existence of negative clones. -/
def negExF : NK → α → α → GLo.Formula α
  | .ec _, x0, x1 => adjF x0 x1
  | _, x0, x1 => eqF x0 x1

/-- A truth value as a formula. -/
def propF (p : Prop) [Decidable p] : GLo.Formula α := if p then ⊤ else ⊥

variable {m : ℕ}

/-- Coordinates. -/
noncomputable def dimF : KT m → α → α → GLo.Formula α
  | .rail _ _, x0, x1 => noLoopF ⊓ eqF x0 x1
  | .sw, x0, x1 => noLoopF ⊓ isCF x0 x1
  | .fco h, x0, x1 => noLoopF ⊓ propF (2 ≤ h.val) ⊓ isCF x0 x1
  | .eco g _, x0, x1 => noLoopF ⊓ negExF g x0 x1
  | _, _, _ => ⊥

/-- Positive points. -/
noncomputable def posF : KT m → α → α → GLo.Formula α
  | .pos _, x0, x1 => isCF x0 x1
  | _, _, _ => ⊥

/-- Negative points. -/
noncomputable def negF : KT m → α → α → GLo.Formula α
  | .mir _, x0, x1 => isCF x0 x1
  | .neg g _, x0, x1 => negExF g x0 x1
  | _, _, _ => ⊥

/-- The set `X`. -/
noncomputable def inXF : KT m → α → α → GLo.Formula α
  | .sw, x0, x1 => noLoopF ⊓ isCF x0 x1
  | _, _, _ => ⊥

/-- Rail pattern. -/
def railPatF : NK → Fin 3 → Bool → α → α → α → GLo.Formula α
  | .b11 c', col, _, p0, _, v => eqF v p0 ⊓ propF (col = c')
  | .b00 c', col, _, p0, _, v => ∼(eqF v p0 ⊓ propF (col = c'))
  | .vc, _, b, p0, _, v => eqF v p0 ⊓ propF (b = false)
  | .ec c', col, b, p0, p1, v => (eqF v p0 ⊔ eqF v p1) ⊓ propF (col = c' ∧ b = true)

/-- Bits. -/
def bitF : KT m → α → α → KT m → α → α → GLo.Formula α
  | .pos h, _, _, .rail _ _, _, _ => propF (h.val = 1)
  | .mir h, _, _, .rail _ _, _, _ => propF (h.val = 1)
  | .pos _, _, _, .sw, _, _ => ⊤
  | .pos h, _, _, .fco h', _, _ => propF (h' = h)
  | .mir h, _, _, .fco h', _, _ => propF (h' = h)
  | .neg g _, p0, p1, .rail col b, c0, _ => railPatF g col b p0 p1 c0
  | .neg _ _, _, _, .sw, _, _ => ⊤
  | .neg g i, p0, p1, .eco g' i', c0, c1 => propF (g' = g ∧ i' = i) ⊓ eqF c0 p0 ⊓ eqF c1 p1
  | _, _, _, _, _, _ => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp (m : ℕ) : FOInterpretation GLo Language.kmsr (KT m) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .dim => fun t => dimF (t 0) (0, 0) (0, 1)
    | _, .xbit => fun _ => ⊥
    | _, .inX => fun t => inXF (t 0) (0, 0) (0, 1)
    | _, .pos => fun t => posF (t 0) (0, 0) (0, 1)
    | _, .neg => fun t => negF (t 0) (0, 0) (0, 1)
    | _, .len => fun t => dimF (t 1) (1, 0) (1, 1)
    | _, .bit => fun t => bitF (t 0) (0, 0) (0, 1) (t 1) (1, 0) (1, 1)

/-! ### Realization -/

section Realize

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_adjF (x y : α) : (adjF x y).Realize v ↔ Adj (v x) (v y) := by
  rw [adjF, Formula.realize_rel₂]
  exact relMap_sumInl _ _

@[simp] theorem realize_noLoopF : (noLoopF (α := α)).Realize v ↔ NoLoop A := by
  simp only [noLoopF, Formula.realize_iAlls, Formula.realize_not, realize_adjF, Sum.elim_inr,
    NoLoop]
  exact ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩

@[simp] theorem realize_isCF (x0 x1 : α) : (isCF x0 x1).Realize v ↔ IsC ![v x0, v x1] := by
  simp [isCF, IsC, IsMin']

@[simp] theorem realize_propF (p : Prop) [Decidable p] :
    (propF (α := α) p).Realize v ↔ p := by
  unfold propF
  split_ifs with h <;> simp [h]

@[simp] theorem realize_negExF (g : NK) (x0 x1 : α) :
    (negExF g x0 x1).Realize v ↔ NegEx g ![v x0, v x1] := by
  cases g <;> simp [negExF, NegEx]

variable {m : ℕ}

theorem realize_dimF (t : KT m) (x0 x1 : α) :
    (dimF t x0 x1).Realize v ↔ DimS t ![v x0, v x1] := by
  cases t <;> simp [dimF, DimS, and_assoc]

theorem realize_posF (t : KT m) (x0 x1 : α) :
    (posF t x0 x1).Realize v ↔ PosS t ![v x0, v x1] := by
  cases t <;> simp [posF, PosS]

theorem realize_negF (t : KT m) (x0 x1 : α) :
    (negF t x0 x1).Realize v ↔ NegS t ![v x0, v x1] := by
  cases t <;> simp [negF, NegS]

theorem realize_inXF (t : KT m) (x0 x1 : α) :
    (inXF t x0 x1).Realize v ↔ InXS t ![v x0, v x1] := by
  cases t <;> simp [inXF, InXS, IsC]

theorem realize_railPatF (g : NK) (col : Fin 3) (b : Bool) (p0 p1 c : α) :
    (railPatF g col b p0 p1 c).Realize v ↔ RailPat g col b (v p0) (v p1) (v c) := by
  cases g <;> simp [railPatF, RailPat]

theorem realize_bitF (t : KT m) (p0 p1 : α) (t' : KT m) (c0 c1 : α) :
    (bitF t p0 p1 t' c0 c1).Realize v ↔ BitS t ![v p0, v p1] t' ![v c0, v c1] := by
  cases t <;> cases t' <;> simp [bitF, BitS, realize_railPatF, and_assoc]

end Realize

end KMSR
