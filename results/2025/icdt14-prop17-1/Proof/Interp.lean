import Spec
import DescriptiveComplexity.Problems.ThreeDimMatching
import DescriptiveComplexity.OrderWalk

/-!
# The reduction from 3-dimensional matching: the interpretation

Proposition 17, case 1, is proved in the paper by a reduction from exact cover by 3-sets
(X3C): the metric is the incidence graph of elements and 3-sets (unit edges), `Γ = {0, 3}`,
one cell per element, and `τ = 1`. We reduce from the library's 3-DIMENSIONAL MATCHING,
which is X3C on three disjoint classes of elements (each class copied by its own tag, so
that an element marked in several classes gives several elements of the ground set):

* element points `ex a`, `ey b`, `ez c` (one per marked element, on the diagonal tuple),
  each holding one cell `cx a`, `cy b`, `cz c`;
* triple points `tr (a, b, c)`, one per available triple, at distance `1` from the
  element points of its three coordinates;
* all other distinct points are at distance `2` (the graph metric is capped at `2`, which
  keeps it finite and does not change which cells can move by at most `τ = 1`);
* `Γ = {0, 3}`, written as elements `g0 x` (no unit) and `g3 x` (three units `u1 x`,
  `u2 x`, `u3 x`);
* to make the database inconsistent even when the source has no marked element, a gadget
  per element `a`: a point `gp a` holding one cell `c1 a`, at distance `1` from a point
  `gq a` holding two cells `c2 a`, `c3 a`; it is always repairable (move `c1 a` to `gq a`)
  and always inconsistent (`gp a` holds one cell);
* the distances are written in binary on two bit positions `p0 < p1`, the copies of the
  minimum of the input's order (this is why the reduction is ordered).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- Tags of the interpretation. -/
inductive RT : Type
  | ex | ey | ez | tr | gp | gq | cx | cy | cz | c1 | c2 | c3 | p0 | p1 | g0 | g3
  | u1 | u2 | u3
  deriving DecidableEq

instance : Fintype RT where
  elems := {.ex, .ey, .ez, .tr, .gp, .gq, .cx, .cy, .cz, .c1, .c2, .c3, .p0, .p1, .g0, .g3,
    .u1, .u2, .u3}
  complete t := by cases t <;> decide

instance : Nonempty RT := ⟨RT.ex⟩

/-- The source vocabulary, ordered. -/
local notation "LS" => Language.tripleSys.sum Language.order

/-- `X`, over the ordered vocabulary. -/
abbrev oX : Language.Relations LS 1 := Sum.inl tsXEl
/-- `Y`, over the ordered vocabulary. -/
abbrev oY : Language.Relations LS 1 := Sum.inl tsYEl
/-- `Z`, over the ordered vocabulary. -/
abbrev oZ : Language.Relations LS 1 := Sum.inl tsZEl
/-- `trip`, over the ordered vocabulary. -/
abbrev oTrip : Language.Relations LS 3 := Sum.inl tsTrip

section Formulas

variable {α : Type}

/-- `a = b`. -/
noncomputable def eqF (a b : α) : Language.Formula LS α := (Term.var a).equal (Term.var b)

/-- `X a`. -/
noncomputable def xF (a : α) : Language.Formula LS α :=
  Relations.formula₁ oX (Term.var a)

/-- `Y a`. -/
noncomputable def yF (a : α) : Language.Formula LS α :=
  Relations.formula₁ oY (Term.var a)

/-- `Z a`. -/
noncomputable def zF (a : α) : Language.Formula LS α :=
  Relations.formula₁ oZ (Term.var a)

/-- `trip a b c`. -/
noncomputable def tripF (a b c : α) : Language.Formula LS α :=
  Relations.formula oTrip ![Term.var a, Term.var b, Term.var c]

/-- The tuple is diagonal. -/
noncomputable def diagF (x : Fin 3 → α) : Language.Formula LS α := eqF (x 1) (x 0) ⊓ eqF (x 2) (x 0)

/-- Two tuples are equal. -/
noncomputable def tupEqF (x y : Fin 3 → α) : Language.Formula LS α :=
  eqF (x 0) (y 0) ⊓ eqF (x 1) (y 1) ⊓ eqF (x 2) (y 2)

/-- Being a point, by tag. -/
noncomputable def ptF : RT → (Fin 3 → α) → Language.Formula LS α
  | .ex, x => diagF x ⊓ xF (x 0)
  | .ey, x => diagF x ⊓ yF (x 0)
  | .ez, x => diagF x ⊓ zF (x 0)
  | .tr, x => tripF (x 0) (x 1) (x 2) ⊓ xF (x 0) ⊓ yF (x 1) ⊓ zF (x 2)
  | .gp, x => diagF x
  | .gq, x => diagF x
  | _, _ => ⊥

/-- Being a cell, by tag. -/
noncomputable def cellF : RT → (Fin 3 → α) → Language.Formula LS α
  | .cx, x => diagF x ⊓ xF (x 0)
  | .cy, x => diagF x ⊓ yF (x 0)
  | .cz, x => diagF x ⊓ zF (x 0)
  | .c1, x => diagF x
  | .c2, x => diagF x
  | .c3, x => diagF x
  | _, _ => ⊥

/-- The value of a cell, by tags. -/
noncomputable def valF : RT → RT → (Fin 3 → α) → (Fin 3 → α) → Language.Formula LS α
  | .cx, .ex, x, y => eqF (x 0) (y 0)
  | .cy, .ey, x, y => eqF (x 0) (y 0)
  | .cz, .ez, x, y => eqF (x 0) (y 0)
  | .c1, .gp, x, y => eqF (x 0) (y 0)
  | .c2, .gq, x, y => eqF (x 0) (y 0)
  | .c3, .gq, x, y => eqF (x 0) (y 0)
  | _, _, _, _ => ⊥

/-- Adjacency (distance `1`), by tags. -/
noncomputable def adjF : RT → RT → (Fin 3 → α) → (Fin 3 → α) → Language.Formula LS α
  | .ex, .tr, x, y => eqF (x 0) (y 0)
  | .tr, .ex, x, y => eqF (x 0) (y 0)
  | .ey, .tr, x, y => eqF (x 0) (y 1)
  | .tr, .ey, x, y => eqF (x 1) (y 0)
  | .ez, .tr, x, y => eqF (x 0) (y 2)
  | .tr, .ez, x, y => eqF (x 2) (y 0)
  | .gp, .gq, x, y => eqF (x 0) (y 0)
  | .gq, .gp, x, y => eqF (x 0) (y 0)
  | _, _, _, _ => ⊥

/-- Being one of the two bit positions. -/
noncomputable def posF : RT → (Fin 3 → α) → Language.Formula LS α
  | .p0, x => minF (x 0) ⊓ minF (x 1) ⊓ minF (x 2)
  | .p1, x => minF (x 0) ⊓ minF (x 1) ⊓ minF (x 2)
  | _, _ => ⊥

end Formulas

/-- The order of the bit positions, on tags. -/
def leT : RT → RT → Prop
  | .p0, .p0 => True
  | .p0, .p1 => True
  | .p1, .p1 => True
  | _, _ => False

instance : DecidableRel leT := fun t t' => by
  cases t <;> cases t' <;> simp only [leT] <;> infer_instance

/-- The `i`-th argument of a defining formula. -/
def arg {n : ℕ} (i : Fin n) : Fin 3 → Fin n × Fin 3 := fun j => (i, j)

/-- The interpretation. -/
noncomputable def interp : FOInterpretation LS Spec.L RT 3 where
  relFormula {n} R :=
    match n, R with
    | _, .pt => fun t => ptF (t 0) (arg 0)
    | _, .entry => fun _ => ⊤
    | _, .cell => fun t => cellF (t 0) (arg 0)
    | _, .val => fun t => valF (t 0) (t 1) (arg 0) (arg 1)
    | _, .pos => fun t => posF (t 0) (arg 0)
    | _, .le => fun t => if leT (t 0) (t 1) then ⊤ else ⊥
    | _, .dneg => fun _ => ⊥
    | _, .dnum => fun t =>
      if t 2 = .p0 then adjF (t 0) (t 1) (arg 0) (arg 1)
      else if t 2 = .p1 then
        (if t 0 = t 1 then ∼(tupEqF (arg 0) (arg 1)) else ⊤) ⊓
          ∼(adjF (t 0) (t 1) (arg 0) (arg 1))
      else ⊥
    | _, .dden => fun t => if t 2 = .p0 then ⊤ else ⊥
    | _, .tneg => fun _ => ⊥
    | _, .tnum => fun t => if t 0 = .p0 then ⊤ else ⊥
    | _, .tden => fun t => if t 0 = .p0 then ⊤ else ⊥
    | _, .gam => fun t => if t 0 = .g0 ∨ t 0 = .g3 then ⊤ else ⊥
    | _, .gunit => fun t =>
      if t 0 = .g3 ∧ (t 1 = .u1 ∨ t 1 = .u2 ∨ t 1 = .u3) then tupEqF (arg 0) (arg 1) else ⊥

/-! ### Lean-level semantics -/

section Semantics

variable {A : Type} [Language.tripleSys.Structure A]

/-- Diagonal tuples. -/
def Diag (x : Fin 3 → A) : Prop := x 1 = x 0 ∧ x 2 = x 0

/-- Points. -/
def PtL : RT → (Fin 3 → A) → Prop
  | .ex, x => Diag x ∧ TSXEl (x 0)
  | .ey, x => Diag x ∧ TSYEl (x 0)
  | .ez, x => Diag x ∧ TSZEl (x 0)
  | .tr, x => TSTrip (x 0) (x 1) (x 2) ∧ TSXEl (x 0) ∧ TSYEl (x 1) ∧ TSZEl (x 2)
  | .gp, x => Diag x
  | .gq, x => Diag x
  | _, _ => False

/-- Cells. -/
def CellL : RT → (Fin 3 → A) → Prop
  | .cx, x => Diag x ∧ TSXEl (x 0)
  | .cy, x => Diag x ∧ TSYEl (x 0)
  | .cz, x => Diag x ∧ TSZEl (x 0)
  | .c1, x => Diag x
  | .c2, x => Diag x
  | .c3, x => Diag x
  | _, _ => False

/-- Values. -/
def ValL : RT → RT → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .cx, .ex, x, y => x 0 = y 0
  | .cy, .ey, x, y => x 0 = y 0
  | .cz, .ez, x, y => x 0 = y 0
  | .c1, .gp, x, y => x 0 = y 0
  | .c2, .gq, x, y => x 0 = y 0
  | .c3, .gq, x, y => x 0 = y 0
  | _, _, _, _ => False

/-- Adjacency. -/
def AdjL : RT → RT → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .ex, .tr, x, y => x 0 = y 0
  | .tr, .ex, x, y => x 0 = y 0
  | .ey, .tr, x, y => x 0 = y 1
  | .tr, .ey, x, y => x 1 = y 0
  | .ez, .tr, x, y => x 0 = y 2
  | .tr, .ez, x, y => x 2 = y 0
  | .gp, .gq, x, y => x 0 = y 0
  | .gq, .gp, x, y => x 0 = y 0
  | _, _, _, _ => False

variable [LinearOrder A]

/-- Positions. -/
def PosL : RT → (Fin 3 → A) → Prop
  | .p0, x => ∀ j, ∀ a : A, x j ≤ a
  | .p1, x => ∀ j, ∀ a : A, x j ≤ a
  | _, _ => False

end Semantics

section Realize

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_eqF (a b : α) : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_xF (a : α) : (xF a).Realize v ↔ TSXEl (v a) := by
  simp [xF, Formula.realize_rel₁]; rfl

@[simp] theorem realize_yF (a : α) : (yF a).Realize v ↔ TSYEl (v a) := by
  simp [yF, Formula.realize_rel₁]; rfl

@[simp] theorem realize_zF (a : α) : (zF a).Realize v ↔ TSZEl (v a) := by
  simp [zF, Formula.realize_rel₁]; rfl

@[simp] theorem realize_tripF (a b c : α) :
    (tripF a b c).Realize v ↔ TSTrip (v a) (v b) (v c) := by
  rw [tripF, realize_rel₃]; rfl

@[simp] theorem realize_diagF (x : Fin 3 → α) : (diagF x).Realize v ↔ Diag (v ∘ x) := by
  simp [diagF, Diag]

@[simp] theorem realize_tupEqF (x y : Fin 3 → α) :
    (tupEqF x y).Realize v ↔ v ∘ x = v ∘ y := by
  simp only [tupEqF, Formula.realize_inf, realize_eqF]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext j; fin_cases j <;> assumption
  · intro h
    exact ⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩

theorem realize_ptF (t : RT) (x : Fin 3 → α) : (ptF t x).Realize v ↔ PtL t (v ∘ x) := by
  cases t <;> simp [ptF, PtL, and_assoc]

theorem realize_cellF (t : RT) (x : Fin 3 → α) : (cellF t x).Realize v ↔ CellL t (v ∘ x) := by
  cases t <;> simp [cellF, CellL]

theorem realize_valF (t t' : RT) (x y : Fin 3 → α) :
    (valF t t' x y).Realize v ↔ ValL t t' (v ∘ x) (v ∘ y) := by
  cases t <;> cases t' <;> simp [valF, ValL]

theorem realize_adjF (t t' : RT) (x y : Fin 3 → α) :
    (adjF t t' x y).Realize v ↔ AdjL t t' (v ∘ x) (v ∘ y) := by
  cases t <;> cases t' <;> simp [adjF, AdjL]

theorem realize_posF (t : RT) (x : Fin 3 → α) : (posF t x).Realize v ↔ PosL t (v ∘ x) := by
  cases t <;> simp [posF, PosL, Fin.forall_fin_succ, and_assoc]

end Realize

end Proof
