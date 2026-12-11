import Proof.Sem
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Problems.ThreeColorability

/-!
# The first-order interpretation of the query of a graph

From a linearly ordered graph `V` (with least vertex `m`), the interpretation builds the
encoding (in the vocabulary `Spec.L`) of the query of `Proof.Sem`. Its universe is
`Tg × V²`; an element is *proper* when its coordinates have the shape its tag asks for
(`m, m` for a single element, `v, m` for an element per vertex, an edge for an element per
edge), and every improper element is an unused constant slot.

* points of the number line: `p0 < p1 < pv(v)` (in the order of `V`);
* slots: `sx`, `sy` (the variables `x`, `y`, named `0` and `1`), `sc j` (the constant `j`),
  `su(v)` (the variable `u_v`, named `2 ^ rank (pv v)`);
* positive entries `eR`, `eBc j`, `eAc j`, `eEc i j` (`i ≠ j`), `eBu(v)`, `eAu(v)`, `eEu(v, w)`
  (`v → w` an edge), and the negated entry `eNR`.

Predicate names: `R = 0`, `A = 1`, `B = 2`, `E = 3`.
-/

namespace Thm27

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the interpretation. -/
inductive Tg
  | p0 | p1 | pv | sx | sy | sc (j : Fin 3) | su
  | eR | eBc (j : Fin 3) | eAc (j : Fin 3) | eEc (i j : Fin 3) | eBu | eAu | eEu | eNR
  deriving DecidableEq, Fintype

/-- How the coordinates of a proper element look. -/
inductive Shape
  | single | vert | edge | none
  deriving DecidableEq

/-- The kinds of elements. -/
inductive Kind
  | point | varS | cstS | posE | negE
  deriving DecidableEq

namespace Tg

/-- The shape of the proper elements of a tag. -/
def shape : Tg → Shape
  | pv | su | eBu | eAu => .vert
  | eEu => .edge
  | eEc i j => if i = j then .none else .single
  | _ => .single

/-- The kind of the proper elements of a tag. -/
def kind : Tg → Kind
  | p0 | p1 | pv => .point
  | sx | sy | su => .varS
  | sc _ => .cstS
  | eNR => .negE
  | _ => .posE

/-- The predicate name of an entry. -/
def predName : Tg → ℕ
  | eAc _ | eAu => 1
  | eBc _ | eBu => 2
  | eEc _ _ | eEu => 3
  | _ => 0

/-- The name of a slot with a single proper element. -/
def slotName : Tg → ℕ
  | sy => 1
  | sc j => j.val
  | _ => 0

/-- The point carrying the argument position (and binary digit) `k < 2`. -/
def pt : Fin 2 → Tg
  | 0 => p0
  | 1 => p1

/-- The tag of the slot holding the argument `k` of an entry. -/
def argTag : Tg → Fin 2 → Option Tg
  | eR, 0 => some sx
  | eNR, 0 => some sy
  | eBc _, 0 => some sx
  | eBc j, 1 => some (sc j)
  | eAc _, 0 => some sy
  | eAc j, 1 => some (sc j)
  | eEc i _, 0 => some (sc i)
  | eEc _ j, 1 => some (sc j)
  | eBu, 0 => some sx
  | eBu, 1 => some su
  | eAu, 0 => some sy
  | eAu, 1 => some su
  | eEu, _ => some su
  | _, _ => none

/-- The coordinate of the entry naming the vertex of the slot of its argument `k`. -/
def argCoord : Tg → Fin 2 → Fin 2
  | eEu, k => k
  | _, _ => 0

/-- The strict order of points between distinct point tags. -/
def ltTag (t t' : Tg) : Prop :=
  (t = p0 ∧ t' = p1) ∨ (t = p0 ∧ t' = pv) ∨ (t = p1 ∧ t' = pv)

instance (t t' : Tg) : Decidable (ltTag t t') := by unfold ltTag; infer_instance

/-- Digit `t'` of the predicate name of the entry `t` is `1`. -/
def predBitTag (t t' : Tg) : Prop :=
  (t.kind = .posE ∨ t.kind = .negE) ∧ ∃ k : Fin 2, t' = pt k ∧ t.predName.testBit k = true

instance (t t' : Tg) : Decidable (predBitTag t t') := by unfold predBitTag; infer_instance

/-- Digit `t'` of the name of the single slot `t` is `1`. -/
def nameBitTag (t t' : Tg) : Prop :=
  (t.kind = .varS ∨ t.kind = .cstS) ∧ t ≠ su ∧ ∃ k : Fin 2, t' = pt k ∧
    t.slotName.testBit k = true

instance (t t' : Tg) : Decidable (nameBitTag t t') := by unfold nameBitTag; infer_instance

/-- The slot `t'` holds the argument `k` of the entry `t`, as far as tags go. -/
def argOK (t : Tg) (k : Fin 2) (t₁ t₂ : Tg) : Prop := t₁ = pt k ∧ argTag t k = some t₂

instance (t : Tg) (k : Fin 2) (t₁ t₂ : Tg) : Decidable (argOK t k t₁ t₂) := by
  unfold argOK; infer_instance

end Tg

/-- The ordered expansion of the graph vocabulary. -/
abbrev Lo : Language := Language.graph.sum Language.order

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (x y : α) : Lo.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Adjacency of two variables. -/
def adjF (x y : α) : Lo.Formula α :=
  Relations.formula₂ (Sum.inl adj : Lo.Relations 2) (Term.var x) (Term.var y)

/-- A formula chosen by a decidable proposition, or `⊥`. -/
def guardF (p : Prop) [Decidable p] (φ : Lo.Formula α) : Lo.Formula α := if p then φ else ⊥

/-- The shape condition on the coordinates `(i, 0)`, `(i, 1)`. -/
noncomputable def shapeF {n : ℕ} (s : Shape) (i : Fin n) : Lo.Formula (Fin n × Fin 2) :=
  match s with
  | .single => minF (i, 0) ⊓ minF (i, 1)
  | .vert => minF (i, 1)
  | .edge => adjF (i, 0) (i, 1)
  | .none => ⊥

open Tg in
/-- The defining formulas of the interpretation. -/
noncomputable def relF : ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → Tg) → Lo.Formula (Fin n × Fin 2)
  | _, .posAtom, t => guardF ((t 0).kind = .posE) (shapeF (t 0).shape 0)
  | _, .negAtom, t => guardF ((t 0).kind = .negE) (shapeF (t 0).shape 0)
  | _, .var, t => guardF ((t 0).kind = .varS) (shapeF (t 0).shape 0)
  | _, .cst, t => if (t 0).kind = .cstS then ⊤ else ∼(shapeF (t 0).shape 0)
  | _, .num, t => guardF ((t 0).kind = .point) (shapeF (t 0).shape 0)
  | _, .lt, t => shapeF (t 0).shape 0 ⊓ shapeF (t 1).shape 1 ⊓
      (guardF (ltTag (t 0) (t 1)) ⊤ ⊔ guardF (t 0 = pv ∧ t 1 = pv) (ltF (0, 0) (1, 0)))
  | _, .predBit, t => shapeF (t 0).shape 0 ⊓ shapeF (t 1).shape 1 ⊓
      guardF (predBitTag (t 0) (t 1)) ⊤
  | _, .nameBit, t => shapeF (t 0).shape 0 ⊓ shapeF (t 1).shape 1 ⊓
      (guardF (nameBitTag (t 0) (t 1)) ⊤ ⊔ guardF (t 0 = su ∧ t 1 = pv) (eqF (0, 0) (1, 0)))
  | _, .arg, t => shapeF (t 0).shape 0 ⊓ shapeF (t 1).shape 1 ⊓ shapeF (t 2).shape 2 ⊓
      (guardF (argOK (t 0) 0 (t 1) (t 2))
          (if t 2 = su then eqF (2, 0) (0, argCoord (t 0) 0) else ⊤) ⊔
        guardF (argOK (t 0) 1 (t 1) (t 2))
          (if t 2 = su then eqF (2, 0) (0, argCoord (t 0) 1) else ⊤))

end Formulas

/-- The interpretation. -/
noncomputable def interp : FOInterpretation Lo Spec.L Tg 2 := ⟨relF⟩

section Semantics

variable {V : Type} [Language.graph.Structure V] [LinearOrder V]

/-- The shape condition, read on coordinates. -/
def ShapeP : Shape → (Fin 2 → V) → Prop
  | .single, f => (∀ z, f 0 ≤ z) ∧ (∀ z, f 1 ≤ z)
  | .vert, f => ∀ z, f 1 ≤ z
  | .edge, f => RelMap adj ![f 0, f 1]
  | .none, _ => False

/-- The element is proper. -/
def Proper (x : interp.Map V) : Prop := ShapeP x.1.shape x.2

/-- An element of the interpreted universe, from its tag and coordinates. -/
def mk (t : Tg) (f : Fin 2 → V) : interp.Map V := (t, f)

@[simp] theorem mk_fst (t : Tg) (f : Fin 2 → V) : (mk t f).1 = t := rfl
@[simp] theorem mk_snd (t : Tg) (f : Fin 2 → V) : (mk t f).2 = f := rfl

theorem eq_mk (x : interp.Map V) : x = mk x.1 x.2 := rfl

theorem realize_guardF {β : Type} (p : Prop) [Decidable p] (φ : Lo.Formula β) (v : β → V) :
    (guardF p φ).Realize v ↔ p ∧ φ.Realize v := by
  unfold guardF; split_ifs with h <;> simp [h]

theorem realize_eqF {β : Type} (x y : β) (v : β → V) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_adjF {β : Type} (x y : β) (v : β → V) :
    (adjF x y).Realize v ↔ RelMap adj ![v x, v y] := by
  have := Formula.realize_rel₂ (L := Lo) (M := V) (R := (Sum.inl adj : Lo.Relations 2))
    (t₁ := Term.var x) (t₂ := Term.var y) (v := v)
  exact this

theorem realize_shapeF {n : ℕ} (s : Shape) (i : Fin n) (v : Fin n × Fin 2 → V) :
    (shapeF s i).Realize v ↔ ShapeP s (fun c => v (i, c)) := by
  cases s <;> simp [shapeF, ShapeP, realize_adjF]

/-! ### The relations of the interpreted structure -/

theorem relMap_interp {n : ℕ} (R : Spec.L.Relations n) (xs : Fin n → interp.Map V) :
    RelMap R xs ↔ (relF R fun i => (xs i).1).Realize fun p => (xs p.1).2 p.2 := Iff.rfl

theorem proper_def (x : interp.Map V) :
    ShapeP x.1.shape (fun c => x.2 c) ↔ Proper (V := V) x := Iff.rfl

theorem posAtom_iff (x : interp.Map V) : Spec.PosAtom x ↔ x.1.kind = .posE ∧ Proper (V := V) x := by
  simp only [Spec.PosAtom, relMap_interp, relF, realize_guardF, realize_shapeF,
    Matrix.cons_val_fin_one, proper_def]

theorem negAtom_iff (x : interp.Map V) : Spec.NegAtom x ↔ x.1.kind = .negE ∧ Proper (V := V) x := by
  simp only [Spec.NegAtom, relMap_interp, relF, realize_guardF, realize_shapeF,
    Matrix.cons_val_fin_one, proper_def]

theorem isVar_iff (x : interp.Map V) : Spec.IsVar x ↔ x.1.kind = .varS ∧ Proper (V := V) x := by
  simp only [Spec.IsVar, relMap_interp, relF, realize_guardF, realize_shapeF,
    Matrix.cons_val_fin_one, proper_def]

theorem num_iff (x : interp.Map V) : Spec.Num x ↔ x.1.kind = .point ∧ Proper (V := V) x := by
  simp only [Spec.Num, relMap_interp, relF, realize_guardF, realize_shapeF,
    Matrix.cons_val_fin_one, proper_def]

theorem isCst_iff (x : interp.Map V) :
    Spec.IsCst x ↔ x.1.kind = .cstS ∨ ¬Proper (V := V) x := by
  simp only [Spec.IsCst, relMap_interp, relF, Matrix.cons_val_fin_one]
  split_ifs with h
  · simp [realize_shapeF, proper_def, h]
  · simp [realize_shapeF, proper_def, h]

theorem lt_iff (x y : interp.Map V) :
    Spec.Lt x y ↔ Proper (V := V) x ∧ Proper (V := V) y ∧
      (Tg.ltTag x.1 y.1 ∨ (x.1 = .pv ∧ y.1 = .pv ∧ x.2 0 < y.2 0)) := by
  simp only [Spec.Lt, relMap_interp, relF, Formula.realize_inf, Formula.realize_sup,
    realize_shapeF, Matrix.cons_val_zero, Matrix.cons_val_one, proper_def, and_assoc]
  erw [realize_guardF, realize_guardF]
  simp only [Formula.realize_top, and_true, realize_ltF, Matrix.cons_val_zero,
    Matrix.cons_val_one, and_assoc]

theorem predBit_iff (x y : interp.Map V) :
    Spec.PredBit x y ↔ Proper (V := V) x ∧ Proper (V := V) y ∧ Tg.predBitTag x.1 y.1 := by
  simp only [Spec.PredBit, relMap_interp, relF, Formula.realize_inf,
    realize_shapeF,
    Matrix.cons_val_zero, Matrix.cons_val_one, proper_def, and_assoc]
  erw [realize_guardF]
  simp only [Formula.realize_top, and_true]

theorem nameBit_iff (x y : interp.Map V) :
    Spec.NameBit x y ↔ Proper (V := V) x ∧ Proper (V := V) y ∧
      (Tg.nameBitTag x.1 y.1 ∨ (x.1 = .su ∧ y.1 = .pv ∧ x.2 0 = y.2 0)) := by
  simp only [Spec.NameBit, relMap_interp, relF, Formula.realize_inf, Formula.realize_sup,
    realize_shapeF, Matrix.cons_val_zero, Matrix.cons_val_one, proper_def, and_assoc]
  erw [realize_guardF, realize_guardF]
  simp only [Formula.realize_top, and_true, realize_eqF, Matrix.cons_val_zero,
    Matrix.cons_val_one, and_assoc]

theorem realize_argPart (a s : interp.Map V) (k : Fin 2)
    (w : Fin 3 × Fin 2 → V) (hw0 : ∀ c, w (0, c) = a.2 c) (hw2 : ∀ c, w (2, c) = s.2 c) :
    (if s.1 = .su then eqF (2, 0) (0, Tg.argCoord a.1 k) else ⊤ : Lo.Formula (Fin 3 × Fin 2)).Realize w ↔
      (s.1 = .su → s.2 0 = a.2 (Tg.argCoord a.1 k)) := by
  split_ifs with h
  · simp [realize_eqF, hw0, hw2, h]
  · simp [h]

theorem arg_iff (x y z : interp.Map V) :
    Spec.Arg x y z ↔ Proper (V := V) x ∧ Proper (V := V) y ∧ Proper (V := V) z ∧
      ∃ k : Fin 2, Tg.argOK x.1 k y.1 z.1 ∧ (z.1 = .su → z.2 0 = x.2 (Tg.argCoord x.1 k)) := by
  simp only [Spec.Arg, relMap_interp, relF, Formula.realize_inf, Formula.realize_sup,
    realize_guardF, realize_shapeF, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, proper_def, and_assoc,
    Fin.exists_fin_two]
  rw [realize_argPart x z 0 _ (fun c => rfl) (fun c => rfl),
    realize_argPart x z 1 _ (fun c => rfl) (fun c => rfl)]

end Semantics

end Thm27
