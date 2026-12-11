import Spec
import DescriptiveComplexity

/-!
# The interpretation of Max Cut into FNNs

A relativized ordered first-order interpretation mapping an arc-marked graph `A`
(an instance of Max Cut) to an encoded FNN in `K(1, 1)`.

For every element `v` of `A` there are two hidden nodes `P v` and `Q v`
(tag `pq false`, `pq true`) computing `ReLU(z_v)` and `ReLU(z_v - 1)`, where
`z_v = x + 1 - 2^{r v} - ∑_{u > v} 2^{r u} (P u - Q u)` and `r v` is the rank of
`v`. Their difference `f_v = P v - Q v` lies in `[0, 1]`, and on the input
`x = ∑_{v ∈ S} 2^{r v}` it is the indicator of `S`. For every arc `(a, b)` with
`a ≠ b` a node `C a b` computes `ReLU(f_a - f_b)`, for every marked pair a node
`M a b` computes the constant `1`, and the hidden node `H` computes
`ReLU(1 + ∑ C - ∑ M)`, which the output copies.

This follows the paper's proof of Theorem 6.2 (the bit extraction of `N^split`,
and a final `ReLU` cutting at a threshold), with Max Cut instead of 3-SAT as the
source problem.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FNNRed

/-- The source vocabulary: arc-marked graphs with a linear order. -/
abbrev LS : Language := Language.markedArcGraph.sum Language.order

/-- The arc symbol. -/
abbrev adjSym : LS.Relations 2 := Sum.inl magAdj

/-- The mark symbol. -/
abbrev markSym : LS.Relations 2 := Sum.inl magMarked

/-- The tags of the interpreted structure. -/
inductive Tag
  | pos
  | inp
  | hid
  | out
  | pq (q : Bool)
  | cut
  | mk
  | eInPQ (q : Bool)
  | ePQ (q r : Bool)
  | eC (q s : Bool)
  | eInM
  | eCH
  | eMH
  | ePQH (q : Bool)
  | eHO
  deriving DecidableEq, Fintype

instance : Nonempty Tag := ⟨.pos⟩

/-- How the coordinates of a node are selected from those of an edge. -/
inductive Sel
  | any
  | same
  | d0
  | d1
  deriving DecidableEq

/-- The kinds of domain formulas. -/
inductive DomK
  | diag
  | single
  | adjK
  | markK
  | lt
  deriving DecidableEq

/-- The kinds of binary numerators. -/
inductive NumK
  | zero
  | one
  | pow
  | below
  deriving DecidableEq

namespace Tag

/-- Node tags. -/
def isNode : Tag → Bool
  | inp | hid | out | pq _ | cut | mk => true
  | _ => false

/-- Edge tags. -/
def isEdge : Tag → Bool
  | eInPQ _ | ePQ _ _ | eC _ _ | eInM | eCH | eMH | ePQH _ | eHO => true
  | _ => false

/-- The source of an edge tag. -/
def srcSpec : Tag → Option (Tag × Sel)
  | eInPQ _ => some (inp, .any)
  | ePQ q _ => some (pq q, .d0)
  | eC q s => some (pq q, if s then .d1 else .d0)
  | eInM => some (inp, .any)
  | eCH => some (cut, .same)
  | eMH => some (mk, .same)
  | ePQH q => some (pq q, .same)
  | eHO => some (hid, .any)
  | _ => none

/-- The target of an edge tag. -/
def tgtSpec : Tag → Option (Tag × Sel)
  | eInPQ q => some (pq q, .same)
  | ePQ _ r => some (pq r, .d1)
  | eC _ _ => some (cut, .same)
  | eInM => some (mk, .same)
  | eCH => some (hid, .any)
  | eMH => some (hid, .any)
  | ePQH _ => some (hid, .any)
  | eHO => some (out, .any)
  | _ => none

/-- The domain kind of a tag. -/
def domK : Tag → DomK
  | pos => .diag
  | inp | hid | out | eHO => .single
  | pq _ => .diag
  | cut | eC _ _ | eCH => .adjK
  | mk | eInM | eMH => .markK
  | eInPQ _ | ePQH _ => .diag
  | ePQ _ _ => .lt

/-- The sign of the weight carried by a tag. -/
def neg : Tag → Bool
  | pq _ => true
  | ePQ q _ => !q
  | eC q s => q != s
  | eMH => true
  | _ => false

/-- The numerator kind of the weight carried by a tag. -/
def numK : Tag → NumK
  | hid | mk => .one
  | pq false => .below
  | pq true => .pow
  | eInPQ _ => .one
  | ePQ _ _ => .pow
  | eC _ _ => .one
  | eCH | eMH | eHO => .one
  | _ => .zero

end Tag

/-! ### Formulas -/

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (a b : α) : LS.Formula α := Term.equal (Term.var a) (Term.var b)

/-- An arc. -/
def adjF (a b : α) : LS.Formula α :=
  Relations.formula₂ adjSym (Term.var a) (Term.var b)

/-- A marked pair. -/
def markF (a b : α) : LS.Formula α :=
  Relations.formula₂ markSym (Term.var a) (Term.var b)

/-- The selection formula: argument `0` is the edge, argument `1` the node. -/
def selF : Sel → LS.Formula (Fin 2 × Fin 2)
  | .any => ⊤
  | .same => eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 1)
  | .d0 => eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 0)
  | .d1 => eqF (1, 0) (0, 1) ⊓ eqF (1, 1) (0, 1)

/-- The domain formulas. -/
noncomputable def domKF : DomK → LS.Formula (Fin 2)
  | .diag => eqF 0 1
  | .single => eqF 0 1 ⊓ minF 0
  | .adjK => adjF 0 1 ⊓ ∼(eqF 0 1)
  | .markK => markF 0 1
  | .lt => ltF 1 0

/-- The numerator formulas: argument `0` carries the weight, argument `1` is
the position. -/
noncomputable def numKF : NumK → LS.Formula (Fin 2 × Fin 2)
  | .zero => ⊥
  | .one => minF (1, 0)
  | .pow => eqF (1, 0) (0, 0)
  | .below => ltF (1, 0) (0, 0)

/-- A Boolean as a formula. -/
def boolF (b : Bool) : LS.Formula α := if b then ⊤ else ⊥

/-- The relation formula of an endpoint relation. -/
def endF (spec : Tag → Option (Tag × Sel)) (t0 t1 : Tag) : LS.Formula (Fin 2 × Fin 2) :=
  match spec t0 with
  | some (t, s) => if t1 = t then selF s else ⊥
  | none => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation LS Spec.L Tag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .node => fun t => boolF (t 0).isNode
    | _, .edge => fun t => boolF (t 0).isEdge
    | _, .pos => fun t => boolF (decide (t 0 = .pos))
    | _, .src => fun t => endF Tag.srcSpec (t 0) (t 1)
    | _, .tgt => fun t => endF Tag.tgtSpec (t 0) (t 1)
    | _, .le => fun t => if t 0 = .pos ∧ t 1 = .pos then leF (0, 0) (1, 0) else ⊥
    | _, .neg => fun t => boolF (t 0).neg
    | _, .num => fun t => if t 1 = .pos then numKF (t 0).numK else ⊥
    | _, .den => fun t =>
        if ((t 0).isNode || (t 0).isEdge) ∧ t 1 = .pos then minF (1, 0) else ⊥
  domFormula t := domKF t.domK

/-! ### Semantics -/

section Sem

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A]

/-- Semantics of a selection. -/
def selSem : Sel → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .any, _, _ => True
  | .same, e, u => u 0 = e 0 ∧ u 1 = e 1
  | .d0, e, u => u 0 = e 0 ∧ u 1 = e 0
  | .d1, e, u => u 0 = e 1 ∧ u 1 = e 1

/-- Semantics of a domain kind. -/
def domSem : DomK → (Fin 2 → A) → Prop
  | .diag, w => w 0 = w 1
  | .single, w => w 0 = w 1 ∧ ∀ a, w 0 ≤ a
  | .adjK, w => MAGAdj (w 0) (w 1) ∧ w 0 ≠ w 1
  | .markK, w => MAGMarked (w 0) (w 1)
  | .lt, w => w 1 < w 0

/-- Semantics of a numerator kind: whether the position `p` is a set bit. -/
def numSem : NumK → (Fin 2 → A) → A → Prop
  | .zero, _, _ => False
  | .one, _, p => ∀ a, p ≤ a
  | .pow, w, p => p = w 0
  | .below, w, p => p < w 0

/-- Semantics of an endpoint relation. -/
def endSem (spec : Tag → Option (Tag × Sel)) (x y : Tag × (Fin 2 → A)) : Prop :=
  match spec x.1 with
  | some (t, s) => y.1 = t ∧ selSem s x.2 y.2
  | none => False

theorem realize_eqF {α : Type} (v : α → A) (a b : α) : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

theorem realize_adjF {α : Type} (v : α → A) (a b : α) :
    (adjF a b).Realize v ↔ MAGAdj (v a) (v b) := by
  rw [adjF, Formula.realize_rel₂]
  simp [MAGAdj]

theorem realize_markF {α : Type} (v : α → A) (a b : α) :
    (markF a b).Realize v ↔ MAGMarked (v a) (v b) := by
  rw [markF, Formula.realize_rel₂]
  simp [MAGMarked]

theorem realize_boolF {α : Type} (v : α → A) (b : Bool) : (boolF b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

theorem realize_selF (s : Sel) (v : Fin 2 × Fin 2 → A) :
    (selF s).Realize v ↔ selSem s (fun j => v (0, j)) (fun j => v (1, j)) := by
  cases s <;> simp [selF, selSem, realize_eqF]

theorem realize_domKF (k : DomK) (v : Fin 2 → A) : (domKF k).Realize v ↔ domSem k v := by
  cases k <;> simp [domKF, domSem, realize_eqF, realize_adjF, realize_markF]

theorem realize_numKF (k : NumK) (v : Fin 2 × Fin 2 → A) :
    (numKF k).Realize v ↔ numSem k (fun j => v (0, j)) (v (1, 0)) := by
  cases k <;> simp [numKF, numSem, realize_eqF]

theorem realize_endF (spec : Tag → Option (Tag × Sel)) (t0 t1 : Tag) (v : Fin 2 × Fin 2 → A) :
    (endF spec t0 t1).Realize v ↔
      endSem spec (t0, fun j => v (0, j)) (t1, fun j => v (1, j)) := by
  unfold endF endSem
  rcases spec t0 with _ | ⟨t, s⟩
  · simp
  · by_cases h : t1 = t
    · simp [h, realize_selF]
    · simp [h]

end Sem

/-! ### The interpreted structure -/

section Struct

variable (A : Type) [Language.markedArcGraph.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev M : Type := interp.MapRel A

variable {A}

/-- The tag of an element. -/
abbrev tg (x : M A) : Tag := x.1.1

/-- The coordinates of an element. -/
abbrev co (x : M A) : Fin 2 → A := x.1.2

theorem dom_iff (t : Tag) (w : Fin 2 → A) :
    (interp.domFormula t).Realize w ↔ domSem t.domK w :=
  realize_domKF _ _

theorem mem_dom (x : M A) : domSem (tg x).domK (co x) := (dom_iff _ _).mp x.2

open Spec

theorem node_iff (x : M A) : FNNode x ↔ (tg x).isNode = true := realize_boolF _ _

theorem edge_iff (x : M A) : FNEdge x ↔ (tg x).isEdge = true := realize_boolF _ _

theorem pos_iff (x : M A) : FNPos x ↔ tg x = .pos := by
  show (boolF _).Realize _ ↔ _
  rw [realize_boolF, decide_eq_true_iff]
  rfl

theorem neg_iff (x : M A) : FNNeg x ↔ (tg x).neg = true := realize_boolF _ _

theorem src_iff (x y : M A) : FNSrc x y ↔ endSem Tag.srcSpec x.1 y.1 := by
  show (endF _ _ _).Realize _ ↔ _
  rw [realize_endF]
  rfl

theorem tgt_iff (x y : M A) : FNTgt x y ↔ endSem Tag.tgtSpec x.1 y.1 := by
  show (endF _ _ _).Realize _ ↔ _
  rw [realize_endF]
  rfl

theorem le_iff (x y : M A) : FNLe x y ↔ tg x = .pos ∧ tg y = .pos ∧ co x 0 ≤ co y 0 := by
  change (if tg x = .pos ∧ tg y = .pos then leF (L := Language.markedArcGraph) (0, 0) (1, 0)
    else ⊥ : LS.Formula (Fin 2 × Fin 2)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  split_ifs with h
  · rw [realize_leF]
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

theorem num_iff (x y : M A) : FNNum x y ↔ tg y = .pos ∧ numSem (tg x).numK (co x) (co y 0) := by
  change (if tg y = .pos then numKF (tg x).numK
    else ⊥ : LS.Formula (Fin 2 × Fin 2)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  split_ifs with h
  · rw [realize_numKF]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨h1, -⟩
    exact h h1

theorem den_iff (x y : M A) :
    FNDen x y ↔ ((tg x).isNode = true ∨ (tg x).isEdge = true) ∧ tg y = .pos ∧ ∀ a, co y 0 ≤ a := by
  change (if ((tg x).isNode || (tg x).isEdge) ∧ tg y = .pos then
    minF (L := Language.markedArcGraph) (1, 0)
    else ⊥ : LS.Formula (Fin 2 × Fin 2)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  split_ifs with h
  · rw [realize_minF]
    simp only [Bool.or_eq_true] at h
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨h1, h2, -⟩
    simp only [Bool.or_eq_true] at h
    exact h ⟨h1, h2⟩

end Struct

end FNNRed
