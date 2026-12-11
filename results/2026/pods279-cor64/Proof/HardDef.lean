import Proof.Member
import DescriptiveComplexity.Problems.Reachability
import DescriptiveComplexity.TransitiveClosureReach
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderWalk

/-!
# Hardness: the interpretation

A graph with marked sources and targets is mapped to the encoding of the database of the
property graph with one node per vertex and one edge per edge, sources labelled `0` and
targets labelled `1`. Node identifiers are pairs `(νa, 0)`, edge identifiers are pairs
`(νa, νb)`, where `νa` is a number written with one bit.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace PGQ.Hard

open FirstOrder Language Structure DescriptiveComplexity

/-- The ordered graph vocabulary. -/
abbrev LG : FirstOrder.Language.{0, 0} := Language.stGraph.sum Language.order

/-- Atomic conditions on coordinates. -/
inductive HAtom (α : Type)
  | eq (x y : α)
  | lt (x y : α)
  | edge (x y : α)
  | src (x : α)
  | tgt (x : α)
  | min (x : α)

/-- The formula of an atom. -/
noncomputable def HAtom.formula {α : Type} : HAtom α → LG.Formula α
  | .eq x y => Term.equal (Term.var x) (Term.var y)
  | .lt x y => ltF x y
  | .edge x y => Relations.formula₂ sgEdgeO (Term.var x) (Term.var y)
  | .src x => Relations.formula₁ sgSourceO (Term.var x)
  | .tgt x => Relations.formula₁ sgTargetO (Term.var x)
  | .min x => minF x

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-- The meaning of an atom. -/
def HAtom.Holds {α : Type} (w : α → A) : HAtom α → Prop
  | .eq x y => w x = w y
  | .lt x y => w x < w y
  | .edge x y => SGEdge (w x) (w y)
  | .src x => SGSource (w x)
  | .tgt x => SGTarget (w x)
  | .min x => ∀ a, w x ≤ a

theorem HAtom.realize {α : Type} (a : HAtom α) (w : α → A) : a.formula.Realize w ↔ a.Holds w := by
  cases a with
  | eq x y => simp [HAtom.formula, HAtom.Holds]
  | lt x y => simp [HAtom.formula, HAtom.Holds]
  | edge x y =>
    simp only [HAtom.formula, HAtom.Holds, Formula.realize_rel₂, Term.realize_var]; rfl
  | src x =>
    simp only [HAtom.formula, HAtom.Holds, Formula.realize_rel₁, Term.realize_var]; rfl
  | tgt x =>
    simp only [HAtom.formula, HAtom.Holds, Formula.realize_rel₁, Term.realize_var]; rfl
  | min x => simp [HAtom.formula, HAtom.Holds]

/-- The formula of a specification: `⊥`, or a conjunction of atoms. -/
noncomputable def specF {α : Type} : Option (List (HAtom α)) → LG.Formula α
  | none => ⊥
  | some l => (l.map HAtom.formula).foldr (· ⊓ ·) ⊤

/-- The meaning of a specification. -/
def SpecHolds {α : Type} (w : α → A) : Option (List (HAtom α)) → Prop
  | none => False
  | some l => ∀ a ∈ l, a.Holds w

theorem realize_specF {α : Type} (o : Option (List (HAtom α))) (w : α → A) :
    (specF o).Realize w ↔ SpecHolds w o := by
  cases o with
  | none => simp [specF, SpecHolds]
  | some l =>
    simp only [specF, SpecHolds]
    induction l with
    | nil => simp
    | cons a l ih => simp [Formula.realize_inf, ih, HAtom.realize]

/-! ### Tags -/

/-- The tags of the interpretation. -/
inductive HTag
  /-- the value of a vertex -/
  | vn
  /-- the value `0` -/
  | vm
  /-- the value `1` -/
  | vl
  /-- the positions of rank `j < 6` -/
  | pc (j : Fin 6)
  /-- the position carrying the bit of a vertex -/
  | pb
  /-- the node tuple of a vertex -/
  | tn
  /-- the edge tuple of an edge -/
  | te
  /-- the source tuple of an edge -/
  | ts
  /-- the target tuple of an edge -/
  | tt
  /-- the label-`0` tuple of a source vertex -/
  | tl0
  /-- the label-`1` tuple of a target vertex -/
  | tl1
  deriving DecidableEq

/-- An enumeration of the tags. -/
def HTag.toSum : HTag → Fin 3 ⊕ Fin 6 ⊕ Fin 7
  | .vn => Sum.inl 0 | .vm => Sum.inl 1 | .vl => Sum.inl 2
  | .pc j => Sum.inr (Sum.inl j)
  | .pb => Sum.inr (Sum.inr 0) | .tn => Sum.inr (Sum.inr 1) | .te => Sum.inr (Sum.inr 2)
  | .ts => Sum.inr (Sum.inr 3) | .tt => Sum.inr (Sum.inr 4) | .tl0 => Sum.inr (Sum.inr 5)
  | .tl1 => Sum.inr (Sum.inr 6)

theorem HTag.toSum_injective : Function.Injective HTag.toSum := by
  intro a b h
  cases a <;> cases b <;> simp_all [HTag.toSum]

instance : Finite HTag := Finite.of_injective _ HTag.toSum_injective

/-- The columns of a tuple tag: the tag of the value, and the coordinate of the tuple the
value's coordinate equals (for vertex values). -/
def cols : HTag → List (HTag × Option (Fin 2))
  | .tn => [(.vn, some 0), (.vm, none)]
  | .te => [(.vn, some 0), (.vn, some 1)]
  | .ts => [(.vn, some 0), (.vn, some 1), (.vn, some 0), (.vm, none)]
  | .tt => [(.vn, some 0), (.vn, some 1), (.vn, some 1), (.vm, none)]
  | .tl0 => [(.vn, some 0), (.vm, none), (.vm, none)]
  | .tl1 => [(.vn, some 0), (.vm, none), (.vl, none)]
  | _ => []

/-- The relation a tuple tag belongs to. -/
def relIdx : HTag → Option (Fin 6)
  | .tn => some 0
  | .te => some 1
  | .ts => some 2
  | .tt => some 3
  | .tl0 => some 4
  | .tl1 => some 4
  | _ => none

/-- The domain of a tag. -/
def dom : HTag → List (HAtom (Fin 2))
  | .vn => [.min 1]
  | .vm => [.min 0, .min 1]
  | .vl => [.min 0, .min 1]
  | .pc _ => [.min 0, .min 1]
  | .pb => [.min 1]
  | .tn => [.min 1]
  | .te => [.edge 0 1]
  | .ts => [.edge 0 1]
  | .tt => [.edge 0 1]
  | .tl0 => [.src 0, .min 1]
  | .tl1 => [.tgt 0, .min 1]

/-- Value tags. -/
def isValTag : HTag → Bool
  | .vn | .vm | .vl => true
  | _ => false

/-- Position tags. -/
def isPosTag : HTag → Bool
  | .pc _ | .pb => true
  | _ => false

/-- Tuple tags. -/
def isTupTag : HTag → Bool
  | .tn | .te | .ts | .tt | .tl0 | .tl1 => true
  | _ => false

/-- The order of positions. -/
def specLt : HTag → HTag → Option (List (HAtom (Fin 2 × Fin 2)))
  | .pc i, .pc j => if i < j then some [] else none
  | .pc _, .pb => some []
  | .pb, .pb => some [.lt (0, 0) (1, 0)]
  | _, _ => none

/-- The bits. -/
def specBit : HTag → HTag → Option (List (HAtom (Fin 2 × Fin 2)))
  | .vn, .pb => some [.eq (0, 0) (1, 0)]
  | .vl, .pc j => if j = 0 then some [] else none
  | _, _ => none

/-- Membership of tuples in relations. -/
def specInRel : HTag → HTag → Option (List (HAtom (Fin 2 × Fin 2)))
  | t, .pc j => if relIdx t = some j then some [] else none
  | _, _ => none

/-- The entries of tuples. -/
def specEntry : HTag → HTag → HTag → Option (List (HAtom (Fin 3 × Fin 2)))
  | t, .pc j, v => match (cols t)[j.1]? with
    | some (tv, oc) => if tv = v then some (match oc with
        | some c => [.eq (0, c) (2, 0)]
        | none => []) else none
    | none => none
  | _, _, _ => none

/-- The specification of every relation. -/
def spec : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → HTag) →
    Option (List (HAtom (Fin n × Fin 2)))
  | _, .val, t => if isValTag (t 0) then some [] else none
  | _, .pos, t => if isPosTag (t 0) then some [] else none
  | _, .tup, t => if isTupTag (t 0) then some [] else none
  | _, .lt, t => specLt (t 0) (t 1)
  | _, .bit, t => specBit (t 0) (t 1)
  | _, .rel, t => match t 0 with
    | .pc _ => some []
    | _ => none
  | _, .inRel, t => specInRel (t 0) (t 1)
  | _, .entry, t => specEntry (t 0) (t 1) (t 2)
  | _, .cand, _ => none

/-- The interpretation. -/
noncomputable def hInterp : RelFOInterpretation LG Language.pgqDb HTag 2 where
  relFormula R t := specF (spec R t)
  domFormula t := specF (some (dom t))

/-! ### The interpreted structure -/

variable (A) in
/-- The interpreted structure. -/
abbrev HB : Type := hInterp.MapRel A

/-- The tag of an element. -/
def tg (x : HB A) : HTag := x.1.1

/-- The coordinates of an element. -/
def cd (x : HB A) : Fin 2 → A := x.1.2

theorem dom_holds (x : HB A) : SpecHolds (cd x) (some (dom (tg x))) := (realize_specF _ _).mp x.2

theorem relMap_iff {n : ℕ} (R : Language.pgqDb.Relations n) (xs : Fin n → HB A) :
    RelMap R xs ↔ SpecHolds (fun p => cd (xs p.1) p.2) (spec R (fun i => tg (xs i))) :=
  (hInterp.relMap_mapRel A R xs).trans (realize_specF _ _)

theorem ext' {x y : HB A} (h1 : tg x = tg y) (h2 : cd x = cd y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem isVal_iff (x : HB A) : IsVal x ↔ isValTag (tg x) = true := by
  rw [IsVal, relMap_iff]
  simp only [spec, Matrix.cons_val_zero]
  split_ifs with h <;> simp [SpecHolds, h]

theorem isPos_iff (x : HB A) : IsPos x ↔ isPosTag (tg x) = true := by
  rw [IsPos, relMap_iff]
  simp only [spec, Matrix.cons_val_zero]
  split_ifs with h <;> simp [SpecHolds, h]

theorem isTup_iff (x : HB A) : IsTup x ↔ isTupTag (tg x) = true := by
  rw [IsTup, relMap_iff]
  simp only [spec, Matrix.cons_val_zero]
  split_ifs with h <;> simp [SpecHolds, h]

theorem isRel_iff (x : HB A) : IsRel x ↔ ∃ j, tg x = .pc j := by
  rw [IsRel, relMap_iff]
  simp only [spec, Matrix.cons_val_zero]
  cases tg x <;> simp [SpecHolds]

theorem lt_iff (x y : HB A) : Lt x y ↔ (∃ i j, tg x = .pc i ∧ tg y = .pc j ∧ i < j) ∨
    (∃ i, tg x = .pc i ∧ tg y = .pb) ∨ (tg x = .pb ∧ tg y = .pb ∧ cd x 0 < cd y 0) := by
  rw [Lt, relMap_iff]
  simp only [spec, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases tg x <;> cases tg y <;> simp [specLt, SpecHolds, HAtom.Holds] <;> split_ifs <;>
    simp_all [SpecHolds]

theorem bit_iff (v p : HB A) : Bit v p ↔ (tg v = .vn ∧ tg p = .pb ∧ cd v 0 = cd p 0) ∨
    (tg v = .vl ∧ tg p = .pc 0) := by
  rw [Bit, relMap_iff]
  simp only [spec, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases tg v <;> cases tg p <;> simp [specBit, SpecHolds, HAtom.Holds] <;> split_ifs <;>
    simp_all [SpecHolds]

theorem inRel_iff (t p : HB A) : InRel t p ↔ ∃ j, tg p = .pc j ∧ relIdx (tg t) = some j := by
  rw [InRel, relMap_iff]
  simp only [spec, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases tg p <;> simp [specInRel, SpecHolds] <;> split_ifs <;> simp_all [SpecHolds]

theorem entry_iff (t p v : HB A) : Entry t p v ↔ ∃ j : Fin 6, tg p = .pc j ∧
    ∃ oc, (cols (tg t))[j.1]? = some (tg v, oc) ∧ ∀ c, oc = some c → cd t c = cd v 0 := by
  rw [Entry, relMap_iff]
  simp only [spec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  cases hp : tg p
  case pc j =>
    simp only [specEntry, HTag.pc.injEq, exists_eq_left']
    rcases h : (cols (tg t))[j.1]? with _ | ⟨tv, oc⟩
    · simp [SpecHolds]
    · simp only [Option.some.injEq, Prod.mk.injEq]
      by_cases hv : tv = tg v
      · subst hv
        rw [if_pos rfl]
        cases oc with
        | none => simp [SpecHolds]
        | some c => simp [SpecHolds, HAtom.Holds]
      · rw [if_neg hv]
        simp only [SpecHolds, false_iff, not_exists, not_and]
        intro oc' h1
        exact (hv h1.1).elim
  all_goals simp [specEntry, SpecHolds]

theorem not_cand (p v : HB A) : ¬ Cand p v := by
  rw [Cand, relMap_iff]
  simp [spec, SpecHolds]

end PGQ.Hard
