import Spec
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Ordered
import DescriptiveComplexity.Padding

/-!
# The interpretation: ordered marked graphs to Weitzman-diversity instances

The reduction of Theorem 3.1 (Independent Set to `DiversityComputation[δ_W]`)
as a one-dimensional ordered first-order interpretation with six tags.

* `vx`: the elements of `S` of the paper's reduction, one per vertex, at
  distance `1` (adjacent) or `2` (non-adjacent) from each other.
* `gx`, `mx`: a *counting chain*, one element per vertex (`gx`) and one per
  marked vertex (`mx`; the unmarked ones are spare bit positions). The distance
  between two chain elements is `2 ^ r - 1`, where `r` is the rank of the bit
  position attached to the larger one: `pg` for `gx`, `pm` for `mx`.
* `tp`: high bit positions; the chain and the vertices are at distance
  `D + 1`, `D` the number written on the `tp` positions.

The threshold is `D + ∑ 2 ^ r` over the chain elements but the first one. A
first-order formula cannot write the paper's threshold `n + k - 2` in binary;
the chain makes up for it, contributing `∑ (2 ^ r - 1)` to `δ_W`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace WRed

/-- The ordered expansion of the language of marked graphs. -/
abbrev mgOrd : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol in the ordered expansion. -/
abbrev adjSym : mgOrd.Relations 2 := Sum.inl mgAdj

/-- The mark symbol in the ordered expansion. -/
abbrev markSym : mgOrd.Relations 1 := Sum.inl mgMarked

section Builders

variable {α : Type}

/-- Adjacency, as a formula. -/
def adjF (x y : α) : mgOrd.Formula α :=
  Relations.formula₂ adjSym (Term.var x) (Term.var y)

/-- Mark, as a formula. -/
def markF (x : α) : mgOrd.Formula α :=
  Relations.formula₁ markSym (Term.var x)

/-- Order, as a formula. -/
def leF (x y : α) : mgOrd.Formula α :=
  Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- Equality, as a formula. -/
def eqF (x y : α) : mgOrd.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Strict order, as a formula. -/
def ltF (x y : α) : mgOrd.Formula α := leF x y ⊓ ∼(eqF x y)

/-- Minimum, as a formula. -/
noncomputable def minF (x : α) : mgOrd.Formula α := botF (L := Language.markedGraph) x

/-- Symmetric adjacency, as a formula. -/
def adjSF (x y : α) : mgOrd.Formula α := adjF x y ⊔ adjF y x

/-- `x` has exactly one element below it, as a formula. -/
noncomputable def sndF (x : α) : mgOrd.Formula α :=
  Formula.iExs (β := Fin 1)
    (ltF (Sum.inr 0) (Sum.inl x) ⊓
      Formula.iAlls (β := Fin 1)
        (ltF (Sum.inr 0) (Sum.inl (Sum.inl x)) ⟹ eqF (Sum.inr 0) (Sum.inl (Sum.inr 0))))

end Builders

/-- The second element of a linear order. -/
def IsSnd {A : Type} [LinearOrder A] (c : A) : Prop := ∃ m, m < c ∧ ∀ c', c' < c → c' = m

section RealizeBuilders

variable {α A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_adjF {x y : α} : (adjF x y).Realize v ↔ MGAdj (v x) (v y) := by
  rw [adjF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_markF {x : α} : (markF x).Realize v ↔ MGMarked (v x) := by
  rw [markF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_leF {x y : α} : (leF x y).Realize v ↔ v x ≤ v y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_ltF {x y : α} : (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF, lt_iff_le_and_ne]

@[simp] theorem realize_minF {x : α} : (minF x).Realize v ↔ IsBot (v x) := realize_botF

@[simp] theorem realize_adjSF {x y : α} :
    (adjSF x y).Realize v ↔ (MGAdj (v x) (v y) ∨ MGAdj (v y) (v x)) := by
  simp [adjSF]

@[simp] theorem realize_sndF {x : α} : (sndF x).Realize v ↔ IsSnd (v x) := by
  simp only [sndF, Formula.realize_iExs, Formula.realize_inf, realize_ltF, Formula.realize_iAlls,
    Formula.realize_imp, realize_eqF, Sum.elim_inl, Sum.elim_inr, IsSnd]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i 0, h1, fun c hc => h2 (fun _ => c) hc⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨fun _ => m, h1, fun i hi => h2 (i 0) hi⟩

end RealizeBuilders

/-! ### Tags -/

/-- The tags of the interpretation. -/
inductive WTag : Type
  /-- Vertices of the paper's reduction. -/
  | vx
  /-- Chain elements, one per vertex. -/
  | gx
  /-- Chain elements for the marked vertices (spare positions otherwise). -/
  | mx
  /-- Bit positions attached to `gx`. -/
  | pg
  /-- Bit positions attached to `mx`. -/
  | pm
  /-- High bit positions. -/
  | tp
  deriving DecidableEq

instance : Fintype WTag where
  elems := {.vx, .gx, .mx, .pg, .pm, .tp}
  complete := by intro t; cases t <;> decide

instance : Nonempty WTag := ⟨.vx⟩

/-- The order of the tags: points first, positions next, spare positions last. -/
def WTag.idx : WTag → ℕ
  | .vx => 0
  | .gx => 1
  | .pg => 2
  | .pm => 3
  | .tp => 4
  | .mx => 5

theorem WTag.idx_inj {t t' : WTag} (h : t.idx = t'.idx) : t = t' := by
  cases t <;> cases t' <;> first | rfl | (simp [WTag.idx] at h)

/-! ### The defining formulas -/

section Formulas

variable {α : Type}

/-- The element of tag `t` over `x` is an element of `S`. -/
noncomputable def ptA (t : WTag) (x : α) : mgOrd.Formula α :=
  match t with
  | .vx => ⊤
  | .gx => ⊤
  | .mx => markF x
  | _ => ⊥

/-- Comparison of tags, then coordinates. -/
noncomputable def lexA (t t' : WTag) (x y : α) : mgOrd.Formula α :=
  if t.idx < t'.idx then ⊤ else if t = t' then leF x y else ⊥

/-- The order: elements of `S` first, then positions, each by tag then
coordinate. -/
noncomputable def leRel (t t' : WTag) : mgOrd.Formula (Fin 2 × Fin 1) :=
  (ptA t (0, 0) ⊓ ∼(ptA t' (1, 0))) ⊔
    ((ptA t (0, 0) ⊓ ptA t' (1, 0)) ⊓ lexA t t' (0, 0) (1, 0)) ⊔
    ((∼(ptA t (0, 0)) ⊓ ∼(ptA t' (1, 0))) ⊓ lexA t t' (0, 0) (1, 0))

/-- The bits of the numerators of the distances. -/
noncomputable def numRel (t₁ t₂ t₃ : WTag) : mgOrd.Formula (Fin 3 × Fin 1) :=
  let u : Fin 3 × Fin 1 := (0, 0)
  let v : Fin 3 × Fin 1 := (1, 0)
  let w : Fin 3 × Fin 1 := (2, 0)
  match t₁, t₂, t₃ with
  | .vx, .vx, .pg => ∼(eqF u v) ⊓ ((adjSF u v ⊓ minF w) ⊔ (∼(adjSF u v) ⊓ sndF w))
  | .vx, .gx, .pg => minF w
  | .vx, .gx, .tp => ⊤
  | .vx, .mx, .pg => markF v ⊓ minF w
  | .vx, .mx, .tp => markF v
  | .gx, .vx, .pg => minF w
  | .gx, .vx, .tp => ⊤
  | .mx, .vx, .pg => markF u ⊓ minF w
  | .mx, .vx, .tp => markF u
  | .gx, .gx, .pg => ∼(eqF u v) ⊓ (ltF w u ⊔ ltF w v)
  | .gx, .mx, .pg => markF v
  | .gx, .mx, .pm => markF v ⊓ ltF w v
  | .mx, .gx, .pg => markF u
  | .mx, .gx, .pm => markF u ⊓ ltF w u
  | .mx, .mx, .pg => (markF u ⊓ markF v) ⊓ ∼(eqF u v)
  | .mx, .mx, .pm => ((markF u ⊓ markF v) ⊓ ∼(eqF u v)) ⊓ (ltF w u ⊔ ltF w v)
  | _, _, _ => ⊥

/-- The bits of the denominators of the distances: all are `1`. -/
noncomputable def denRel (t₁ t₂ t₃ : WTag) : mgOrd.Formula (Fin 3 × Fin 1) :=
  match t₃ with
  | .pg => (ptA t₁ (0, 0) ⊓ ptA t₂ (1, 0)) ⊓ minF (2, 0)
  | _ => ⊥

/-- The bits of the numerator of the threshold. -/
noncomputable def thNumRel (t : WTag) : mgOrd.Formula (Fin 1 × Fin 1) :=
  match t with
  | .tp => ⊤
  | .pg => ∼(minF (0, 0))
  | .pm => markF (0, 0)
  | _ => ⊥

/-- The bits of the denominator of the threshold: it is `1`. -/
noncomputable def thDenRel (t : WTag) : mgOrd.Formula (Fin 1 × Fin 1) :=
  match t with
  | .pg => minF (0, 0)
  | _ => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp : FOInterpretation mgOrd Spec.L WTag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .pt => fun t => ptA (t 0) (0, 0)
    | _, .pos => fun t => ∼(ptA (t 0) (0, 0))
    | _, .le => fun t => leRel (t 0) (t 1)
    | _, .num => fun t => numRel (t 0) (t 1) (t 2)
    | _, .den => fun t => denRel (t 0) (t 1) (t 2)
    | _, .thNum => fun t => thNumRel (t 0)
    | _, .thDen => fun t => thDenRel (t 0)
    | _, .neg => fun _ => ⊥

/-! ### Points of the interpreted structure -/

section Points

variable {A : Type}

/-- The point of tag `t` over `a`. -/
def P (t : WTag) (a : A) : interp.Map A := (t, fun _ => a)

theorem P_surj (x : interp.Map A) : x = P x.1 (x.2 0) := by
  obtain ⟨t, w⟩ := x
  refine Prod.ext rfl (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  rfl

theorem P_inj {t t' : WTag} {a a' : A} : P t a = P t' a' ↔ t = t' ∧ a = a' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) 0⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem P_fst (t : WTag) (a : A) : (P t a).1 = t := rfl
@[simp] theorem P_snd (t : WTag) (a : A) (j : Fin 1) : (P t a).2 j = a := rfl

theorem P_cases (x : interp.Map A) : ∃ t a, x = P t a := ⟨x.1, x.2 0, P_surj x⟩

end Points

/-! ### Semantics -/

section Semantics

variable {A : Type} [Language.markedGraph.Structure A]

/-- Symmetric adjacency. -/
def AdjS (a b : A) : Prop := MGAdj a b ∨ MGAdj b a

/-- Being an element of `S`. -/
def IsPt (t : WTag) (a : A) : Prop :=
  match t with
  | .vx => True
  | .gx => True
  | .mx => MGMarked a
  | _ => False

@[simp] theorem isPt_vx (a : A) : IsPt .vx a := trivial
@[simp] theorem isPt_gx (a : A) : IsPt .gx a := trivial
@[simp] theorem isPt_mx (a : A) : IsPt .mx a ↔ MGMarked a := Iff.rfl
@[simp] theorem isPt_pg (a : A) : ¬IsPt .pg a := id
@[simp] theorem isPt_pm (a : A) : ¬IsPt .pm a := id
@[simp] theorem isPt_tp (a : A) : ¬IsPt .tp a := id

@[simp] theorem realize_ptA [LinearOrder A] {α : Type} {v : α → A} (t : WTag) (x : α) :
    (ptA t x).Realize v ↔ IsPt t (v x) := by
  cases t <;> simp [ptA, IsPt]

variable [LinearOrder A]

/-- The numerator bits, semantically. -/
def NumSem (t₁ t₂ t₃ : WTag) (a b c : A) : Prop :=
  match t₁, t₂, t₃ with
  | .vx, .vx, .pg => a ≠ b ∧ ((AdjS a b ∧ IsBot c) ∨ (¬AdjS a b ∧ IsSnd c))
  | .vx, .gx, .pg => IsBot c
  | .vx, .gx, .tp => True
  | .vx, .mx, .pg => MGMarked b ∧ IsBot c
  | .vx, .mx, .tp => MGMarked b
  | .gx, .vx, .pg => IsBot c
  | .gx, .vx, .tp => True
  | .mx, .vx, .pg => MGMarked a ∧ IsBot c
  | .mx, .vx, .tp => MGMarked a
  | .gx, .gx, .pg => a ≠ b ∧ (c < a ∨ c < b)
  | .gx, .mx, .pg => MGMarked b
  | .gx, .mx, .pm => MGMarked b ∧ c < b
  | .mx, .gx, .pg => MGMarked a
  | .mx, .gx, .pm => MGMarked a ∧ c < a
  | .mx, .mx, .pg => (MGMarked a ∧ MGMarked b) ∧ a ≠ b
  | .mx, .mx, .pm => ((MGMarked a ∧ MGMarked b) ∧ a ≠ b) ∧ (c < a ∨ c < b)
  | _, _, _ => False

theorem pt_iff (t : WTag) (a : A) : Spec.WDPt (P t a) ↔ IsPt t a := by
  rw [Spec.WDPt, FOInterpretation.relMap_map]
  simp [interp, P]

theorem pos_iff (t : WTag) (a : A) : Spec.WDPos (P t a) ↔ ¬IsPt t a := by
  rw [Spec.WDPos, FOInterpretation.relMap_map]
  simp [interp, P]

theorem realize_leRel (t t' : WTag) (v : Fin 2 × Fin 1 → A) :
    (leRel t t').Realize v ↔
    (IsPt t (v (0, 0)) ∧ ¬IsPt t' (v (1, 0))) ∨
      ((IsPt t (v (0, 0)) ∧ IsPt t' (v (1, 0))) ∨ (¬IsPt t (v (0, 0)) ∧ ¬IsPt t' (v (1, 0)))) ∧
      (t.idx < t'.idx ∨ (t = t' ∧ v (0, 0) ≤ v (1, 0))) := by
  have hlex : (lexA t t' (0, 0) (1, 0)).Realize v ↔
      (t.idx < t'.idx ∨ (t = t' ∧ v (0, 0) ≤ v (1, 0))) := by
    unfold lexA
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  simp only [leRel, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    realize_ptA, hlex]
  tauto

theorem le_iff (t t' : WTag) (a b : A) : Spec.WDLe (P t a) (P t' b) ↔
    (IsPt t a ∧ ¬IsPt t' b) ∨ ((IsPt t a ∧ IsPt t' b) ∨ (¬IsPt t a ∧ ¬IsPt t' b)) ∧
      (t.idx < t'.idx ∨ (t = t' ∧ a ≤ b)) := by
  rw [Spec.WDLe, FOInterpretation.relMap_map]
  exact realize_leRel t t' _

set_option maxHeartbeats 1000000 in
theorem realize_numRel (t₁ t₂ t₃ : WTag) (v : Fin 3 × Fin 1 → A) :
    (numRel t₁ t₂ t₃).Realize v ↔ NumSem t₁ t₂ t₃ (v (0, 0)) (v (1, 0)) (v (2, 0)) := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [numRel, NumSem, AdjS]

theorem num_iff (t₁ t₂ t₃ : WTag) (a b c : A) :
    Spec.WDNum (P t₁ a) (P t₂ b) (P t₃ c) ↔ NumSem t₁ t₂ t₃ a b c := by
  rw [Spec.WDNum, FOInterpretation.relMap_map]
  exact realize_numRel _ _ _ _

theorem den_iff (t₁ t₂ t₃ : WTag) (a b c : A) :
    Spec.WDDen (P t₁ a) (P t₂ b) (P t₃ c) ↔ t₃ = .pg ∧ IsPt t₁ a ∧ IsPt t₂ b ∧ IsBot c := by
  rw [Spec.WDDen, FOInterpretation.relMap_map]
  cases t₃ <;> simp [interp, denRel, P, and_assoc]

theorem thNum_iff (t : WTag) (c : A) : Spec.WDThNum (P t c) ↔
    t = .tp ∨ (t = .pg ∧ ¬IsBot c) ∨ (t = .pm ∧ MGMarked c) := by
  rw [Spec.WDThNum, FOInterpretation.relMap_map]
  cases t <;> simp [interp, thNumRel, P]

theorem thDen_iff (t : WTag) (c : A) : Spec.WDThDen (P t c) ↔ t = .pg ∧ IsBot c := by
  rw [Spec.WDThDen, FOInterpretation.relMap_map]
  cases t <;> simp [interp, thDenRel, P]

theorem not_neg : ¬Spec.WDNeg (interp.Map A) := by
  rw [Spec.WDNeg, FOInterpretation.relMap_map]
  simp [interp]

end Semantics

end WRed
