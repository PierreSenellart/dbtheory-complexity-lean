import Proof.Interp

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The relations of the interpreted structure, element by element

Every element `x` of the output is a tag `tg x` and a point `pt x` of the input; the relations
of the output are read off the tags and the points.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

open Tg

variable {n : ℕ} {spec : Fin n → RowSpec} {sel : Fin n → Bool}
variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

/-- The tag of an element of the output. -/
def tg (x : (interp n spec sel).MapRel A) : Tg n := x.1.1

/-- The point of an element of the output. -/
def pt (x : (interp n spec sel).MapRel A) : A := x.1.2 0

/-- The order inside a tag, as a proposition. -/
def withinP : Tg n → A → A → Prop
  | icol => fun a b => a ≤ b
  | ipos => fun a b => BWLe a b
  | hi => fun a b => a ≤ b
  | _ => fun _ _ => True

/-- The domain of a tag, as a proposition. -/
def domP : Tg n → A → Prop
  | icol => fun a => BWItem a
  | ipos => fun a => BWPosn a
  | hi => fun _ => True
  | _ => fun a => IsBot a

/-- The signs of the numerators, as a proposition. -/
def negP (spec : Fin n → RowSpec) (t₁ t₂ : Tg n) : Prop :=
  match t₁ with
  | row r => match entOf (spec r) t₂ with
    | some e => e.neg = true
    | none => False
  | _ => False

/-- The bits of `2N`, as a proposition. -/
def dblP (c p : Tg n) (a b : A) : Prop :=
  (c = icol ∧ p = ipos ∧ BWBit a b) ∨ (c = xcol ∧ p = ipos ∧ BWTgt b)

/-- The bits of a magnitude, as a proposition. -/
def magP (m : Mag) (c p : Tg n) (a b : A) : Prop :=
  match m with
  | .zero => False
  | .dbl => dblP c p a b
  | .dbl1 => p = low ∨ dblP c p a b
  | .big => p = top

/-- The bits of the numerators, as a proposition. -/
def bitP (spec : Fin n → RowSpec) (t₁ t₂ t₃ : Tg n) (a b : A) : Prop :=
  match t₁ with
  | row r => match entOf (spec r) t₂ with
    | some e => magP e.mag t₂ t₃ a b
    | none => False
  | _ => False

section Realize

variable {α : Type} {v : α → A}

theorem realize_withinF (t : Tg n) (v : Fin 2 × Fin 1 → A) :
    (withinF t).Realize v ↔ withinP t (v (0, 0)) (v (1, 0)) := by
  cases t <;> simp [withinF, withinP]

theorem realize_leTF (t₁ t₂ : Tg n) (v : Fin 2 × Fin 1 → A) :
    (leTF t₁ t₂).Realize v ↔
      key t₁ < key t₂ ∨ (t₁ = t₂ ∧ withinP t₁ (v (0, 0)) (v (1, 0))) := by
  unfold leTF
  split_ifs with h1 h2
  · simp [h1]
  · subst h2; simp [realize_withinF]
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩

theorem realize_dblF (c p : Tg n) (v : Fin 3 × Fin 1 → A) :
    (dblF c p).Realize v ↔ dblP c p (v (1, 0)) (v (2, 0)) := by
  unfold dblF dblP
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; simp
  · obtain ⟨rfl, rfl⟩ := h2; simp
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨fun hc hp _ => h1 ⟨hc, hp⟩, fun hc hp _ => h2 ⟨hc, hp⟩⟩

theorem realize_magF (m : Mag) (c p : Tg n) (v : Fin 3 × Fin 1 → A) :
    (magF m c p).Realize v ↔ magP m c p (v (1, 0)) (v (2, 0)) := by
  cases m
  · simp [magF, magP]
  · simp [magF, magP, realize_dblF]
  · show (if p = low then ⊤ else dblF c p).Realize v ↔ (p = low ∨ dblP c p (v (1, 0)) (v (2, 0)))
    split_ifs with h
    · simp [h]
    · simp [h, realize_dblF]
  · show (if p = top then ⊤ else ⊥ : bwOrd.Formula _).Realize v ↔ p = top
    split_ifs with h <;> simp [h]

theorem realize_numBitF (t₁ t₂ t₃ : Tg n) (v : Fin 3 × Fin 1 → A) :
    (numBitF spec t₁ t₂ t₃).Realize v ↔ bitP spec t₁ t₂ t₃ (v (1, 0)) (v (2, 0)) := by
  unfold numBitF bitP
  cases t₁ with
  | row r =>
    simp only
    cases entOf (spec r) t₂ with
    | none => simp
    | some e => simp [realize_magF]
  | _ => simp

theorem realize_numNegF (t₁ t₂ : Tg n) (v : Fin 2 × Fin 1 → A) :
    (numNegF spec t₁ t₂).Realize v ↔ negP spec t₁ t₂ := by
  unfold numNegF negP
  cases t₁ with
  | row r =>
    simp only
    cases entOf (spec r) t₂ with
    | none => simp
    | some e =>
      show (if e.neg = true then ⊤ else ⊥ : bwOrd.Formula _).Realize v ↔ e.neg = true
      split_ifs with h <;> simp [h]
  | _ => simp

theorem realize_domF (t : Tg n) (w : Fin 1 → A) : (domF t).Realize w ↔ domP t (w 0) := by
  cases t <;> simp [domF, domP]

end Realize

section Relations

variable (x y z : (interp n spec sel).MapRel A)

theorem mxRow_iff : MXRow x ↔ (tg x).isRow = true := by
  rw [MXRow, RelFOInterpretation.relMap_mapRel]
  change (if (tg x).isRow then ⊤ else ⊥ : bwOrd.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem mxCol_iff : MXCol x ↔ (tg x).isCol = true := by
  rw [MXCol, RelFOInterpretation.relMap_mapRel]
  change (if (tg x).isCol then ⊤ else ⊥ : bwOrd.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem mxPos_iff : MXPos x ↔ (tg x).isPos = true := by
  rw [MXPos, RelFOInterpretation.relMap_mapRel]
  change (if (tg x).isPos then ⊤ else ⊥ : bwOrd.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem mxSel_iff : MXSel x ↔ ∃ r, tg x = row r ∧ sel r = true := by
  rw [MXSel, RelFOInterpretation.relMap_mapRel]
  change (match tg x with
    | row r => if sel r then ⊤ else ⊥
    | _ => ⊥ : bwOrd.Formula _).Realize _ ↔ _
  cases h : tg x with
  | row r =>
    show (if sel r = true then ⊤ else ⊥ : bwOrd.Formula _).Realize _ ↔ ∃ r', row r = row r' ∧ _
    split_ifs with hs <;> simp [hs]
  | _ => simp

theorem mxLe_iff : MXLe x y ↔
    key (tg x) < key (tg y) ∨ (tg x = tg y ∧ withinP (tg x) (pt x) (pt y)) := by
  rw [MXLe, RelFOInterpretation.relMap_mapRel]
  exact realize_leTF (tg x) (tg y) _

theorem mxNumNeg_iff : MXNumNeg x y ↔ negP spec (tg x) (tg y) := by
  rw [MXNumNeg, RelFOInterpretation.relMap_mapRel]
  exact realize_numNegF (tg x) (tg y) _

theorem mxDenNeg_iff : ¬MXDenNeg x y := by
  rw [MXDenNeg, RelFOInterpretation.relMap_mapRel]
  change ¬(⊥ : bwOrd.Formula _).Realize _
  simp

theorem mxNumBit_iff : MXNumBit x y z ↔ bitP spec (tg x) (tg y) (tg z) (pt y) (pt z) := by
  rw [MXNumBit, RelFOInterpretation.relMap_mapRel]
  exact realize_numBitF (tg x) (tg y) (tg z) _

theorem mxDenBit_iff : MXDenBit x y z ↔
    (tg x).isRow = true ∧ (tg y).isCol = true ∧ tg z = low := by
  rw [MXDenBit, RelFOInterpretation.relMap_mapRel]
  change (denBitF (tg x) (tg y) (tg z)).Realize _ ↔ _
  unfold denBitF
  split_ifs with h <;> simp [h]

theorem dom_pt : domP (tg x) (pt x) := (realize_domF (tg x) x.1.2).mp x.2

theorem ext_iff' : x = y ↔ tg x = tg y ∧ pt x = pt y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨t, w⟩, hw⟩ := x
    obtain ⟨⟨t', w'⟩, hw'⟩ := y
    simp only [tg, pt] at h1 h2
    subst h1
    have : w = w' := funext fun i => by rw [Subsingleton.elim i 0]; exact h2
    subst this
    rfl

end Relations

/-- The element of tag `t` over the point `a`. -/
def mk (t : Tg n) (a : A) (h : domP t a) : (interp n spec sel).MapRel A :=
  ⟨(t, fun _ => a), (realize_domF t _).mpr h⟩

@[simp] theorem tg_mk (t : Tg n) (a : A) (h : domP t a) :
    tg (mk (spec := spec) (sel := sel) t a h) = t := rfl

@[simp] theorem pt_mk (t : Tg n) (a : A) (h : domP t a) :
    pt (mk (spec := spec) (sel := sel) t a h) = a := rfl

theorem eq_mk (x : (interp n spec sel).MapRel A) : x = mk (tg x) (pt x) (dom_pt x) :=
  (ext_iff' _ _).mpr ⟨rfl, rfl⟩

/-- Two elements of the same tag in a tag with a single point are equal. -/
theorem eq_of_bot {x y : (interp n spec sel).MapRel A} (h : tg x = tg y)
    (hx : IsBot (pt x)) (hy : IsBot (pt y)) : x = y :=
  (ext_iff' x y).mpr ⟨h, le_antisymm (hx _) (hy _)⟩

end Cor11
