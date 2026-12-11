import Spec
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The first-order interpretation of VERTEX COVER into LearningTreeTransformations

The input is a finite, linearly ordered marked graph `A` (vertices `A`, edges `Adj`, the marked
set gives the bound `k`). The output is the encoding (`Spec.L`) of the instance with

* one example pair `(S x y, T x y)` per ordered pair `(x, y)` with `Adj x y` and `x ≠ y`
  (see `Prop5.S`, `Prop5.T`; the vertices are numbered along the order);
* one trivial example pair `(leaf, leaf)` (so that the output is never empty);
* `k` budget elements, one per marked vertex.

Elements are tagged triples `(tag, (x, y, w))`:

* `dS`, `dT`: the trivial pair (triples `(min, min, min)`);
* `bud`: a budget element `(m, m, m)` for a marked `m`;
* `sp`: the spine node number `w` of `S x y`;
* `sl`: the tooth number `w` of `S x y`, a leaf when `w ∉ {x, y}`;
* `cs0`, `cl0`: the spine node and tooth number `w` of the copy of `T x y` at the tooth `x` of
  `S x y`; `cs1`, `cl1` the same at the tooth `y`; `cs2`, `cl2` the same in the target `T x y`.
-/

namespace Prop5

open FirstOrder Language Structure DescriptiveComplexity Problem OTree Spec

/-! ## The rank of a vertex -/

section Rank

variable {A : Type} [LinearOrder A]

/-- The rank of an element of a finite linear order: the number of smaller elements. -/
noncomputable def rk (z : A) : ℕ := {y : A | y < z}.ncard

variable [Finite A]

theorem rk_lt_rk {x y : A} (h : x < y) : rk x < rk y :=
  Set.ncard_lt_ncard ⟨fun _ hz => lt_trans hz h, fun hsup => lt_irrefl x (hsup h)⟩
    (Set.toFinite _)

theorem rk_lt_iff {x y : A} : rk x < rk y ↔ x < y := by
  refine ⟨fun h => ?_, rk_lt_rk⟩
  by_contra hxy
  rcases eq_or_lt_of_le (not_lt.mp hxy) with heq | hlt
  · rw [heq] at h; exact lt_irrefl _ h
  · exact absurd (rk_lt_rk hlt) (by omega)

theorem rk_inj {x y : A} : rk x = rk y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd (rk_lt_rk hlt) (by omega)
  · exact heq
  · exact absurd (rk_lt_rk hgt) (by omega)

theorem rk_lt_card (x : A) : rk x < Nat.card A := by
  have hsub : {y : A | y < x} ⊆ {x}ᶜ := fun _ hy => ne_of_lt hy
  have hle : rk x ≤ Nat.card A - 1 := by
    rw [rk]
    calc {y : A | y < x}.ncard ≤ ({x}ᶜ : Set A).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card A - 1 := by rw [Set.ncard_compl, Set.ncard_singleton]
  have hpos : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨⟨x⟩, ‹Finite A›⟩
  omega

theorem exists_rk_eq {m : ℕ} (h : m < Nat.card A) : ∃ x : A, rk x = m := by
  classical
  let := Fintype.ofFinite A
  have hcard : Fintype.card A = Fintype.card (Fin (Nat.card A)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective
      (fun x : A => (⟨rk x, rk_lt_card x⟩ : Fin (Nat.card A))) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y hxy => rk_inj.mp (congrArg Fin.val hxy), hcard⟩
  obtain ⟨x, hx⟩ := hbij.2 ⟨m, h⟩
  exact ⟨x, congrArg Fin.val hx⟩

theorem isMin_iff_rk {x : A} : (∀ a : A, x ≤ a) ↔ rk x = 0 := by
  constructor
  · intro h
    rw [rk]
    have : {y : A | y < x} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h y
    simp [this]
  · intro h a
    by_contra hlt
    have := rk_lt_rk (lt_of_not_ge hlt)
    omega

theorem succ_iff_rk {x y : A} : (x < y ∧ ∀ a : A, ¬(x < a ∧ a < y)) ↔ rk y = rk x + 1 := by
  constructor
  · rintro ⟨hxy, hnb⟩
    have h1 := rk_lt_rk hxy
    by_contra hne
    obtain ⟨a, ha⟩ := exists_rk_eq (A := A) (m := rk x + 1) (by have := rk_lt_card y; omega)
    exact hnb a ⟨rk_lt_iff.mp (by omega), rk_lt_iff.mp (by omega)⟩
  · intro h
    refine ⟨rk_lt_iff.mp (by omega), fun a ⟨h1, h2⟩ => ?_⟩
    have := rk_lt_rk h1
    have := rk_lt_rk h2
    omega

end Rank

/-! ## Tags, formulas and the interpretation -/

/-- The source vocabulary: ordered marked graphs. -/
abbrev VL : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol of the source vocabulary. -/
abbrev vAdj : VL.Relations 2 := Sum.inl mgAdj

/-- The mark symbol of the source vocabulary. -/
abbrev vMarked : VL.Relations 1 := Sum.inl mgMarked

/-- The tags of the output elements. -/
inductive Tg
  | dS | dT | bud | sp | sl | cs0 | cs1 | cs2 | cl0 | cl1 | cl2
  deriving DecidableEq

instance : Fintype Tg :=
  ⟨{.dS, .dT, .bud, .sp, .sl, .cs0, .cs1, .cs2, .cl0, .cl1, .cl2}, fun t => by
    cases t <;> decide⟩

instance : Nonempty Tg := ⟨.dS⟩

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
noncomputable def eqF (a b : α) : VL.Formula α := Term.equal (Term.var a) (Term.var b)

/-- `(a, b)` is an edge: `Adj a b` and `a ≠ b`. -/
noncomputable def edgeF (a b : α) : VL.Formula α :=
  Relations.formula₂ vAdj (Term.var a) (Term.var b) ⊓ ∼(eqF a b)

end Formulas

/-- The two arguments have the same first two coordinates. -/
noncomputable def eq2F : VL.Formula (Fin 2 × Fin 3) := eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)

/-- The two arguments have the same coordinates. -/
noncomputable def eq3F : VL.Formula (Fin 2 × Fin 3) := eq2F ⊓ eqF (0, 2) (1, 2)

/-- The domain formulas. -/
noncomputable def domF : Tg → VL.Formula (Fin 3)
  | .dS => minF 0 ⊓ eqF 1 0 ⊓ eqF 2 0
  | .dT => minF 0 ⊓ eqF 1 0 ⊓ eqF 2 0
  | .bud => Relations.formula₁ vMarked (Term.var 0) ⊓ eqF 1 0 ⊓ eqF 2 0
  | .sl => edgeF 0 1 ⊓ ∼(eqF 2 0) ⊓ ∼(eqF 2 1)
  | _ => edgeF 0 1

/-- The label formulas. -/
noncomputable def labF : Tg → VL.Formula (Fin 1 × Fin 3)
  | .cs0 | .cs1 | .cs2 => ⊤
  | .cl0 | .cl1 | .cl2 => eqF (0, 2) (0, 0) ⊔ eqF (0, 2) (0, 1)
  | _ => ⊥

/-- The budget formulas. -/
noncomputable def budF : Tg → VL.Formula (Fin 1 × Fin 3)
  | .bud => ⊤
  | _ => ⊥

/-- The first-child formulas. -/
noncomputable def fcF : Tg → Tg → VL.Formula (Fin 2 × Fin 3)
  | .sp, .sl => eq3F
  | .sp, .cs0 => eq2F ⊓ eqF (0, 2) (0, 0) ⊓ minF (1, 2)
  | .sp, .cs1 => eq2F ⊓ eqF (0, 2) (0, 1) ⊓ minF (1, 2)
  | .cs0, .cl0 | .cs1, .cl1 | .cs2, .cl2 => eq3F
  | _, _ => ⊥

/-- The next-sibling formulas. -/
noncomputable def nsF : Tg → Tg → VL.Formula (Fin 2 × Fin 3)
  | .sl, .sp => eq2F ⊓ succF (0, 2) (1, 2)
  | .cs0, .sp => eq2F ⊓ minF (0, 2) ⊓ succF (0, 0) (1, 2)
  | .cs1, .sp => eq2F ⊓ minF (0, 2) ⊓ succF (0, 1) (1, 2)
  | .cl0, .cs0 | .cl1, .cs1 | .cl2, .cs2 => eq2F ⊓ succF (0, 2) (1, 2)
  | _, _ => ⊥

/-- The pair formulas. -/
noncomputable def pairF : Tg → Tg → VL.Formula (Fin 2 × Fin 3)
  | .dS, .dT => ⊤
  | .sp, .cs2 => eq2F ⊓ minF (0, 2) ⊓ minF (1, 2)
  | _, _ => ⊥

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation VL L Tg 3 where
  toFOInterpretation :=
    { relFormula := fun {n} R =>
        match n, R with
        | _, .lab => fun t => labF (t 0)
        | _, .bud => fun t => budF (t 0)
        | _, .fc => fun t => fcF (t 0) (t 1)
        | _, .ns => fun t => nsF (t 0) (t 1)
        | _, .pair => fun t => pairF (t 0) (t 1) }
  domFormula := domF

/-! ## The interpreted structure, on raw tagged triples -/

section Raw

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The edges of the input graph (distinct endpoints, compared through their ranks). -/
def Edge (a b : A) : Prop := MGAdj a b ∧ rk a ≠ rk b

/-- The domain, on raw tagged triples, with vertices compared through their ranks. -/
def DomRaw : Tg → (Fin 3 → A) → Prop
  | .dS, w | .dT, w => rk (w 0) = 0 ∧ rk (w 1) = 0 ∧ rk (w 2) = 0
  | .bud, w => MGMarked (w 0) ∧ rk (w 1) = rk (w 0) ∧ rk (w 2) = rk (w 0)
  | .sl, w => Edge (w 0) (w 1) ∧ rk (w 2) ≠ rk (w 0) ∧ rk (w 2) ≠ rk (w 1)
  | _, w => Edge (w 0) (w 1)

/-- Labels, on raw tagged triples. -/
def LabRaw : Tg → (Fin 3 → A) → Prop
  | .cs0, _ | .cs1, _ | .cs2, _ => True
  | .cl0, w | .cl1, w | .cl2, w => rk (w 2) = rk (w 0) ∨ rk (w 2) = rk (w 1)
  | _, _ => False

/-- Same first two coordinates. -/
def Eq2 (w w' : Fin 3 → A) : Prop := rk (w 0) = rk (w' 0) ∧ rk (w 1) = rk (w' 1)

/-- First children, on raw tagged triples. -/
def FCRaw : Tg → (Fin 3 → A) → Tg → (Fin 3 → A) → Prop
  | .sp, w, .sl, w' => Eq2 w w' ∧ rk (w 2) = rk (w' 2)
  | .sp, w, .cs0, w' => Eq2 w w' ∧ rk (w 2) = rk (w 0) ∧ rk (w' 2) = 0
  | .sp, w, .cs1, w' => Eq2 w w' ∧ rk (w 2) = rk (w 1) ∧ rk (w' 2) = 0
  | .cs0, w, .cl0, w' | .cs1, w, .cl1, w' | .cs2, w, .cl2, w' =>
      Eq2 w w' ∧ rk (w 2) = rk (w' 2)
  | _, _, _, _ => False

/-- Next siblings, on raw tagged triples. -/
def NSRaw : Tg → (Fin 3 → A) → Tg → (Fin 3 → A) → Prop
  | .sl, w, .sp, w' => Eq2 w w' ∧ rk (w' 2) = rk (w 2) + 1
  | .cs0, w, .sp, w' => Eq2 w w' ∧ rk (w 2) = 0 ∧ rk (w' 2) = rk (w 0) + 1
  | .cs1, w, .sp, w' => Eq2 w w' ∧ rk (w 2) = 0 ∧ rk (w' 2) = rk (w 1) + 1
  | .cl0, w, .cs0, w' | .cl1, w, .cs1, w' | .cl2, w, .cs2, w' =>
      Eq2 w w' ∧ rk (w' 2) = rk (w 2) + 1
  | _, _, _, _ => False

/-- Pairs, on raw tagged triples. -/
def PairRaw : Tg → (Fin 3 → A) → Tg → (Fin 3 → A) → Prop
  | .dS, _, .dT, _ => True
  | .sp, w, .cs2, w' => Eq2 w w' ∧ rk (w 2) = 0 ∧ rk (w' 2) = 0
  | _, _, _, _ => False

variable [Finite A]

theorem realize_eqF {α : Type} (v : α → A) (a b : α) : (eqF a b).Realize v ↔ rk (v a) = rk (v b) := by
  rw [eqF, Formula.realize_equal, rk_inj]
  rfl

theorem realize_edgeF {α : Type} (v : α → A) (a b : α) :
    (edgeF a b).Realize v ↔ Edge (v a) (v b) := by
  rw [edgeF, Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂, realize_eqF]
  rfl

theorem realize_minF' {α : Type} (v : α → A) (a : α) :
    (minF (L := Language.markedGraph) a).Realize v ↔ rk (v a) = 0 := by
  rw [realize_minF, isMin_iff_rk]

theorem realize_succF' {α : Type} (v : α → A) (a b : α) :
    (succF (L := Language.markedGraph) a b).Realize v ↔ rk (v b) = rk (v a) + 1 := by
  rw [realize_succF, succ_iff_rk]

theorem realize_eq2F (v : Fin 2 × Fin 3 → A) :
    eq2F.Realize v ↔ rk (v (0, 0)) = rk (v (1, 0)) ∧ rk (v (0, 1)) = rk (v (1, 1)) := by
  rw [eq2F, Formula.realize_inf, realize_eqF, realize_eqF]

theorem realize_eq3F (v : Fin 2 × Fin 3 → A) :
    eq3F.Realize v ↔ (rk (v (0, 0)) = rk (v (1, 0)) ∧ rk (v (0, 1)) = rk (v (1, 1))) ∧
      rk (v (0, 2)) = rk (v (1, 2)) := by
  rw [eq3F, Formula.realize_inf, realize_eq2F, realize_eqF]

theorem dom_iff (t : Tg) (w : Fin 3 → A) : (interp.domFormula t).Realize w ↔ DomRaw t w := by
  change (domF t).Realize w ↔ _
  cases t <;>
    simp only [domF, DomRaw, Formula.realize_inf, Formula.realize_not, realize_eqF,
      realize_edgeF, realize_minF', Formula.realize_rel₁, Term.realize_var, DescriptiveComplexity.relMap_sumInl,
      MGMarked, and_assoc, ne_eq] <;>
    first | rfl | (constructor <;> intro h <;> omega)

/-- The output structure. -/
abbrev OB (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] : Type := interp.MapRel A

theorem lab_iff (p : OB A) : Lab p ↔ LabRaw p.1.1 p.1.2 := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  change RelMap (M := OB A) ltLab ![⟨(t, w), hp⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, labF, LabRaw, Formula.realize_sup, realize_eqF]

omit [Finite A] in
theorem bud_iff (p : OB A) : Bud p ↔ p.1.1 = .bud := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  change RelMap (M := OB A) ltBud ![⟨(t, w), hp⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, budF]

theorem fc_iff (p q : OB A) : FC p q ↔ FCRaw p.1.1 p.1.2 q.1.1 q.1.2 := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  obtain ⟨⟨t', w'⟩, hq⟩ := q
  change RelMap (M := OB A) ltFc ![⟨(t, w), hp⟩, ⟨(t', w'), hq⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;>
    simp [interp, fcF, FCRaw, Eq2, realize_eq3F, realize_eq2F, realize_eqF, realize_minF',
      and_assoc, -realize_minF]

theorem ns_iff (p q : OB A) : NS p q ↔ NSRaw p.1.1 p.1.2 q.1.1 q.1.2 := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  obtain ⟨⟨t', w'⟩, hq⟩ := q
  change RelMap (M := OB A) ltNs ![⟨(t, w), hp⟩, ⟨(t', w'), hq⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;>
    simp [interp, nsF, NSRaw, Eq2, realize_eq2F, realize_minF', realize_succF', and_assoc,
      -realize_minF, -realize_succF]

theorem pair_iff (p q : OB A) : Pair p q ↔ PairRaw p.1.1 p.1.2 q.1.1 q.1.2 := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  obtain ⟨⟨t', w'⟩, hq⟩ := q
  change RelMap (M := OB A) ltPair ![⟨(t, w), hp⟩, ⟨(t', w'), hq⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;>
    simp [interp, pairF, PairRaw, Eq2, realize_eq2F, realize_minF', and_assoc, -realize_minF]

theorem dom (p : OB A) : DomRaw p.1.1 p.1.2 := (dom_iff _ _).mp p.2

theorem ob_ext {p q : OB A} (ht : p.1.1 = q.1.1) (h0 : rk (p.1.2 0) = rk (q.1.2 0))
    (h1 : rk (p.1.2 1) = rk (q.1.2 1)) (h2 : rk (p.1.2 2) = rk (q.1.2 2)) : p = q := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  obtain ⟨⟨t', w'⟩, hq⟩ := q
  simp only at ht h0 h1 h2
  subst ht
  rw [rk_inj] at h0 h1 h2
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Raw

end Prop5
