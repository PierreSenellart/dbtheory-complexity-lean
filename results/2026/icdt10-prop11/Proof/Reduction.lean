import Spec
import Proof.GallaiRoy
import DescriptiveComplexity.Problems.ThreeColorability

/-!
# 3-colorability reduces to 2-Orientability

A first-order interpretation (two tags, dimension 2) maps a graph `V` (a
`Language.graph`-structure) to an incidence structure:

* the node elements are the `(nd, (x, x))`;
* the edge elements are the `(ed, (x, y))` with `adj x y`;
* `(ed, (x, y))` is incident to `(nd, (x, x))` and to `(nd, (y, y))`.

A self-loop yields an edge element with a single endpoint, so the image is not
well-formed, just as a graph with a self-loop is not 3-colorable. Otherwise the
image is well-formed and its graph is the symmetric closure of `V`, which is
2-orientable iff `V` is 3-colorable (Gallai–Roy–Vitaver for three colors).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tags: node copies and edge copies. -/
inductive RTag : Type
  | nd : RTag
  | ed : RTag
  deriving DecidableEq, Nonempty

instance : Finite RTag :=
  Finite.of_injective (fun t : RTag => match t with | .nd => false | .ed => true)
    (by intro a b; cases a <;> cases b <;> simp)

/-- The variable standing for the `j`-th coordinate of the `i`-th argument. -/
abbrev v {n : ℕ} (i : Fin n) (j : Fin 2) : Language.graph.Term (Fin n × Fin 2) :=
  Term.var (i, j)

/-- The defining formula of `node`. -/
noncomputable def nodeF : RTag → Language.graph.Formula (Fin 1 × Fin 2)
  | .nd => Term.equal (v 0 0) (v 0 1)
  | .ed => ⊥

/-- The defining formula of `edge`. -/
noncomputable def edgeF : RTag → Language.graph.Formula (Fin 1 × Fin 2)
  | .nd => ⊥
  | .ed => Relations.formula₂ adj (v 0 0) (v 0 1)

/-- The defining formula of `inc`. -/
noncomputable def incF : RTag → RTag → Language.graph.Formula (Fin 2 × Fin 2)
  | .ed, .nd => Relations.formula₂ adj (v 0 0) (v 0 1) ⊓ Term.equal (v 1 0) (v 1 1) ⊓
      (Term.equal (v 1 0) (v 0 0) ⊔ Term.equal (v 1 0) (v 0 1))
  | _, _ => ⊥

/-- The interpretation of incidence structures in graphs. -/
noncomputable def interp : FOInterpretation Language.graph L RTag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .node => fun t => nodeF (t 0)
    | _, .edge => fun t => edgeF (t 0)
    | _, .inc => fun t => incF (t 0) (t 1)

section Characterizations

variable {V : Type} [Language.graph.Structure V]

theorem isNode_iff (t : RTag) (w : Fin 2 → V) :
    IsNode (A := interp.Map V) (t, w) ↔ t = .nd ∧ w 0 = w 1 := by
  change RelMap (M := interp.Map V) igNode ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, nodeF]

theorem isEdge_iff (t : RTag) (w : Fin 2 → V) :
    IsEdge (A := interp.Map V) (t, w) ↔ t = .ed ∧ RelMap adj ![w 0, w 1] := by
  change RelMap (M := interp.Map V) igEdge ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, edgeF, Formula.realize_rel₂]

theorem inc_iff (t t' : RTag) (w w' : Fin 2 → V) :
    Inc (A := interp.Map V) (t, w) (t', w') ↔
      t = .ed ∧ t' = .nd ∧ RelMap adj ![w 0, w 1] ∧ w' 0 = w' 1 ∧
        (w' 0 = w 0 ∨ w' 0 = w 1) := by
  change RelMap (M := interp.Map V) igInc ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [interp, incF, Formula.realize_rel₂, and_assoc]

/-- Adjacency in the input graph. -/
def GAdj (x y : V) : Prop := RelMap (M := V) adj ![x, y]

/-- The symmetric, irreflexive closure of the input adjacency. -/
def SAdj (x y : V) : Prop := x ≠ y ∧ (GAdj x y ∨ GAdj y x)

/-- The node element of `x`. -/
def nodeOf (x : V) : interp.Map V := (RTag.nd, fun _ => x)

omit [Language.graph.Structure V] in
theorem eq_const_of (w : Fin 2 → V) (h : w 0 = w 1) : w = fun _ => w 0 := by
  funext i
  fin_cases i
  · rfl
  · exact h.symm

theorem eq_nodeOf_of_isNode (p : interp.Map V) (h : IsNode p) : p = nodeOf (p.2 0) := by
  obtain ⟨t, w⟩ := p
  obtain ⟨rfl, hw⟩ := (isNode_iff t w).mp h
  exact Prod.ext rfl (eq_const_of w hw)

theorem isNode_nodeOf (x : V) : IsNode (nodeOf x) :=
  (isNode_iff _ _).mpr ⟨rfl, rfl⟩

omit [Language.graph.Structure V] in
theorem nodeOf_injective : Function.Injective (nodeOf (V := V)) := by
  intro x y h
  have := congrArg (fun p : interp.Map V => p.2 0) h
  simpa [nodeOf] using this

/-- Without self-loops, the image is well-formed. -/
theorem wf_of_noLoop (h : ∀ x : V, ¬ GAdj x x) : WF (interp.Map V) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, w⟩ ⟨h1, h2⟩
    rw [isNode_iff] at h1
    rw [isEdge_iff] at h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ hi
    obtain ⟨rfl, rfl, ha, he, -⟩ := (inc_iff t t' w w').mp hi
    exact ⟨(isEdge_iff _ _).mpr ⟨rfl, ha⟩, (isNode_iff _ _).mpr ⟨rfl, he⟩⟩
  · rintro ⟨t, w⟩ he
    obtain ⟨rfl, ha⟩ := (isEdge_iff t w).mp he
    have hne : w 0 ≠ w 1 := by
      intro heq
      apply h (w 0)
      have : RelMap (M := V) adj ![w 0, w 1] := ha
      rw [← heq] at this
      exact this
    refine ⟨nodeOf (w 0), nodeOf (w 1), fun e => hne (nodeOf_injective e), ?_, ?_, ?_⟩
    · exact (inc_iff _ _ _ _).mpr ⟨rfl, rfl, ha, rfl, Or.inl rfl⟩
    · exact (inc_iff _ _ _ _).mpr ⟨rfl, rfl, ha, rfl, Or.inr rfl⟩
    · rintro ⟨t', w'⟩ hi
      obtain ⟨-, rfl, -, he', h01⟩ := (inc_iff _ t' w w').mp hi
      have hw' := eq_const_of w' he'
      rcases h01 with h0 | h1
      · left
        exact Prod.ext rfl (by rw [hw', h0]; rfl)
      · right
        exact Prod.ext rfl (by rw [hw', h1]; rfl)

/-- A self-loop makes the image ill-formed. -/
theorem not_wf_of_loop (x : V) (hx : GAdj x x) : ¬ WF (interp.Map V) := by
  rintro ⟨-, -, h3⟩
  have he : IsEdge (A := interp.Map V) (RTag.ed, fun _ => x) :=
    (isEdge_iff _ _).mpr ⟨rfl, hx⟩
  obtain ⟨⟨t, w⟩, ⟨t', w'⟩, hne, hy, hz, -⟩ := h3 _ he
  obtain ⟨-, rfl, -, hw, h0⟩ := (inc_iff _ _ _ _).mp hy
  obtain ⟨-, rfl, -, hw', h0'⟩ := (inc_iff _ _ _ _).mp hz
  apply hne
  refine Prod.ext rfl ?_
  rw [eq_const_of w hw, eq_const_of w' hw']
  have e1 : w 0 = x := by rcases h0 with h | h <;> exact h
  have e2 : w' 0 = x := by rcases h0' with h | h <;> exact h
  rw [e1, e2]

/-- The nodes of the image are the vertices of the input. -/
noncomputable def nodeEquiv : V ≃ Node (interp.Map V) where
  toFun x := ⟨nodeOf x, isNode_nodeOf x⟩
  invFun p := p.1.2 0
  left_inv _ := rfl
  right_inv p := Subtype.ext (eq_nodeOf_of_isNode p.1 p.2).symm

theorem sAdj_iff (x y : V) : SAdj x y ↔ NAdj (nodeEquiv x) (nodeEquiv y) := by
  change _ ↔ nodeOf x ≠ nodeOf y ∧ ∃ e : interp.Map V, IsEdge e ∧ Inc e (nodeOf x) ∧
    Inc e (nodeOf y)
  rw [nodeOf_injective.ne_iff]
  refine and_congr_right fun hxy => ?_
  constructor
  · rintro (h | h)
    · refine ⟨(RTag.ed, ![x, y]), (isEdge_iff _ _).mpr ⟨rfl, h⟩,
        (inc_iff _ _ _ _).mpr ⟨rfl, rfl, h, rfl, Or.inl rfl⟩,
        (inc_iff _ _ _ _).mpr ⟨rfl, rfl, h, rfl, Or.inr rfl⟩⟩
    · refine ⟨(RTag.ed, ![y, x]), (isEdge_iff _ _).mpr ⟨rfl, h⟩,
        (inc_iff _ _ _ _).mpr ⟨rfl, rfl, h, rfl, Or.inr rfl⟩,
        (inc_iff _ _ _ _).mpr ⟨rfl, rfl, h, rfl, Or.inl rfl⟩⟩
  · rintro ⟨⟨t, w⟩, -, hx, hy⟩
    obtain ⟨-, -, ha, -, hx'⟩ := (inc_iff _ _ _ _).mp hx
    obtain ⟨-, -, -, -, hy'⟩ := (inc_iff _ _ _ _).mp hy
    change x = w 0 ∨ x = w 1 at hx'
    change y = w 0 ∨ y = w 1 at hy'
    have ha' : GAdj (w 0) (w 1) := ha
    rcases hx' with rfl | rfl <;> rcases hy' with h | h
    · exact absurd h.symm hxy
    · subst h; exact Or.inl ha'
    · subst h; exact Or.inr ha'
    · exact absurd h.symm hxy

end Characterizations

/-- Correctness: a finite graph is 3-colorable iff its image is a well-formed,
2-orientable incidence structure. -/
theorem threeColorable_iff (V : Type) [Language.graph.Structure V] [Finite V] :
    ThreeColorable V ↔ (wellFormed ⊓ problem) (interp.Map V) := by
  change _ ↔ (interp.Map V ⊨ wfSentence) ∧ HasTwoOrientation (interp.Map V)
  rw [realize_wfSentence, HasTwoOrientation,
    ← twoOrientable_congr nodeEquiv (sAdj_iff (V := V))]
  by_cases hl : ∃ x : V, GAdj x x
  · obtain ⟨x, hx⟩ := hl
    refine ⟨fun ⟨c, hc⟩ => absurd rfl (hc x x hx), fun h => absurd h.1 (not_wf_of_loop x hx)⟩
  · push Not at hl
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨wf_of_noLoop hl, twoOrientable_of_coloring SAdj c fun x y ⟨_, h⟩ => by
        rcases h with h | h
        · exact hc x y h
        · exact (hc y x h).symm⟩
    · rintro ⟨-, h⟩
      obtain ⟨c, hc⟩ := coloring_of_twoOrientable SAdj (fun x hx => hx.1 rfl)
        (fun x y ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩) h
      refine ⟨c, fun x y hxy => ?_⟩
      have hne : x ≠ y := by
        rintro rfl
        exact hl x hxy
      exact hc x y ⟨hne, Or.inl hxy⟩

/-- **3-colorability FO-reduces to 2-Orientability** (on well-formed incidence
structures). -/
noncomputable def threeCol_fo_reduction_twoOrientability :
    ThreeCol ≤ᶠᵒ (wellFormed ⊓ problem) where
  Tag := RTag
  dim := 2
  toInterpretation := interp
  correct A _ _ _ := threeColorable_iff A

end Proof
