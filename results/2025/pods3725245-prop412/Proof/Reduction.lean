import Proof.Forward
import Proof.Backward
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The first-order reduction from Vertex Cover to `Res_set(axb|cxd)`

A tagged two-dimensional first-order interpretation: the node `(tag, (u, v))`
is the copy of gadget node `tag` for the edge `(u, v)` (or, for the tags `s`
and `t`, the vertex node of `u = v`).
-/

namespace PropProof

open FirstOrder Language Structure DescriptiveComplexity
open Problem (Letter)

/-- The source vocabulary: marked graphs. -/
abbrev SL : FirstOrder.Language.{0, 0} := FirstOrder.Language.markedGraph

/-- Equality of two coordinates. -/
def eqF {n : ℕ} (a b : Fin n × Fin 2) : SL.Formula (Fin n × Fin 2) :=
  Term.equal (Term.var a) (Term.var b)

/-- Adjacency of two coordinates. -/
def adjF {n : ℕ} (a b : Fin n × Fin 2) : SL.Formula (Fin n × Fin 2) :=
  Relations.formula₂ mgAdj (Term.var a) (Term.var b)

/-- The `i`-th argument is an edge `(u, v)` with `u ≠ v`. -/
def eForm {n : ℕ} (i : Fin n) : SL.Formula (Fin n × Fin 2) :=
  ∼(eqF (i, 0) (i, 1)) ⊓ adjF (i, 0) (i, 1)

/-- A formula guarded by a condition on the tags. -/
def guard {n : ℕ} (c : Prop) [Decidable c] (φ : SL.Formula (Fin n × Fin 2)) :
    SL.Formula (Fin n × Fin 2) :=
  if c then φ else ⊥

theorem realize_guard {M : Type} [SL.Structure M] {n : ℕ} (c : Prop) [Decidable c]
    (φ : SL.Formula (Fin n × Fin 2)) (v : Fin n × Fin 2 → M) :
    (guard c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold guard
  split_ifs with h <;> simp [h]

/-- The defining formula of the facts labeled `l` from a node tagged `t1` to a
node tagged `t2`. -/
def edgeFormula (l : Letter) (t1 t2 : Tag) : SL.Formula (Fin 2 × Fin 2) :=
  guard (t1 = .s ∧ l = .a ∧ t2 = .t) (eqF (0, 0) (0, 1) ⊓ (eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 0))) ⊔
  (guard (t1 = .t ∧ l = .x ∧ t2 = .n1) (eqF (0, 0) (0, 1) ⊓ (eqF (1, 0) (0, 0) ⊓ eForm 1)) ⊔
  (guard (t1 = .t ∧ l = .x ∧ t2 = .n15) (eqF (0, 0) (0, 1) ⊓ (eqF (1, 1) (0, 0) ⊓ eForm 1)) ⊔
   guard (gEdge t1 l t2 = true) (eqF (1, 0) (0, 0) ⊓ (eqF (1, 1) (0, 1) ⊓ eForm 0))))

/-- The defining formula of the marked nodes tagged `tg`. -/
def markFormula (tg : Tag) : SL.Formula (Fin 1 × Fin 2) :=
  guard (tg = .s) (eqF (0, 0) (0, 1) ⊓ Relations.formula₁ mgMarked (Term.var (0, 0))) ⊔
  guard (tg = .n1 ∨ tg = .n2 ∨ tg = .n3 ∨ tg = .n4) (eForm 0)

/-- The interpretation. -/
def interp : FOInterpretation SL Spec.L Tag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .edgeA => fun ts => edgeFormula .a (ts 0) (ts 1)
    | _, .edgeX => fun ts => edgeFormula .x (ts 0) (ts 1)
    | _, .edgeB => fun ts => edgeFormula .b (ts 0) (ts 1)
    | _, .edgeC => fun ts => edgeFormula .c (ts 0) (ts 1)
    | _, .edgeD => fun ts => edgeFormula .d (ts 0) (ts 1)
    | _, .marked => fun ts => markFormula (ts 0)

section

variable {A : Type} [SL.Structure A]

theorem relMap_edge (l : Letter) (p q : interp.Map A) :
    RelMap (Spec.edgeRel l) ![p, q] ↔
      Fct (fun x y : A => MGAdj x y) p.1 p.2 l q.1 q.2 := by
  obtain ⟨t1, p⟩ := p
  obtain ⟨t2, q⟩ := q
  cases l <;> rw [FOInterpretation.relMap_map] <;>
    simp only [interp, Spec.edgeRel, edgeFormula, Formula.realize_sup, realize_guard] <;>
    simp [eqF, adjF, eForm, Fct, E, MGAdj]

theorem relMap_mark (w : interp.Map A) :
    RelMap FirstOrder.Language.rgMarked ![w] ↔
      Mrk (fun x y : A => MGAdj x y) (fun x : A => MGMarked x) w.1 w.2 := by
  obtain ⟨tg, p⟩ := w
  rw [FOInterpretation.relMap_map]
  simp only [interp, markFormula, Formula.realize_sup, realize_guard]
  simp [eqF, adjF, eForm, Mrk, E, MGAdj, MGMarked]

theorem facts_eq :
    Spec.facts (interp.Map A) = Dset (fun x y : A => MGAdj x y) := by
  ext ⟨p, l, q⟩
  exact relMap_edge l p q

theorem marks_eq :
    Spec.marks (interp.Map A) = Mset (fun x y : A => MGAdj x y) (fun x : A => MGMarked x) := by
  ext w
  exact relMap_mark w

end

/-- **Vertex Cover FO-reduces to `Res_set(axb|cxd)`**, through the gadget of
Proposition 4.12. -/
noncomputable def vertexCover_fo_reduction_res :
    VertexCover ≤ᶠᵒ (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag
  dim := 2
  toInterpretation := interp
  correct := fun A _ _ _ => by
    rw [DecisionProblem.min_holds, and_iff_right (Spec.wellFormed_holds _)]
    change HasSmallVertexCover A ↔ Spec.Holds (interp.Map A)
    unfold Spec.Holds HasSmallVertexCover CoverOn
    rw [facts_eq, marks_eq]
    constructor
    · rintro ⟨_, C, hC, hcard⟩
      exact forward _ _ C hC hcard
    · intro h
      exact ⟨inferInstance, backward _ _ h⟩

end PropProof
