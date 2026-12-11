import Spec
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The first-order interpretation of the gadget encoding

Following the proof of Proposition 7.6 (and Proposition 4.11 of the paper), we reduce
from Vertex Cover. Every arc `(u, v)` (with `u ≠ v` and `adj u v`) of the input graph is
replaced by a copy of the gadget of Figure 13 (full version):

    s_u →ᵃ t_u →ᵇ 1 →ᶜ 2 →ᵃ 3 →ᵇ 4 →ᶜ 5,    s_v →ᵃ t_v →ᵇ 4

where `s_u →ᵃ t_u` is the endpoint fact of `u`, shared by all gadgets. The budget is the
number of marked vertices plus three per arc.

Elements of the output are tagged pairs `(tag, (x₀, x₁))`.
-/

open FirstOrder FirstOrder.Language Structure DescriptiveComplexity

open Problem (Letter)

namespace Res

/-- Tags of the output elements. -/
inductive Tg : Type
  | s | t | n1 | n2 | n3 | n4 | n5 | km | b0 | b1 | b2
  deriving DecidableEq

instance : Fintype Tg :=
  ⟨{.s, .t, .n1, .n2, .n3, .n4, .n5, .km, .b0, .b1, .b2}, fun x => by cases x <;> decide⟩

instance : Nonempty Tg := ⟨Tg.s⟩

/-- The seven kinds of facts of the encoding. -/
inductive Kind : Type
  | fa | p1 | p2 | p3 | p4 | p5 | p6
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.fa, .p1, .p2, .p3, .p4, .p5, .p6}, fun x => by cases x <;> decide⟩

/-- Label of a fact kind. -/
def Kind.lab : Kind → Letter
  | .fa => .a | .p1 => .b | .p2 => .c | .p3 => .a | .p4 => .b | .p5 => .c | .p6 => .b

/-- Tag of the tail of a fact kind. -/
def Kind.tl : Kind → Tg
  | .fa => .s | .p1 => .t | .p2 => .n1 | .p3 => .n2 | .p4 => .n3 | .p5 => .n4 | .p6 => .t

/-- Tag of the head of a fact kind. -/
def Kind.hd : Kind → Tg
  | .fa => .t | .p1 => .n1 | .p2 => .n2 | .p3 => .n3 | .p4 => .n4 | .p5 => .n5 | .p6 => .n4

/-- Variables of the defining formulas: `(i, j)` is coordinate `j` of argument `i`. -/
abbrev V : Type := Fin 2 × Fin 2

/-- Equality of two coordinates. -/
noncomputable def eqF {α : Type} (p q : α) : Language.markedGraph.Formula α :=
  (Term.var p).equal (Term.var q)

/-- Adjacency of two coordinates. -/
noncomputable def adjF {α : Type} (p q : α) : Language.markedGraph.Formula α :=
  Relations.formula₂ mgAdj (Term.var p) (Term.var q)

/-- Mark of a coordinate. -/
noncomputable def markF {α : Type} (p : α) : Language.markedGraph.Formula α :=
  Relations.formula₁ mgMarked (Term.var p)

/-- Argument `i` is an arc. -/
noncomputable def arcF {n : ℕ} (i : Fin n) : Language.markedGraph.Formula (Fin n × Fin 2) :=
  ∼(eqF (i, 0) (i, 1)) ⊓ adjF (i, 0) (i, 1)

/-- The tuple condition of each kind of fact. -/
noncomputable def kindF : Kind → Language.markedGraph.Formula V
  | .fa => eqF (0, 0) (0, 1) ⊓ eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 0)
  | .p1 => eqF (0, 0) (0, 1) ⊓ arcF 1 ⊓ eqF (0, 0) (1, 0)
  | .p6 => eqF (0, 0) (0, 1) ⊓ arcF 1 ⊓ eqF (0, 0) (1, 1)
  | _ => arcF 0 ⊓ eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 1)

/-- The defining formula of the edges labeled `ℓ` between tags `t₁` and `t₂`. -/
noncomputable def edgeF (ℓ : Letter) (t₁ t₂ : Tg) : Language.markedGraph.Formula V :=
  Formula.iSup fun k : Kind => if k.lab = ℓ ∧ k.tl = t₁ ∧ k.hd = t₂ then kindF k else ⊥

/-- The defining formula of the budget tokens of tag `t`. -/
noncomputable def budF : Tg → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .km => eqF (0, 0) (0, 1) ⊓ markF (0, 0)
  | .b0 => arcF 0
  | .b1 => arcF 0
  | .b2 => arcF 0
  | _ => ⊥

/-- The interpretation. -/
noncomputable def interp : FOInterpretation Language.markedGraph Spec.L Tg 2 where
  relFormula {n} R :=
    match n, R with
    | _, Spec.Rel.edgeA => fun t => edgeF .a (t 0) (t 1)
    | _, Spec.Rel.edgeB => fun t => edgeF .b (t 0) (t 1)
    | _, Spec.Rel.edgeC => fun t => edgeF .c (t 0) (t 1)
    | _, Spec.Rel.budget => fun t => budF (t 0)

section Sem

variable {A : Type} [Language.markedGraph.Structure A]

/-- An arc of the input graph. -/
def Arc (u v : A) : Prop := u ≠ v ∧ MGAdj u v

/-- The semantic tuple condition of each kind of fact. -/
def kindP : Kind → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .fa, w, w' => w 0 = w 1 ∧ w' 0 = w 0 ∧ w' 1 = w 0
  | .p1, w, w' => w 0 = w 1 ∧ Arc (w' 0) (w' 1) ∧ w 0 = w' 0
  | .p6, w, w' => w 0 = w 1 ∧ Arc (w' 0) (w' 1) ∧ w 0 = w' 1
  | _, w, w' => Arc (w 0) (w 1) ∧ w' 0 = w 0 ∧ w' 1 = w 1

/-- The semantic condition of the budget tokens. -/
def budP : Tg → (Fin 2 → A) → Prop
  | .km, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .b0, w => Arc (w 0) (w 1)
  | .b1, w => Arc (w 0) (w 1)
  | .b2, w => Arc (w 0) (w 1)
  | _, _ => False

theorem realize_kindF (k : Kind) (v : V → A) :
    (kindF k).Realize v ↔ kindP k (fun j => v (0, j)) (fun j => v (1, j)) := by
  cases k <;>
    simp [kindF, kindP, eqF, adjF, arcF, Arc, Formula.realize_rel₂, MGAdj,
      Formula.realize_inf, Formula.realize_not, Formula.realize_equal] <;> tauto

theorem realize_edgeF (ℓ : Letter) (t₁ t₂ : Tg) (v : V → A) :
    (edgeF ℓ t₁ t₂).Realize v ↔ ∃ k : Kind, k.lab = ℓ ∧ k.tl = t₁ ∧ k.hd = t₂ ∧
      kindP k (fun j => v (0, j)) (fun j => v (1, j)) := by
  unfold edgeF Formula.iSup
  rw [Formula.Realize, BoundedFormula.realize_iSup]
  refine exists_congr fun k => ?_
  split_ifs with h
  · rw [← Formula.Realize, realize_kindF]
    tauto
  · simp only [BoundedFormula.realize_bot, false_iff]
    tauto

theorem realize_budF (tg : Tg) (v : Fin 1 × Fin 2 → A) :
    (budF tg).Realize v ↔ budP tg (fun j => v (0, j)) := by
  cases tg <;>
    simp [budF, budP, eqF, adjF, arcF, markF, Arc, Formula.realize_rel₂, Formula.realize_rel₁,
      MGAdj, MGMarked, Formula.realize_inf, Formula.realize_not, Formula.realize_equal]

/-- The output structure. -/
abbrev M (A : Type) : Type := interp.Map A

theorem relMap_edge (ℓ : Letter) (x y : M A) :
    RelMap (Spec.edgeRel ℓ) ![x, y] ↔
      ∃ k : Kind, k.lab = ℓ ∧ k.tl = x.1 ∧ k.hd = y.1 ∧ kindP k x.2 y.2 := by
  cases ℓ <;>
  · rw [FOInterpretation.relMap_map]
    exact realize_edgeF _ _ _ _

theorem relMap_budget (x : M A) :
    RelMap Spec.budgetRel ![x] ↔ budP x.1 x.2 := by
  rw [FOInterpretation.relMap_map]
  exact realize_budF _ _

end Sem

end Res
