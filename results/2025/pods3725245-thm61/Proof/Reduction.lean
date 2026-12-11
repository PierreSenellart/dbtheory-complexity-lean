import Proof.Xi
import DescriptiveComplexity.Hierarchy

/-!
# The first-order reduction from Vertex Cover

Given a gadget for the language of a parameter `q`, the encoding `Ξ` of a graph (Definition 4.5
of the paper, see `Proof.Xi`) is defined by a 2-dimensional first-order interpretation of the
vocabulary of `RES_set(L)` in marked graphs. The threshold of the image is the number of marked
vertices plus `c` per (oriented) edge of the graph.
-/

namespace Res

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {q : Param} (G : Gadget q.alphabet q.lang)

namespace Gadget

/-- The tags of the interpretation. -/
abbrev Tag : Type := GTag {n // n ∈ G.nodes} G.c

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (x y : α) : Language.markedGraph.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Adjacency of two variables. -/
def adjF (x y : α) : Language.markedGraph.Formula α :=
  Relations.formula₂ mgAdj (Term.var x) (Term.var y)

/-- A variable is marked. -/
def markF (x : α) : Language.markedGraph.Formula α :=
  Relations.formula₁ mgMarked (Term.var x)

/-- The pair `(x, y)` is an edge with `x ≠ y`. -/
def edgeAtF (x y : α) : Language.markedGraph.Formula α := ∼(eqF x y) ⊓ adjF x y

variable {A : Type} [Language.markedGraph.Structure A] {v : α → A}

@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by simp [eqF]

@[simp] theorem realize_adjF {x y : α} : (adjF x y).Realize v ↔ MGAdj (v x) (v y) := by
  simp [adjF, Formula.realize_rel₂, MGAdj]

@[simp] theorem realize_markF {x : α} : (markF x).Realize v ↔ MGMarked (v x) := by
  simp [markF, Formula.realize_rel₁, MGMarked]

@[simp] theorem realize_edgeAtF {x y : α} :
    (edgeAtF x y).Realize v ↔ v x ≠ v y ∧ MGAdj (v x) (v y) := by
  simp [edgeAtF]

end Formulas

open Classical in
/-- The defining formula of the facts labeled `ℓ` between two tags. -/
noncomputable def edgeF (ℓ : ℕ) : G.Tag → G.Tag → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .s, .t => if ℓ = G.a then eqF (0, 0) (0, 1) ⊓ eqF (1, 0) (1, 1) ⊓ eqF (0, 0) (1, 0) else ⊥
  | .t, .node w => eqF (0, 0) (0, 1) ⊓ edgeAtF (1, 0) (1, 1) ⊓
      ((if (G.tIn, ℓ, w.1) ∈ G.D then eqF (1, 0) (0, 0) else ⊥) ⊔
        (if (G.tOut, ℓ, w.1) ∈ G.D then eqF (1, 1) (0, 0) else ⊥))
  | .node u, .node w =>
      if (u.1, ℓ, w.1) ∈ G.D ∧ G.internal u.1 ∧ G.internal w.1 then
        eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1) ⊓ edgeAtF (0, 0) (0, 1)
      else ⊥
  | _, _ => ⊥

/-- The defining formula of the marked elements. -/
noncomputable def budF : G.Tag → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .bm => eqF (0, 0) (0, 1) ⊓ markF (0, 0)
  | .bk _ => edgeAtF (0, 0) (0, 1)
  | _ => ⊥

/-- The defining formulas, by relation symbol. -/
noncomputable def relF : ∀ {n : ℕ}, Spec.Rel q n → (Fin n → G.Tag) →
    Language.markedGraph.Formula (Fin n × Fin 2)
  | _, .edge a => fun t => G.edgeF a.1 (t 0) (t 1)
  | _, .other => fun _ => ⊥
  | _, .budget => fun t => G.budF (t 0)

/-- The interpretation. -/
noncomputable def interp : FOInterpretation Language.markedGraph (Spec.L q) G.Tag 2 where
  relFormula {_} R := G.relF R

variable {A : Type} [Language.markedGraph.Structure A]

theorem realize_edgeF (ℓ : ℕ) (t1 t2 : G.Tag) (ν : Fin 2 × Fin 2 → A) :
    (G.edgeF ℓ t1 t2).Realize ν ↔
      G.XiRel (fun x y => MGAdj x y) ℓ (t1, fun j => ν (0, j)) (t2, fun j => ν (1, j)) := by
  rcases t1 with _ | _ | u | _ | j <;> rcases t2 with _ | _ | w | _ | j' <;>
    simp only [edgeF, XiRel, Formula.realize_bot]
  · split_ifs with h
    · simp [h, and_assoc]
    · simp [h]
  · simp only [Formula.realize_inf, Formula.realize_sup, realize_eqF, realize_edgeAtF, E2]
    split_ifs <;> simp_all [eq_comm, and_assoc]
  · split_ifs with h
    · simp only [Formula.realize_inf, realize_eqF, realize_edgeAtF, E2, funext_iff,
        Fin.forall_fin_two]
      tauto
    · constructor
      · intro h'; exact h'.elim
      · rintro ⟨h1, h2, h3, -⟩
        exact h ⟨h1, h2, h3⟩

theorem realize_budF (tg : G.Tag) (ν : Fin 1 × Fin 2 → A) :
    (G.budF tg).Realize ν ↔ G.BudRel (fun x y => MGAdj x y) (fun x => MGMarked x)
      (tg, fun j => ν (0, j)) := by
  cases tg <;> simp [budF, BudRel, E2]

theorem relMap_edge {ℓ : ℕ} (h : ℓ ∈ q.alphabet) (x y : G.interp.Map A) :
    RelMap (M := G.interp.Map A) (edgeRel (q := q) ⟨ℓ, h⟩) ![x, y] ↔
      G.XiRel (fun x y => MGAdj x y) ℓ x y := by
  rw [FOInterpretation.relMap_map]
  exact G.realize_edgeF ℓ x.1 y.1 _

/-- The facts of the interpreted structure are those of `Ξ`. -/
theorem sfacts_eq : SFacts q (G.interp.Map A) = G.Xi (A := A) (fun x y => MGAdj x y) := by
  ext ⟨ℓ, x, y⟩
  change (∃ h : ℓ ∈ q.alphabet, RelMap (edgeRel (q := q) ⟨ℓ, h⟩) ![x, y]) ↔
    G.XiRel (fun x y => MGAdj x y) ℓ x y
  constructor
  · rintro ⟨h, hrel⟩
    exact (G.relMap_edge h x y).mp hrel
  · intro hx
    suffices h : ℓ ∈ q.alphabet from ⟨h, (G.relMap_edge h x y).mpr hx⟩
    rcases x with ⟨tx, vx⟩
    rcases y with ⟨ty, vy⟩
    cases tx <;> cases ty <;> simp only [XiRel] at hx
    · rw [hx.1]
      exact G.label_mem _ G.fin_mem
    · rcases hx.2.2 with ⟨hD, -⟩ | ⟨hD, -⟩
      · exact G.label_mem _ hD
      · exact G.label_mem _ hD
    · exact G.label_mem _ hx.1

theorem budget_eq : Budget q (G.interp.Map A) =
    {x : G.M A | G.BudRel (fun x y => MGAdj x y) (fun x => MGMarked x) x} := by
  ext x
  exact G.realize_budF x.1 _

theorem not_hasOther : ¬ HasOther q (G.interp.Map A) := by
  rintro ⟨x, y, h⟩
  exact h

/-- **Vertex Cover reduces to `RES_set(L)`** for any language with a gadget. -/
noncomputable def reduction : VertexCover ≤ᶠᵒ Spec.problem q where
  Tag := G.Tag
  dim := 2
  toInterpretation := G.interp
  correct A _ _ _ := by
    change HasSmallVertexCover A ↔ ResHolds q (G.interp.Map A)
    unfold HasSmallVertexCover ResHolds
    rw [G.sfacts_eq, G.budget_eq]
    have hfin : Finite (G.interp.Map A) := G.interp.map_finite A
    constructor
    · rintro ⟨-, hcov⟩
      exact ⟨hfin, G.not_hasOther, G.xi_upper _ _ hcov⟩
    · rintro ⟨-, -, R, hR, hsafe, hcard⟩
      exact ⟨‹_›, G.xi_lower _ _ hR hsafe hcard⟩

include G in
/-- `RES_set(L)` is NP-hard on well-formed instances, given a gadget. -/
theorem np_hard : NP.Hard (Spec.wellFormed q ⊓ Spec.problem q) :=
  NP.hard_of_foReduction
    (FOReduction.withInvariant (Gadget.reduction G) (Spec.wellFormed q) fun _ _ _ => by
      change Sentence.Realize _ (⊤ : (Spec.L q).Sentence)
      exact Sentence.realize_top _)
    vertexCover_NP_hard

end Gadget

end Res
