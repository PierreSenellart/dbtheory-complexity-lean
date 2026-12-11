import Proof.Correct
import Spec

/-!
# The first-order interpretation from marked graphs to `RES_set(L)` instances

The universe is `Tag × A²`. The facts and the marks are defined by quantifier-free
formulas, by cases on the tags: the database is exactly `Proof.GE` and the marked set is
exactly `Proof.GM`, for the edge predicate `Ed x y := x ≠ y ∧ (Adj x y ∨ Adj y x)`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Classical Problem Spec

/-- Variable `(i, j)`: coordinate `j` of argument `i`. -/
def vv {k : ℕ} (i : Fin k) (j : Fin 2) : Language.markedGraph.Term (Fin k × Fin 2) :=
  Term.var (i, j)

/-- `t₁ ≠ t₂ ∧ (Adj t₁ t₂ ∨ Adj t₂ t₁)`. -/
def edF {α : Type} (t1 t2 : Language.markedGraph.Term α) : Language.markedGraph.Formula α :=
  ∼(t1.equal t2) ⊓ (mgAdj.formula₂ t1 t2 ⊔ mgAdj.formula₂ t2 t1)

/-- The tuple condition of a fact, as a formula. -/
def connF {M : ℕ} : Tag M → Tag M → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .vtx _, .vtx _ =>
      (vv 1 0).equal (vv 0 0) ⊓ ((vv 1 1).equal (vv 0 1) ⊓ (vv 0 0).equal (vv 0 1))
  | .vtx _, .hd h =>
      (vv 0 0).equal (vv 0 1) ⊓
        ((if h = 0 then (vv 1 0).equal (vv 0 0) else (vv 1 1).equal (vv 0 0)) ⊓
          edF (vv 1 0) (vv 1 1))
  | _, _ => (vv 1 0).equal (vv 0 0) ⊓ ((vv 1 1).equal (vv 0 1) ⊓ edF (vv 0 0) (vv 0 1))

section Real

variable {A : Type} [Language.markedGraph.Structure A]

theorem edF_realize {α : Type} (t1 t2 : Language.markedGraph.Term α) (v : α → A) :
    (edF t1 t2).Realize v ↔ t1.realize v ≠ t2.realize v ∧
      (MGAdj (t1.realize v) (t2.realize v) ∨ MGAdj (t2.realize v) (t1.realize v)) := by
  simp [edF, Formula.realize_rel₂, MGAdj]

theorem connF_realize {M : ℕ} (t1 t2 : Tag M) (v : Fin 2 × Fin 2 → A) :
    (connF t1 t2).Realize v ↔
      ConnP (fun x y => x ≠ y ∧ (MGAdj x y ∨ MGAdj y x)) t1 t2 (fun j => v (0, j))
        (fun j => v (1, j)) := by
  cases t1 <;> cases t2 <;>
    simp [connF, ConnP, edF_realize, vv, apply_ite (Formula.Realize · v)]

end Real

variable (q : Problem.Param) (lg : Legs q.lang)

/-- The interpretation. -/
noncomputable def interp :
    FOInterpretation Language.markedGraph (Spec.L q) (Tag (Mx lg)) 2 where
  relFormula {k} R :=
    match k, R with
    | _, .edge a => fun ts => if TF lg (ts 0) a (ts 1) then connF (ts 0) (ts 1) else ⊥
    | _, .other => fun _ => ⊥
    | _, .marked => fun ts =>
      match ts 0 with
      | .vtx i => if i.val = 0 then (vv 0 0).equal (vv 0 1) ⊓ mgMarked.formula₁ (vv 0 0) else ⊥
      | .hd _ => edF (vv 0 0) (vv 0 1)
      | _ => ⊥

variable {A : Type} [Language.markedGraph.Structure A]

/-- The graph edge predicate. -/
def EdA (x y : A) : Prop := x ≠ y ∧ (MGAdj x y ∨ MGAdj y x)

theorem interp_edge (t1 : Tag (Mx lg)) (z1 : Fin 2 → A) (a : Fin q.alphabetSize)
    (t2 : Tag (Mx lg)) (z2 : Fin 2 → A) :
    Edge q (A := (interp q lg).Map A) (t1, z1) a (t2, z2) ↔ GE lg EdA (t1, z1) a (t2, z2) := by
  refine (FOInterpretation.relMap_map (interp q lg) A
    (Rel.edge a : (Spec.L q).Relations 2) _).trans ?_
  show ((if TF lg t1 a t2 then connF t1 t2 else ⊥ :
      Language.markedGraph.Formula (Fin 2 × Fin 2))).Realize
      (fun p : Fin 2 × Fin 2 => ((![((t1, z1) : Nd lg A), (t2, z2)] : Fin 2 → Nd lg A) p.1).2 p.2)
      ↔ _
  by_cases h : TF lg t1 a t2
  · rw [if_pos h, connF_realize]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [if_neg h]
    simp only [Formula.realize_bot, false_iff]
    exact fun h' => h h'.1

theorem interp_other (x y : (interp q lg).Map A) : ¬ Other q x y := by
  intro h
  have := (FOInterpretation.relMap_map (interp q lg) A
    (Rel.other : (Spec.L q).Relations 2) _).mp h
  simp [interp] at this

theorem interp_marked (t : Tag (Mx lg)) (z : Fin 2 → A) :
    Marked q (A := (interp q lg).Map A) (t, z) ↔ GM lg EdA MGMarked (t, z) := by
  refine (FOInterpretation.relMap_map (interp q lg) A
    (Rel.marked : (Spec.L q).Relations 1) _).trans ?_
  cases t <;> simp [interp, GM, edF_realize, vv, Formula.realize_rel₁, MGMarked, EdA]
  rename_i i
  by_cases hi : i.val = 0
  · have : i = ⟨0, by unfold Mx; omega⟩ := Fin.ext hi
    rw [this]
    simp
  · simp [hi]
    intro h
    exact absurd (congrArg Fin.val h) (by simpa using hi)

end Proof
