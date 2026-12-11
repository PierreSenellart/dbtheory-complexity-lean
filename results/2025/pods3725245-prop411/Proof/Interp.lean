import Spec
import DescriptiveComplexity.Problems.CliqueFamily
import Proof.Count

/-!
# The encoding of a graph with a gadget (Definition 4.5) as an FO interpretation

The interpretation has dimension 2. An element `(τ, (x, y))` of the output universe is:
* `(src, (u, u))`: the element `s_u`;
* `(tgt, (u, u))`: the element `t_u`;
* `(int z, (u, v))`: the copy, for the edge `(u, v)`, of the internal element `z` of the
  gadget;
* `(mk, (u, u))` with `u` marked, and `(em j, (u, v))` for `j < c` and `(u, v)` an edge:
  the marked elements, giving the bound `k + c · |E|`.
Every other element is junk. Since no order is available, each edge `u → v` of the input
graph with `u ≠ v` gets its own copy of the gadget (so an undirected edge gets two).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The tags of the interpretation. -/
inductive GTag (N c : ℕ) where
  | src
  | tgt
  | mk
  | int (x : Fin N)
  | em (j : Fin c)
  deriving DecidableEq, Fintype

instance (N c : ℕ) : Nonempty (GTag N c) := ⟨GTag.src⟩

section Defs

variable {n : ℕ} (Γ : PreGadget n) (N c : ℕ) {A : Type}

/-- The universe of the interpreted structure. -/
abbrev MU (N c : ℕ) (A : Type) := GTag N c × (Fin 2 → A)

/-- The image of the gadget element `x` in the copy for the edge `(u, v)`. -/
def img (u v : A) (x : ℕ) : MU N c A :=
  if x = Γ.tIn then (GTag.tgt, ![u, u])
  else if x = Γ.tOut then (GTag.tgt, ![v, v])
  else if h : x < N then (GTag.int ⟨x, h⟩, ![u, v])
  else (GTag.mk, ![u, v])

/-- The copy map, for the edge `e`, on the domain of the completion. -/
def iotaE (e : A × A) : CDom → MU N c A
  | Sum.inl x => img Γ N c e.1 e.2 x
  | Sum.inr false => (GTag.src, ![e.1, e.1])
  | Sum.inr true => (GTag.src, ![e.2, e.2])

/-- The copy map on facts. -/
def iota (e : A × A) : Fct n → MU N c A × Fin n × MU N c A :=
  Spec.tmap (iotaE Γ N c e) id

/-- The endpoint fact `s_u -a-> t_u`. -/
def bfact (u : A) : MU N c A × Fin n × MU N c A :=
  ((GTag.src, ![u, u]), Γ.a, (GTag.tgt, ![u, u]))

end Defs

section Formulas

variable {n : ℕ} (Γ : PreGadget n) (N c : ℕ)

/-- Variables of the defining formulas. -/
abbrev Var := Fin 2 × Fin 2

/-- Equality of two variables. -/
def feq {α : Type} (x y : α) : Language.markedGraph.Formula α :=
  Term.equal (Term.var x) (Term.var y)

/-- Adjacency of two variables. -/
def fadj {α : Type} (x y : α) : Language.markedGraph.Formula α :=
  Relations.formula₂ mgAdj (Term.var x) (Term.var y)

/-- A marked variable. -/
def fmarked {α : Type} (x : α) : Language.markedGraph.Formula α :=
  Relations.formula₁ mgMarked (Term.var x)

/-- `(τ, (k₀, k₁)) = img u v x`, where `k₀, k₁` are the coordinates of argument `k`. -/
def fMt (τ : GTag N c) (k : Fin 2) (x : ℕ) (u v : Var) : Language.markedGraph.Formula Var :=
  if x = Γ.tIn then (if τ = GTag.tgt then feq (k, 0) u ⊓ feq (k, 1) u else ⊥)
  else if x = Γ.tOut then (if τ = GTag.tgt then feq (k, 0) v ⊓ feq (k, 1) v else ⊥)
  else if h : x < N then (if τ = GTag.int ⟨x, h⟩ then feq (k, 0) u ⊓ feq (k, 1) v else ⊥)
  else (if τ = GTag.mk then feq (k, 0) u ⊓ feq (k, 1) v else ⊥)

/-- The defining formula of `edge b` on the tags `τ₀, τ₁`. -/
noncomputable def fEdge (b : Fin n) (τ₀ τ₁ : GTag N c) : Language.markedGraph.Formula Var :=
  (if τ₀ = GTag.src ∧ τ₁ = GTag.tgt ∧ b = Γ.a then
    feq (0, 0) (0, 1) ⊓ feq (1, 0) (0, 0) ⊓ feq (1, 1) (0, 0) else ⊥) ⊔
  Formula.iSup (fun g : Γ.D => if g.1.2.1 = b then
    ∼(feq (1, 0) (1, 1)) ⊓ fadj (1, 0) (1, 1) ⊓ fMt Γ N c τ₀ 0 g.1.1 (1, 0) (1, 1) ⊓
      fMt Γ N c τ₁ 1 g.1.2.2 (1, 0) (1, 1) else ⊥)

/-- The defining formula of `marked` on the tag `τ`. -/
def fMarked : GTag N c → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | GTag.mk => feq (0, 0) (0, 1) ⊓ fmarked (0, 0)
  | GTag.em _ => ∼(feq (0, 0) (0, 1)) ⊓ fadj (0, 0) (0, 1)
  | _ => ⊥

end Formulas

section Semantics

variable {n : ℕ} (Γ : PreGadget n) (N c : ℕ) {A : Type} [Language.markedGraph.Structure A]

omit [Language.markedGraph.Structure A] in
theorem vec2_eq {a b a' b' : A} : (![a, b] : Fin 2 → A) = ![a', b'] ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Language.markedGraph.Structure A] in
theorem vec2_eta (p : Fin 2 → A) : ![p 0, p 1] = p := by
  funext i
  fin_cases i <;> rfl

theorem realize_feq {α : Type} (val : α → A) (x y : α) : (feq x y).Realize val ↔ val x = val y := by
  simp [feq]

theorem realize_fadj {α : Type} (val : α → A) (x y : α) :
    (fadj x y).Realize val ↔ MGAdj (val x) (val y) := by
  simp [fadj, Formula.realize_rel₂, MGAdj]

theorem realize_fmarked {α : Type} (val : α → A) (x : α) :
    (fmarked x).Realize val ↔ MGMarked (val x) := by
  simp [fmarked, Formula.realize_rel₁, MGMarked]

theorem realize_fMt (val : Var → A) (τ : GTag N c) (k : Fin 2) (x : ℕ) (u v : Var) :
    (fMt Γ N c τ k x u v).Realize val ↔
      (τ, ![val (k, 0), val (k, 1)]) = img Γ N c (val u) (val v) x := by
  unfold fMt img
  split_ifs <;> simp_all [realize_feq]

theorem realize_fEdge (val : Var → A) (b : Fin n) (τ₀ τ₁ : GTag N c) :
    (fEdge Γ N c b τ₀ τ₁).Realize val ↔
      (τ₀ = GTag.src ∧ τ₁ = GTag.tgt ∧ b = Γ.a ∧ val (0, 0) = val (0, 1) ∧
        val (1, 0) = val (0, 0) ∧ val (1, 1) = val (0, 0)) ∨
      ∃ g ∈ Γ.D, g.2.1 = b ∧ val (1, 0) ≠ val (1, 1) ∧ MGAdj (val (1, 0)) (val (1, 1)) ∧
        (τ₀, ![val (0, 0), val (0, 1)]) = img Γ N c (val (1, 0)) (val (1, 1)) g.1 ∧
        (τ₁, ![val (1, 0), val (1, 1)]) = img Γ N c (val (1, 0)) (val (1, 1)) g.2.2 := by
  unfold fEdge
  rw [Formula.realize_sup, Formula.realize_iSup]
  apply or_congr
  · split_ifs with h
    · simp only [Formula.realize_inf, realize_feq]
      tauto
    · simp only [Formula.realize_bot, false_iff]
      tauto
  · constructor
    · rintro ⟨⟨g, hg⟩, hr⟩
      dsimp only at hr
      split_ifs at hr with hb
      · simp only [Formula.realize_inf, Formula.realize_not, realize_feq, realize_fadj,
          realize_fMt] at hr
        exact ⟨g, hg, hb, hr.1.1.1, hr.1.1.2, hr.1.2, hr.2⟩
      · exact absurd hr (by simp)
    · rintro ⟨g, hg, hb, h1, h2, h3, h4⟩
      refine ⟨⟨g, hg⟩, ?_⟩
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      simp only [Formula.realize_inf, Formula.realize_not, realize_feq, realize_fadj,
        realize_fMt]
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem realize_fMarked (val : Fin 1 × Fin 2 → A) (τ : GTag N c) :
    (fMarked N c τ).Realize val ↔
      (τ = GTag.mk ∧ val (0, 0) = val (0, 1) ∧ MGMarked (val (0, 0))) ∨
      (∃ j, τ = GTag.em j) ∧ val (0, 0) ≠ val (0, 1) ∧ MGAdj (val (0, 0)) (val (0, 1)) := by
  cases τ <;> simp [fMarked, realize_feq, realize_fadj, realize_fmarked]

end Semantics

section Interp

variable (q : Param) (Γ : PreGadget q.n) (N c : ℕ)

/-- The interpretation encoding a marked graph with the gadget `Γ`. -/
noncomputable def interp : FOInterpretation Language.markedGraph (Spec.L q) (GTag N c) 2 where
  relFormula {m} R :=
    match m, R with
    | _, Spec.Rel.edge b => fun τ => fEdge Γ N c b (τ 0) (τ 1)
    | _, Spec.Rel.foreign => fun _ => ⊥
    | _, Spec.Rel.marked => fun τ => fMarked N c (τ 0)

variable {A : Type} [Language.markedGraph.Structure A]

theorem interp_edge (b : Fin q.n) (τ₀ τ₁ : GTag N c) (p p' : Fin 2 → A) :
    Spec.Edge q (A := (interp q Γ N c).Map A) b (τ₀, p) (τ₁, p') ↔
      (τ₀ = GTag.src ∧ τ₁ = GTag.tgt ∧ b = Γ.a ∧ p 0 = p 1 ∧ p' 0 = p 0 ∧ p' 1 = p 0) ∨
      ∃ g ∈ Γ.D, g.2.1 = b ∧ p' 0 ≠ p' 1 ∧ MGAdj (p' 0) (p' 1) ∧
        (τ₀, p) = img Γ N c (p' 0) (p' 1) g.1 ∧ (τ₁, p') = img Γ N c (p' 0) (p' 1) g.2.2 := by
  refine (FOInterpretation.relMap_map (interp q Γ N c) A
    (Spec.Rel.edge b : (Spec.L q).Relations 2) _).trans ?_
  simp only [interp]
  rw [realize_fEdge]
  simp [vec2_eta]

theorem interp_foreign (x y : (interp q Γ N c).Map A) : ¬ Spec.Foreign q x y := by
  refine fun h => ?_
  have := (FOInterpretation.relMap_map (interp q Γ N c) A
    (Spec.Rel.foreign : (Spec.L q).Relations 2) _).mp h
  simp [interp] at this

theorem interp_marked (τ : GTag N c) (p : Fin 2 → A) :
    Spec.Marked q (A := (interp q Γ N c).Map A) (τ, p) ↔
      (τ = GTag.mk ∧ p 0 = p 1 ∧ MGMarked (p 0)) ∨
      (∃ j, τ = GTag.em j) ∧ p 0 ≠ p 1 ∧ MGAdj (p 0) (p 1) := by
  refine (FOInterpretation.relMap_map (interp q Γ N c) A
    (Spec.Rel.marked : (Spec.L q).Relations 1) _).trans ?_
  simp only [interp]
  rw [realize_fMarked]
  simp

end Interp

end Proof
