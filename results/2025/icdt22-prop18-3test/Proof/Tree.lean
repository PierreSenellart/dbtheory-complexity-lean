import Spec

/-!
# Structures described by a children function

A finite `Spec.L`-structure whose order is a linear order, whose child relation is given by an
explicit list of children `ch x` (increasing), and whose labels are those of a tree map `τ`
with `τ x = node (τ x).tok ((ch x).map τ)`, is well formed as soon as `τ` of its root follows
the grammar, and it is a yes-instance exactly when `fromRT (τ root)` is.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec FirstOrder Language Structure

section Generic

variable {N : Type} [Spec.L.Structure N] [LinearOrder N]
  (τ : N → RT) (ch : N → List N)

/-- The hypotheses of the generic description. -/
structure TreeDesc (r : N) : Prop where
  le : ∀ a b : N, Spec.Le a b ↔ a ≤ b
  child : ∀ x y : N, Spec.Child x y ↔ y ∈ ch x
  sorted : ∀ x : N, (ch x).Pairwise (· < ·)
  cs : ∀ x : N, (τ x).cs = (ch x).map τ
  lab : ∀ (t : Tok) (x : N), Spec.Lab t x ↔ (τ x).tok = t
  lt : ∀ x y : N, Spec.Child x y → x < y
  root : ∀ y : N, ¬ Spec.Child y r
  parent : ∀ x : N, x ≠ r → ∃ y : N, Spec.Child y x
  uniq : ∀ x y z : N, Spec.Child x z → Spec.Child y z → x = y
  ok : Spec.AllOK (τ r)
  inst : (τ r).tok = .inst

mutual
theorem rep_aux {N : Type} [Spec.L.Structure N] [LinearOrder N] {τ : N → RT} {ch : N → List N}
    {r : N} (h : TreeDesc τ ch r) : ∀ (t : RT) (x : N), τ x = t → Spec.Rep x t
  | .node a cs, x, hx => by
    refine ⟨(h.lab a x).mpr (by rw [hx]; rfl), ch x, ?_, fun y => h.child x y, ?_⟩
    · exact (h.sorted x).imp fun hab => (by rw [Spec.Lt, h.le, lt_iff_le_and_ne] at *; exact hab)
    · apply repL_aux h cs (ch x)
      rw [← h.cs x, hx]
      rfl
theorem repL_aux {N : Type} [Spec.L.Structure N] [LinearOrder N] {τ : N → RT}
    {ch : N → List N} {r : N} (h : TreeDesc τ ch r) :
    ∀ (cs : List RT) (ys : List N), ys.map τ = cs → Spec.RepL ys cs
  | [], [], _ => trivial
  | c :: cs, y :: ys, hc => by
    simp only [List.map_cons, List.cons.injEq] at hc
    exact ⟨rep_aux h c y hc.1, repL_aux h cs ys hc.2⟩
  | [], _ :: _, hc => by simp at hc
  | _ :: _, [], hc => by simp at hc
end

variable {τ ch} {r : N} (h : TreeDesc τ ch r)
include h

theorem TreeDesc.lt_iff (a b : N) : Spec.Lt a b ↔ a < b := by
  rw [Spec.Lt, h.le, lt_iff_le_and_ne]

theorem TreeDesc.eta (x : N) : τ x = .node (τ x).tok ((ch x).map τ) := by
  rw [← h.cs x]; cases τ x; rfl



theorem TreeDesc.rep (t : RT) (x : N) (hx : τ x = t) : Spec.Rep x t := rep_aux h t x hx

theorem TreeDesc.allOK [Finite N] (x : N) : Spec.AllOK (τ x) := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_cases hx : x = r
    · subst hx; exact h.ok
    · obtain ⟨y, hy⟩ := h.parent x hx
      have hoky := ih y (h.lt y x hy)
      rw [h.eta y, allOK_node] at hoky
      exact hoky.2 _ (List.mem_map.mpr ⟨x, (h.child y x).mp hy, rfl⟩)

theorem TreeDesc.shapeSem (x : N) (s : Spec.Shape) (hs : Spec.ShapeOK ((ch x).map τ) s) :
    Spec.ShapeSem x s := by
  have hlabIn : ∀ (S : List Tok) (y : N), (τ y).tok ∈ S → Spec.LabIn S y :=
    fun S y hy => ⟨_, hy, (h.lab _ y).mpr rfl⟩
  cases s with
  | leaf =>
    intro y hy
    have : ch x = [] := List.map_eq_nil_iff.mp hs
    rw [h.child, this] at hy
    simp at hy
  | all S =>
    intro y hy
    exact hlabIn S y (hs _ (List.mem_map.mpr ⟨y, (h.child x y).mp hy, rfl⟩))
  | seq2 S₁ S₂ =>
    obtain ⟨c₁, c₂, hc, h₁, h₂⟩ := hs
    obtain ⟨y₁, y₂, hy, rfl, rfl⟩ : ∃ y₁ y₂, ch x = [y₁, y₂] ∧ τ y₁ = c₁ ∧ τ y₂ = c₂ := by
      match hch : ch x, hc with
      | [y₁, y₂], hc => simp at hc; exact ⟨y₁, y₂, rfl, hc.1, hc.2⟩
    have hs := h.sorted x
    rw [hy] at hs
    refine ⟨y₁, y₂, (h.lt_iff _ _).mpr (by simpa using hs), hlabIn _ _ h₁, hlabIn _ _ h₂,
      fun z => ?_⟩
    rw [h.child, hy]; simp
  | seq3 S₁ S₂ S₃ =>
    obtain ⟨c₁, c₂, c₃, hc, h₁, h₂, h₃⟩ := hs
    obtain ⟨y₁, y₂, y₃, hy, rfl, rfl, rfl⟩ :
        ∃ y₁ y₂ y₃, ch x = [y₁, y₂, y₃] ∧ τ y₁ = c₁ ∧ τ y₂ = c₂ ∧ τ y₃ = c₃ := by
      match hch : ch x, hc with
      | [y₁, y₂, y₃], hc => simp at hc; exact ⟨y₁, y₂, y₃, rfl, hc.1, hc.2.1, hc.2.2⟩
    have hs := h.sorted x
    rw [hy] at hs
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hs
    refine ⟨y₁, y₂, y₃, (h.lt_iff _ _).mpr hs.1.1, (h.lt_iff _ _).mpr hs.2.1,
      hlabIn _ _ h₁, hlabIn _ _ h₂, hlabIn _ _ h₃, fun z => ?_⟩
    rw [h.child, hy]; simp

theorem TreeDesc.isTree : Spec.IsTree N := by
  refine ⟨fun a b c => ?_, fun a b hab => (h.lt_iff a b).mpr (h.lt a b hab), fun a => ?_,
    r, h.root, fun r' hr' => ?_⟩
  · simp only [h.le]
    exact ⟨le_refl a, le_trans, le_antisymm, le_total a b⟩
  · exact ⟨(τ a).tok, (h.lab _ a).mpr rfl, fun t' ht' => ((h.lab t' a).mp ht').symm⟩
  · by_contra hne
    obtain ⟨y, hy⟩ := h.parent r' hne
    exact hr' y hy

theorem TreeDesc.wf [Finite N] : Spec.WF N := by
  refine ⟨h.isTree, h.uniq, fun r' hr' => ?_, fun x t ht => ?_⟩
  · have : r' = r := by
      by_contra hne
      obtain ⟨y, hy⟩ := h.parent r' hne
      exact hr' y hy
    subst this
    exact (h.lab _ _).mpr h.inst
  · have ht' := (h.lab t x).mp ht
    subst ht'
    have hok := h.allOK x
    rw [h.eta x, allOK_node] at hok
    exact h.shapeSem x _ hok.1

theorem TreeDesc.holds_iff : Spec.Holds N ↔ Problem.IsYes (fromRT (τ r)) := by
  have hanti : ∀ a b : N, Spec.Le a b → Spec.Le b a → a = b := fun a b hab hba =>
    le_antisymm ((h.le a b).mp hab) ((h.le b a).mp hba)
  have hlab : ∀ (a : N) t t', Spec.Lab t a → Spec.Lab t' a → t = t' := fun a t t' h₁ h₂ =>
    ((h.lab t a).mp h₁).symm.trans ((h.lab t' a).mp h₂)
  constructor
  · rintro ⟨-, r', hr', t, hrep, hy⟩
    have : r' = r := by
      by_contra hne
      obtain ⟨y, hy⟩ := h.parent r' hne
      exact hr' y hy
    subst this
    rw [rep_unique hanti hlab t r' (τ r') hrep (h.rep _ r' rfl)] at hy
    exact hy
  · intro hy
    exact ⟨h.isTree, r, h.root, τ r, h.rep _ r rfl, hy⟩

end Generic

end Proof
