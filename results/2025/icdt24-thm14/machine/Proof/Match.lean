import Proof.Construction

/-! # Inversion lemmas for matches -/

open Problem

namespace Thm14

variable {θ : Valuation}

theorem matchTree_lab_iff (a : ℕ) (ps : List Pattern) (t : OTree ℕ) :
    MatchTree θ (.node (.lab a) ps) t ↔ ∃ cs, t = .node a cs ∧ MatchForest θ ps cs := by
  constructor
  · intro h
    generalize hp : (OTree.node (PLabel.lab a) ps : Pattern) = p at h
    cases h with
    | lab a' ps' cs h' =>
      simp only [OTree.node.injEq, PLabel.lab.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨cs, rfl, h'⟩
    | nvar => simp at hp
    | tvar => simp at hp
  · rintro ⟨cs, rfl, h⟩
    exact .lab a ps cs h

theorem matchTree_nvar_leaf_iff (x : ℕ) (t : OTree ℕ) :
    MatchTree θ (leafP (.nvar x)) t ↔ t = leafT (θ.nodeVal x) := by
  constructor
  · intro h
    generalize hp : (leafP (.nvar x) : Pattern) = p at h
    cases h with
    | lab => simp [leafP] at hp
    | nvar x' ps' cs h' =>
      simp only [leafP, OTree.node.injEq, PLabel.nvar.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      generalize hq : ([] : List Pattern) = q at h'
      cases h' with
      | nil => rfl
      | ivar => simp at hq
      | cons => simp at hq
    | tvar => simp [leafP] at hp
  · rintro rfl
    exact .nvar x [] [] .nil

theorem not_matchTree_ivar (Z : ℕ) (ps : List Pattern) (t : OTree ℕ) :
    ¬ MatchTree θ (.node (.ivar Z) ps) t := by
  intro h
  generalize hp : (OTree.node (PLabel.ivar Z) ps : Pattern) = p at h
  cases h <;> simp at hp

theorem matchForest_nil_iff (cs : List (OTree ℕ)) : MatchForest θ [] cs ↔ cs = [] := by
  constructor
  · intro h
    generalize hq : ([] : List Pattern) = q at h
    cases h with
    | nil => rfl
    | ivar => simp at hq
    | cons => simp at hq
  · rintro rfl; exact .nil

theorem matchForest_ivar_iff (Z : ℕ) (rest : List Pattern) (cs : List (OTree ℕ)) :
    MatchForest θ (leafP (.ivar Z) :: rest) cs ↔
      ∃ cs', cs = θ.intervalVal Z ++ cs' ∧ MatchForest θ rest cs' := by
  constructor
  · intro h
    generalize hq : (leafP (.ivar Z) :: rest : List Pattern) = q at h
    cases h with
    | nil => simp at hq
    | ivar Z' ps rest' cs' h' =>
      simp only [leafP, List.cons.injEq, OTree.node.injEq, PLabel.ivar.injEq] at hq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
      exact ⟨cs', rfl, h'⟩
    | cons p rest' c cs' hp _ =>
      simp only [List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact absurd hp (not_matchTree_ivar Z [] c)
  · rintro ⟨cs', rfl, h⟩
    exact .ivar Z [] rest cs' h

theorem matchForest_cons_iff (p : Pattern) (hp : ∀ Z ps, p ≠ .node (.ivar Z) ps)
    (rest : List Pattern) (cs : List (OTree ℕ)) :
    MatchForest θ (p :: rest) cs ↔
      ∃ c cs', cs = c :: cs' ∧ MatchTree θ p c ∧ MatchForest θ rest cs' := by
  constructor
  · intro h
    generalize hq : (p :: rest : List Pattern) = q at h
    cases h with
    | nil => simp at hq
    | ivar Z' ps rest' cs' h' =>
      simp only [List.cons.injEq] at hq
      exact absurd hq.1 (hp Z' ps)
    | cons p' rest' c cs' h1 h2 =>
      simp only [List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨c, cs', rfl, h1, h2⟩
  · rintro ⟨c, cs', rfl, h1, h2⟩
    exact .cons p rest c cs' h1 h2

theorem not_inContext_leaf (R : OTree ℕ → OTree ℕ → Prop) (t : OTree ℕ) (a : ℕ) :
    ¬ InContext R t (.node a []) := by
  intro h
  generalize hu : (OTree.node a [] : OTree ℕ) = u at h
  cases h <;> simp at hu

end Thm14
