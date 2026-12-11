import Proof.SearchDefs

/-!
# Soundness of the search
-/

open Problem

namespace Proof.Search

variable {w : List ℕ}

theorem thetaF_infix {c : ℕ × List (ℕ × List ℕ)} (hA : valsOK w c.2 = true) (y : ℕ) :
    thetaF w c y <:+: w := by
  unfold thetaF
  split_ifs
  · exact List.infix_refl _
  · cases h : c.2.find? (fun p => p.1 == y) with
    | none => exact List.nil_infix
    | some p =>
      have hp := List.mem_of_find?_eq_some h
      simp only [valsOK, List.all_eq_true, List.contains_iff_mem] at hA
      simpa [mem_factors] using hA p hp

theorem applyC_eq (c : ℕ × List (ℕ × List ℕ)) (α : List Sym) :
    applyC w c α = applySubst (thetaF w c) α := by
  unfold applyC applySubst
  refine List.flatMap_congr fun s _ => ?_
  cases s <;> simp [Spec.symToSum]

theorem eqOK_iff {c : ℕ × List (ℕ × List ℕ)} {φ : Atom} :
    eqOK w c φ = true ↔ ∀ x α, φ = .eq x α → thetaF w c x = applySubst (thetaF w c) α := by
  cases φ with
  | eq x α => simp [eqOK, applyC_eq]
  | rel R ys => simp [eqOK]

theorem goalOf_rel (c : ℕ × List (ℕ × List ℕ)) (R : ℕ) (ys : List ℕ) :
    goalOf w c (.rel R ys) = (R, ys.map (thetaF w c)) := rfl

theorem mem_bodyGoals {c : ℕ × List (ℕ × List ℕ)} {body : List Atom} {R : ℕ} {ys : List ℕ}
    (h : Atom.rel R ys ∈ body) : (R, ys.map (thetaF w c)) ∈ bodyGoals w c body := by
  unfold bodyGoals
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, by simp⟩, goalOf_rel c R ys⟩

theorem arrange_perm {α : Type} (L : List α) (j : ℕ) : (arrange L j).Perm L := by
  unfold arrange
  conv_rhs => rw [← List.take_append_drop j L, ← List.take_append_drop 1 (L.drop j),
    List.drop_drop]
  rw [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem mem_arrange {α : Type} {L : List α} {j : ℕ} {x : α} : x ∈ arrange L j ↔ x ∈ L :=
  (arrange_perm L j).mem_iff

theorem step_cons {P : Program} {g : Goal} {rest : List Goal} {s t : St} (hs : s.1 = g :: rest)
    (h : step w P s t = true) : ∃ ρ ∈ P.rules, ruleStep w P.univVar g rest t ρ = true := by
  simp only [step, hs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
    List.headD_cons, List.tail_cons] at h
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, List.mem_of_mem_drop (List.mem_of_mem_take hρ), h⟩

theorem ruleStep_spec {u : ℕ} {g : Goal} {rest : List Goal} {t : St} {ρ : Rule}
    (h : ruleStep w u g rest t ρ = true) :
    g = (ρ.headRel, ρ.headArgs.map (thetaF w (u, t.2.1))) ∧ valsOK w t.2.1 = true ∧
      (∀ φ ∈ ρ.body, eqOK w (u, t.2.1) φ = true) ∧
      t.1 = arrange (bodyGoals w (u, t.2.1) ρ.body) t.2.2.2 ++ rest := by
  simp only [ruleStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **Soundness**: from a state that reaches the final state, every goal is derived. -/
theorem sound {P : Program} {s : St}
    (h : Relation.ReflTransGen (fun s t => step w P s t = true) s finalSt) :
    ∀ g ∈ s.1, Derived P w g.1 g.2 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp [finalSt]
  | @head s t hst _ ih =>
    intro g hg
    obtain ⟨g', rest, hs⟩ : ∃ g' rest, s.1 = g' :: rest := by
      cases h : s.1 with
      | nil => simp [h] at hg
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨ρ, hρ, hr⟩ := step_cons hs hst
    obtain ⟨hg', hA, heq, ht⟩ := ruleStep_spec hr
    rw [hs, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rw [hg', derived_iff]
      refine ⟨ρ, hρ, rfl, thetaF w (P.univVar, t.2.1), by simp [thetaF], thetaF_infix hA, ?_,
        rfl⟩
      refine ⟨fun x α hx => eqOK_iff.1 (heq _ hx) x α rfl, fun R ys hx => ?_⟩
      have := mem_bodyGoals (w := w) (c := (P.univVar, t.2.1)) hx
      exact ih _ (by rw [ht]; exact List.mem_append_left _ (mem_arrange.2 this))
    · exact ih g (by rw [ht]; exact List.mem_append_right _ hg)

end Proof.Search
