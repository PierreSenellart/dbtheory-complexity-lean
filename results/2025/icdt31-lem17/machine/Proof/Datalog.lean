import Problem

/-!
# Generic facts about plain datalog evaluation

Monotonicity of the stages of bottom-up evaluation, and the fact that, for a program whose
rules are safe and monadic, every certain answer over a database over `EDB(π)` is derived at
some finite stage (the union of the stages is a model).
-/

namespace Proof

open Problem

variable {P : List Rule} {D : Database}

theorem stage_succ_mono (P : List Rule) (D : Database) :
    ∀ k, stage P D k ⊆ stage P D (k + 1)
  | 0 => by simp [stage]
  | k + 1 => by
    intro a ha
    obtain ⟨r, hr, ν, hb, rfl⟩ := ha
    refine ⟨r, hr, ν, fun b hbm => ?_, rfl⟩
    rcases hb b hbm with h | h
    · exact Or.inl h
    · exact Or.inr (stage_succ_mono P D k h)

theorem stage_mono {k k' : ℕ} (h : k ≤ k') : stage P D k ⊆ stage P D k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_succ_mono P D _)

theorem mem_stage_mono {k k' : ℕ} {a : Atom} (ha : a ∈ stage P D k) (h : k ≤ k') :
    a ∈ stage P D k' := stage_mono h ha

/-- The atoms of every stage are unary atoms over IDB relations with an object of `Δ_D`. -/
theorem stage_atoms (hP : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r) :
    ∀ k, ∀ a ∈ stage P D k, IsIDB P a.pred ∧ ∃ d ∈ domain D, a.args = [d]
  | 0 => by simp [stage]
  | k + 1 => by
    intro a ha
    obtain ⟨r, hr, ν, hb, rfl⟩ := ha
    obtain ⟨hsafe, hmon⟩ := hP r hr
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    unfold RuleMonadic at hmon
    obtain ⟨v, hv⟩ : ∃ v, r.head.args = [v] := by
      match h : r.head.args, hmon with
      | [v], _ => exact ⟨v, rfl⟩
    obtain ⟨b, hbm, hvb⟩ := hsafe v (by simp [hv])
    have hνv : ν v ∈ (ground ν b).args := by simp [ground]; exact ⟨v, hvb, rfl⟩
    refine ⟨ν v, ?_, by simp [ground, hv]⟩
    rcases hb b hbm with h | h
    · exact ⟨_, h, hνv⟩
    · obtain ⟨-, d, hd, hargs⟩ := stage_atoms hP k _ h
      rw [hargs] at hνv
      simp at hνv
      rw [hνv]; exact hd

/-- For a finite list of atoms each in some stage, all are in a common stage. -/
theorem exists_common_stage (l : List Atom)
    (h : ∀ a ∈ l, a ∈ (D : Set Atom) ∨ ∃ k, a ∈ stage P D k) :
    ∃ k, ∀ a ∈ l, a ∈ (↑D ∪ stage P D k : Set Atom) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ha | ⟨k', hk'⟩
    · refine ⟨k, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl ha
      · exact hk b hb
    · refine ⟨max k k', fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inr (mem_stage_mono hk' (le_max_right _ _))
      · rcases hk b hb with h | h
        · exact Or.inl h
        · exact Or.inr (mem_stage_mono h (le_max_left _ _))

/-- **Certain answers are derived at some stage.** -/
theorem exists_stage_of_entails (hP : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r)
    (hD : IsDatabaseOver P D) {C d : ℕ} (hC : IsIDB P C) (h : Entails P D C d) :
    ∃ k, (⟨C, [d]⟩ : Atom) ∈ stage P D k := by
  let E : Set Atom := ↑D ∪ {a | ∃ k, a ∈ stage P D k}
  have hDedb : ∀ a ∈ D, IsEDB P a.pred := fun a ha => (hD a ha).1
  have hstage_not_edb : ∀ k, ∀ a ∈ stage P D k, ¬ IsEDB P a.pred := fun k a ha he =>
    he.2 (stage_atoms hP k a ha).1
  have hmodel : IsModel P D E := by
    refine ⟨fun a ha => ⟨fun h => ?_, fun h => Or.inl h⟩, fun a ha hne => ?_, ?_⟩
    · rcases h with h | ⟨k, hk⟩
      · exact h
      · exact absurd ha (hstage_not_edb k a hk)
    · rcases ha with ha | ⟨k, hk⟩
      · exact absurd (hDedb a ha) hne
      · exact stage_atoms hP k a hk
    · intro r hr ν hb
      obtain ⟨k, hk⟩ := exists_common_stage (P := P) (D := D) (r.body.map (ground ν))
        (fun a ha => by
          obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
          exact hb b hb')
      refine Or.inr ⟨k + 1, r, hr, ν, fun b hb' => hk _ (List.mem_map_of_mem hb'), rfl⟩
  rcases h E hmodel with h | h
  · exact absurd hC (hDedb _ h).2
  · exact h

end Proof
