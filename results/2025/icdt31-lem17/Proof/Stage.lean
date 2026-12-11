import Problem

/-!
# General facts on the bottom-up stages of a monadic safe program

* stages are monotone;
* every atom of a stage is a unary IDB atom over the domain of the database;
* the union of `D` and of all stages is a model, so a certain answer is in some stage;
* every stage is contained in every model.
-/

namespace Proof

open Problem

variable (P : List Rule) (D : Database)

theorem stage_succ_mono : ∀ k, stage P D k ⊆ stage P D (k + 1)
  | 0 => by intro a ha; simp [stage] at ha
  | k + 1 => by
    intro a ha
    obtain ⟨r, hr, ν, hb, rfl⟩ := ha
    refine ⟨r, hr, ν, fun b hbm => ?_, rfl⟩
    rcases hb b hbm with h | h
    · exact Or.inl h
    · exact Or.inr (stage_succ_mono k h)

theorem stage_mono {k k' : ℕ} (h : k ≤ k') : stage P D k ⊆ stage P D k' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (stage_succ_mono P D _)

variable {P D}

theorem stage_shape (hsm : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r) (hD : IsDatabaseOver P D) :
    ∀ k, ∀ a ∈ stage P D k, IsIDB P a.pred ∧ ∃ d ∈ domain D, a.args = [d]
  | 0 => by intro a ha; simp [stage] at ha
  | k + 1 => by
    intro a ha
    obtain ⟨r, hr, ν, hb, rfl⟩ := ha
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    obtain ⟨hs, hm⟩ := hsm r hr
    unfold RuleMonadic at hm
    obtain ⟨v, hv⟩ : ∃ v, r.head.args = [v] := by
      match h : r.head.args, hm with
      | [v], _ => exact ⟨v, rfl⟩
    obtain ⟨b, hbm, hvb⟩ := hs v (by simp [hv])
    refine ⟨ν v, ?_, by simp [ground, hv]⟩
    rcases hb b hbm with h | h
    · exact ⟨_, h, by simp only [ground, List.mem_map]; exact ⟨v, hvb, rfl⟩⟩
    · obtain ⟨-, d, hd, hargs⟩ := stage_shape hsm hD k _ h
      have : ν v ∈ (ground ν b).args := by simp only [ground, List.mem_map]; exact ⟨v, hvb, rfl⟩
      rw [hargs, List.mem_singleton] at this
      rw [this]; exact hd

/-- The least model: `D` together with all stages. -/
def leastModel (P : List Rule) (D : Database) : Set Atom :=
  {a | a ∈ D ∨ ∃ k, a ∈ stage P D k}

theorem exists_stage_of_list {l : List Atom} (h : ∀ b ∈ l, b ∈ leastModel P D) :
    ∃ K, ∀ b ∈ l, b ∈ (↑D ∪ stage P D K : Set Atom) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨K, hK⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a (List.mem_cons_self) with ha | ⟨k, hk⟩
    · refine ⟨K, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl ha
      · exact hK b hb
    · refine ⟨max K k, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr (stage_mono P D (le_max_right _ _) hk)
      · rcases hK b hb with h' | h'
        · exact Or.inl h'
        · exact Or.inr (stage_mono P D (le_max_left _ _) h')

theorem leastModel_isModel (hsm : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r)
    (hD : IsDatabaseOver P D) : IsModel P D (leastModel P D) := by
  refine ⟨fun a ha => ⟨fun h => ?_, fun h => Or.inl h⟩, fun a ha hne => ?_, ?_⟩
  · rcases h with h | ⟨k, hk⟩
    · exact h
    · exact absurd (stage_shape hsm hD k a hk).1 ha.2
  · rcases ha with h | ⟨k, hk⟩
    · exact absurd (hD a h).1 hne
    · exact stage_shape hsm hD k a hk
  · intro r hr ν hb
    obtain ⟨K, hK⟩ := exists_stage_of_list (P := P) (D := D) (l := r.body.map (ground ν))
      (by simpa using hb)
    exact Or.inr ⟨K + 1, r, hr, ν, fun b hbm => hK _ (List.mem_map_of_mem hbm), rfl⟩

theorem stage_subset_model {E : Set Atom} (hE : IsModel P D E) (hD : IsDatabaseOver P D) :
    ∀ k, stage P D k ⊆ E
  | 0 => by intro a ha; simp [stage] at ha
  | k + 1 => by
    intro a ha
    obtain ⟨r, hr, ν, hb, rfl⟩ := ha
    refine hE.2.2 r hr ν fun b hbm => ?_
    rcases hb b hbm with h | h
    · exact (hE.1 _ (hD _ h).1).mpr h
    · exact stage_subset_model hE hD k h

/-- A certain answer of an IDB predicate is derived in some stage. -/
theorem entails_iff (hsm : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r) (hD : IsDatabaseOver P D)
    {C : ℕ} (hC : IsIDB P C) (d : ℕ) :
    Entails P D C d ↔ ∃ k, (⟨C, [d]⟩ : Atom) ∈ stage P D k := by
  constructor
  · intro h
    rcases h _ (leastModel_isModel hsm hD) with h | h
    · exact absurd hC (hD _ h).1.2
    · exact h
  · rintro ⟨k, hk⟩ E hE
    exact stage_subset_model hE hD k hk

end Proof
