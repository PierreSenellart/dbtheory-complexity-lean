import Proof.Hard5

/-!
# Hardness, part 6: the answer of the instance
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

theorem start_derives {S : A → Prop} (h : IsStart A S) : Derives (prog A) [0] 1 (tup S) := by
  obtain ⟨ν, hcl, hr⟩ := h
  have hmem : rule1 A ∈ (prog A).rules := mem_rules.mpr (Or.inl rfl)
  have := Derives.rule _ (thetaOf S S ν) hmem (thetaOf_zero _ _ _)
    (fun y _ => thetaOf_factor _ _ _ _) (fun y α hy => ?_) (fun R ys hR y _ => thetaOf_factor _ _ _ _)
    (fun R ys hR => ?_)
  · simpa [rule1, List.map_map, map_sV] using this
  · simp only [rule1, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact absurd hy eq_clAtoms
    · exact read_ok (fun x hx => hr x hx) hy
    · exact self_ok _ _ _ hy
  · simp only [rule1, List.mem_append] at hR
    rcases hR with (hR | hR) | hR
    · exact clAtoms_derive S S (fun c hc => hcl c hc) hR
    · exact absurd hR rel_readAtoms
    · exact absurd hR rel_selfAtoms

theorem step_derives {S T : A → Prop} (h1 : Derives (prog A) [0] 1 (tup S)) (h2 : StepRel A S T) :
    Derives (prog A) [0] 1 (tup T) := by
  obtain ⟨ν, hcl, hr, hw⟩ := h2
  have hmem : rule2 A ∈ (prog A).rules := mem_rules.mpr (Or.inr (Or.inl rfl))
  have := Derives.rule _ (thetaOf S T ν) hmem (thetaOf_zero _ _ _)
    (fun y _ => thetaOf_factor _ _ _ _) (fun y α hy => ?_) (fun R ys hR y _ => thetaOf_factor _ _ _ _)
    (fun R ys hR => ?_)
  · simpa [rule2, List.map_map, map_tV] using this
  · simp only [rule2, List.mem_append, List.mem_singleton] at hy
    rcases hy with (((hy | hy) | hy) | hy) | hy
    · cases hy
    · exact absurd hy eq_clAtoms
    · exact read_ok (fun x hx => hr x hx) hy
    · obtain ⟨y', z, hy', hz, rfl, rfl⟩ := eq_writeAtoms hy
      rw [applySubst_var1, thetaOf_vV, thetaOf_tV]
      refine ⟨?_, bw_factor _ _, bw_factor _ _⟩
      unfold bw; simp [hw y' z hy' hz]
    · exact self_ok _ _ _ hy
  · simp only [rule2, List.mem_append, List.mem_singleton] at hR
    rcases hR with (((hR | hR) | hR) | hR) | hR
    · cases hR
      rw [List.map_map, map_sV]; exact h1
    · exact clAtoms_derive S T (fun c hc => hcl c hc) hR
    · exact absurd hR rel_readAtoms
    · exact absurd hR rel_writeAtoms
    · exact absurd hR rel_selfAtoms

theorem ans_derives {S : A → Prop} (h1 : Derives (prog A) [0] 1 (tup S)) (h2 : IsGoal A S) :
    Derives (prog A) [0] 0 [] := by
  obtain ⟨ν, hcl, hr⟩ := h2
  have hmem : rule3 A ∈ (prog A).rules := mem_rules.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have := Derives.rule _ (thetaOf S S ν) hmem (thetaOf_zero _ _ _)
    (fun y _ => thetaOf_factor _ _ _ _) (fun y α hy => ?_) (fun R ys hR y _ => thetaOf_factor _ _ _ _)
    (fun R ys hR => ?_)
  · simpa [rule3] using this
  · simp only [rule3, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | hy
    · cases hy
    · exact absurd hy eq_clAtoms
    · exact read_ok (fun x hx => hr x hx) hy
  · simp only [rule3, List.mem_append, List.mem_singleton] at hR
    rcases hR with (hR | hR) | hR
    · cases hR
      rw [List.map_map, map_sV]; exact h1
    · exact clAtoms_derive S S (fun c hc => hcl c hc) hR
    · exact absurd hR rel_readAtoms

theorem accepts_iff_sr : Accepts (prog A) [0] ↔ SuccinctReachable A := by
  constructor
  · intro h
    exact (sound_prog _ _ h).2.2 rfl
  · rintro ⟨S, S', hS, hS', hr⟩
    have key : ∀ T, Relation.ReflTransGen (StepRel A) S T → Derives (prog A) [0] 1 (tup T) := by
      intro T hT
      induction hT with
      | refl => exact start_derives hS
      | tail _ h ih => exact step_derives ih h
    exact ans_derives (key S' hr) hS'

theorem isYes_inst [Nonempty A] : IsYes (inst A) ↔ SuccinctReachable A :=
  ⟨fun h => accepts_iff_sr.mp h.2.2, fun h => ⟨wellFormed_prog, linear_prog, accepts_iff_sr.mpr h⟩⟩

end FCD
