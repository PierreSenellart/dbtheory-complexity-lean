import Proof.Pattern

/-!
# The Boolean query on bipartite databases, and their validity
-/

namespace Problem

open Finset

theorem Param.qb_eq_zero_iff (P : Param) (E : Finset Fact) :
    P.qb E = 0 ↔ P.query.answers E = ∅ := by
  simp only [Param.qb, Param.bag, Multiset.map_eq_zero, Finset.val_eq_zero]
  split_ifs with h <;> simp [h]

namespace BInput

variable (P : Param) (pt : Pattern P.query) (b : BInput)

/-- **The Boolean query on a bipartite database** holds exactly when some edge has both its
endpoints present. -/
theorem answers_nonempty_iff {E : Finset Fact} (hE : E ⊆ b.db pt)
    (hx : (b.inst pt).exo.toFinset ⊆ E) :
    (P.query.answers E).Nonempty ↔ ∃ e ∈ b.edges, pt.Rf e.1 ∈ E ∧ pt.Tf e.2 ∈ E := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨h, hh, -⟩ := (mem_answers_iff P.query_safe E t).1 ht
    obtain ⟨e, he, hagree⟩ := b.hom_eq pt rfl hE hh
    refine ⟨e, he, ?_, ?_⟩
    · have : pt.ax.ground h = pt.ax.ground (pt.g e.1 e.2) :=
        Atom.ground_congr fun z hz => hagree z (mem_bodyVars_iff.2 ⟨_, pt.ax_mem, hz⟩)
      rw [← pt.ax_ground_g e.1 e.2, ← this]
      exact hh _ pt.ax_mem
    · have : pt.ay.ground h = pt.ay.ground (pt.g e.1 e.2) :=
        Atom.ground_congr fun z hz => hagree z (mem_bodyVars_iff.2 ⟨_, pt.ay_mem, hz⟩)
      rw [← pt.ay_ground_g e.1 e.2, ← this]
      exact hh _ pt.ay_mem
  · rintro ⟨e, he, hR, hT⟩
    refine ⟨P.query.head.map (pt.g e.1 e.2), (mem_answers_iff P.query_safe E _).2
      ⟨pt.g e.1 e.2, fun a ha => ?_, rfl⟩⟩
    by_cases hax : a = pt.ax
    · subst hax; rwa [pt.ax_ground_g]
    by_cases hay : a = pt.ay
    · subst hay; rwa [pt.ay_ground_g]
    refine hx (List.mem_toFinset.2 ?_)
    simp only [inst, List.mem_cons]
    exact Or.inr (pt.mem_edgeFacts.2 ⟨a, pt.mem_others.2 ⟨ha, hax, hay⟩, e, he, rfl⟩)

theorem qb_eq {E : Finset Fact} (hE : E ⊆ b.db pt) (hx : (b.inst pt).exo.toFinset ⊆ E) :
    P.qb E = if ∃ e ∈ b.edges, pt.Rf e.1 ∈ E ∧ pt.Tf e.2 ∈ E then 1 else 0 := by
  have hiff := b.answers_nonempty_iff P pt hE hx
  by_cases h : (P.query.answers E).Nonempty
  · rw [if_pos (hiff.1 h)]
    by_contra hne
    have h0 : P.qb E = 0 := by
      simp only [Param.qb] at hne ⊢
      split_ifs at hne ⊢ with hb <;> simp_all
    exact h.ne_empty ((P.qb_eq_zero_iff E).1 h0)
  · rw [if_neg (fun h' => h (hiff.2 h')), P.qb_eq_zero_iff E]
    exact Finset.not_nonempty_iff_eq_empty.1 h

theorem Rf_ne_Tf (u w : ℚ) : pt.Rf u ≠ pt.Tf w := fun h =>
  pt.ax_ne_ay (P.atom_eq_of_rel_eq pt.ax_mem pt.ay_mem (congrArg Fact.rel h))

theorem valid (hx0 : b.x0 ∉ b.xs) : (b.inst pt).Valid P := by
  refine ⟨fun F hF => ?_, fun F hF hF' => ?_, by simp [inst]⟩
  · have hF' : F ∈ (b.inst pt).endo ++ (b.inst pt).exo := by
      simp only [List.mem_append, List.mem_singleton] at hF
      rcases hF with (h | h) | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
      · subst h; simp [inst]
    obtain ⟨β, hβ, u, w, rfl, -⟩ := b.exists_ground pt hF'
    simpa [Fact.Over, Atom.ground] using P.query_over β hβ
  · simp only [inst, List.mem_append, List.mem_map, List.mem_cons] at hF hF'
    rcases hF with ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases hF' with h | h
      · exact hx0 (pt.Rf_injective h ▸ hu)
      · obtain ⟨β, hβ, e, -, he⟩ := pt.mem_edgeFacts.1 h
        have hβ' := pt.mem_others.1 hβ
        exact hβ'.2.1 (P.atom_eq_of_rel_eq hβ'.1 pt.ax_mem (congrArg Fact.rel he).symm)
    · rcases hF' with h | h
      · exact Rf_ne_Tf P pt _ _ h.symm
      · obtain ⟨β, hβ, e, -, he⟩ := pt.mem_edgeFacts.1 h
        have hβ' := pt.mem_others.1 hβ
        exact hβ'.2.2 (P.atom_eq_of_rel_eq hβ'.1 pt.ay_mem (congrArg Fact.rel he).symm)

/-- Answers on a subset of the bipartite database come from edges. -/
theorem answers_subset {E : Finset Fact} (hE : E ⊆ b.db pt) :
    P.query.answers E ⊆ b.edges.toFinset.image fun e => P.query.head.map (pt.g e.1 e.2) := by
  intro t ht
  obtain ⟨h, hh, rfl⟩ := (mem_answers_iff P.query_safe E t).1 ht
  obtain ⟨e, he, hagree⟩ := b.hom_eq pt rfl hE hh
  refine Finset.mem_image.2 ⟨e, List.mem_toFinset.2 he, ?_⟩
  refine List.map_congr_left fun z hz => (hagree z ?_).symm
  exact mem_bodyVars_iff.2 (P.query_safe z hz)

end BInput

end Problem
