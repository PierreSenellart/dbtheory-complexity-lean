import Proof.PosCrit

/-!
# The complement of the problem, position by position
-/

namespace Spec

open Problem

/-- The no-instances of the problem, position by position. -/
def NotYesPos (b : ℕ) (w : List Sym) : Prop :=
  ¬ WFPos w ∨ NumExPos w b ∨ (WFPos w ∧ ∃ m ≤ b, ∃ ps : Fin m → ℕ,
    (∀ i, w[ps i]? = some .pos) ∧ (UnsafePos w ps ∨ ∃ n, w[n]? = some .neg ∧ CritPos w ps n))

theorem not_isYes_parse_iff (b : ℕ) (w : List Sym) : ¬ IsYes b (parse w) ↔ NotYesPos b w := by
  rw [not_isYes_iff, wf_iff, lt_numEx_iff]
  unfold NotYesPos
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun hwf => ?_))
  constructor
  · rintro ⟨m, hm, es, hes, h⟩
    choose ps hps hpe using fun i => (mem_parse_pos w (es i)).mp (hes i)
    have hes' : es = fun i => exAt w (ps i) := funext hpe
    subst hes'
    refine ⟨m, hm, ps, hps, ?_⟩
    rcases h with h | ⟨e, he, h⟩
    · exact Or.inl ((unsafe_iff hwf hps).mp h)
    · obtain ⟨n, hn, rfl⟩ := (mem_parse_neg w e).mp he
      exact Or.inr ⟨n, hn, critPos_of_crit hwf hps hn h⟩
  · rintro ⟨m, hm, ps, hps, h⟩
    refine ⟨m, hm, fun i => exAt w (ps i), fun i => (mem_parse_pos w _).mpr ⟨ps i, hps i, rfl⟩, ?_⟩
    rcases h with h | ⟨n, hn, h⟩
    · exact Or.inl ((unsafe_iff hwf hps).mpr h)
    · exact Or.inr ⟨exAt w n, (mem_parse_neg w _).mpr ⟨n, hn, rfl⟩, crit_of_critPos hwf hps hn h⟩

end Spec
