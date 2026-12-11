import Proof.Bool

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Canon

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- The canonical addition relation. -/
def cPlus (x y z : A) : Prop := idx e x + idx e y = idx e z

/-- The canonical run index relation. -/
def cIx (q c : A) : Prop := RunTok q ∧ idx e c = lastKey (kk e q)

theorem cPlus_pin : PlusPin (cPlus e) := by
  intro x y z
  unfold cPlus
  simp only [isMin_iff e, succ_iff e]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (idx e y) with h0 | hpos
    · left; exact ⟨h0, idx_inj e (by omega)⟩
    · right
      obtain ⟨y', hy'⟩ := exists_idx e (idx e y - 1) (by have := idx_lt_card e y; omega)
      obtain ⟨z', hz'⟩ := exists_idx e (idx e z - 1) (by have := idx_lt_card e z; omega)
      exact ⟨y', z', by omega, by omega, by omega⟩
  · rintro (⟨h0, rfl⟩ | ⟨y', z', h1, h2, h3⟩) <;> omega

theorem cIx_pin : IxPin (cIx e) := by
  intro q c
  unfold cIx
  by_cases hq : RunTok q
  · simp only [hq, true_and]
    obtain ⟨q', hq'0, hq'1⟩ := prev_start e q (ti_pos_of_run e q hq)
    have hp : PrevTok q' q := (prevTok_iff e q' q hq.1).mpr ⟨hq'0, hq'1⟩
    obtain ⟨hS, hS'⟩ := run_prev e q q' hq hp
    rcases Nat.eq_zero_or_pos (lastKey (kk e q)) with h0 | hpos
    · have hno : ¬ ∃ q'', PrevTok q'' q ∧ SameK q'' q := by
        rintro ⟨q'', h1, h2⟩
        rw [prevTok_unique (e := e) q q'' q' hq.1 h1 hp] at h2
        have := hS.mp h2; omega
      simp only [hno, not_false_eq_true, true_and, isMin_iff e, h0]
      constructor
      · exact Or.inr
      · rintro (⟨q'', h1, h2, -⟩ | h)
        · exact absurd ⟨q'', h1, h2⟩ hno
        · exact h
    · have hsk := hS.mpr hpos
      obtain ⟨hrq', hlk⟩ := hS' hsk
      have hex : ∃ q'', PrevTok q'' q ∧ SameK q'' q := ⟨q', hp, hsk⟩
      simp only [hex, not_true_eq_false, false_and, or_false]
      constructor
      · intro hc
        obtain ⟨c', hc'⟩ := exists_idx e (lastKey (kk e q) - 1)
          (by have := idx_lt_card e c; omega)
        exact ⟨q', hp, hsk, c', ⟨hrq', by omega⟩, by rw [succ_iff e]; omega⟩
      · rintro ⟨q'', h1, h2, c', ⟨-, hc'⟩, hsucc⟩
        rw [prevTok_unique (e := e) q q'' q' hq.1 h1 hp] at hc'
        rw [succ_iff e] at hsucc
        omega
  · simp [hq]

end Canon

end FCD
