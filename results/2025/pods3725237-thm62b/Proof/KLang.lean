import Proof.Corr
import Proof.Shape

/-!
# The language `K`, and a concrete automaton for it
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The words of `K`: `▷ m ◁` with no `▷`, `◁`, poison letter in `m`. -/
def KSet (w : List Lt) : Prop := ∃ m, w = .start :: m ++ [.stop] ∧ ∀ a ∈ m, kInner a = true

section

variable {A : Type}

theorem kNext_two (ℓ : Lt) (j : Fin 3) : kNext 2 ℓ j = false := by
  cases ℓ <;> fin_cases j <;> rfl

theorem kNext_one (ℓ : Lt) (j : Fin 3) :
    kNext 1 ℓ j = true ↔ (j = 1 ∧ kInner ℓ = true) ∨ (j = 2 ∧ ℓ = .stop) := by
  cases ℓ <;> fin_cases j <;> simp [kNext, kInner]

theorem kNext_zero (ℓ : Lt) (j : Fin 3) : kNext 0 ℓ j = true ↔ j = 1 ∧ ℓ = .start := by
  cases ℓ <;> fin_cases j <;> simp [kNext]

theorem reach_K1 (w : List Lt) : ∀ (v : Fin 2 → A) (t : St A (Fin 3)),
    Reach (KNFA A) (1, v) w t →
      (t.1 = 1 ∧ ∀ a ∈ w, kInner a = true) ∨ (t.1 = 2 ∧ ∃ m, w = m ++ [.stop] ∧ ∀ a ∈ m, kInner a = true) := by
  induction w with
  | nil => intro v t h; rw [reach_nil] at h; subst h; simp
  | cons ℓ w ih =>
    intro v t h
    rw [reach_cons] at h
    obtain ⟨s', hs', h⟩ := h
    simp only [KNFA, Set.mem_setOf_eq] at hs'
    rw [kNext_one] at hs'
    rcases hs' with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · rw [show s' = (1, s'.2) from Prod.ext h1 rfl] at h
      rcases ih _ t h with ⟨ht, hw⟩ | ⟨ht, m, rfl, hm⟩
      · left; exact ⟨ht, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact h2; exact hw a ha⟩
      · right; refine ⟨ht, ℓ :: m, rfl, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha; exact h2; exact hm a ha
    · rw [show s' = (2, s'.2) from Prod.ext h1 rfl] at h
      rcases w with _ | ⟨ℓ', w⟩
      · rw [reach_nil] at h; subst h; right; exact ⟨rfl, [], rfl, by simp⟩
      · rw [reach_cons] at h
        obtain ⟨s'', hs'', -⟩ := h
        simp only [KNFA, Set.mem_setOf_eq, kNext_two] at hs''
        exact absurd hs'' (by simp)

theorem reach_K1_fwd (m : List Lt) (hm : ∀ a ∈ m, kInner a = true) (v : Fin 2 → A) :
    Reach (KNFA A) (1, v) m (1, v) := by
  induction m with
  | nil => simp
  | cons ℓ m ih =>
    refine reach_step (m := (1, v)) ?_ (ih fun a ha => hm a (List.mem_cons_of_mem _ ha))
    simp only [KNFA, Set.mem_setOf_eq]
    exact (kNext_one ℓ 1).mpr (Or.inl ⟨rfl, hm ℓ (List.mem_cons_self ..)⟩)

theorem mem_KNFA [Nonempty A] (w : List Lt) : w ∈ (KNFA A).accepts ↔ KSet w := by
  rw [mem_accepts_iff]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    simp only [KNFA, Set.mem_setOf_eq] at hs ht
    rcases w with _ | ⟨ℓ, w⟩
    · rw [reach_nil] at h; subst h; rw [hs] at ht; exact absurd ht (by decide)
    rw [reach_cons] at h
    obtain ⟨s', hs', h⟩ := h
    simp only [KNFA, Set.mem_setOf_eq] at hs'
    rw [hs, kNext_zero] at hs'
    obtain ⟨h1, rfl⟩ := hs'
    rw [show s' = (1, s'.2) from Prod.ext h1 rfl] at h
    rcases reach_K1 w _ t h with ⟨h2, -⟩ | ⟨-, m, rfl, hm⟩
    · rw [ht] at h2; exact absurd h2 (by decide)
    · exact ⟨m, rfl, hm⟩
  · rintro ⟨m, rfl, hm⟩
    let v : Fin 2 → A := fun _ => Classical.arbitrary A
    refine ⟨(0, v), rfl, (2, v), rfl, ?_⟩
    refine reach_step (m := (1, v)) (by simp [KNFA, kNext]) ?_
    exact reach_trans (reach_K1_fwd m hm v) (reach_single.mpr (by simp [KNFA, kNext]))

theorem nil_not_KSet : ¬KSet [] := by
  rintro ⟨m, h, -⟩; simp at h

/-- A concrete automaton for `K`. -/
def Kd : Problem.NFAData :=
  ⟨[(0, 0, 1), (1, 2, 1), (1, 3, 1), (1, 6, 1), (1, 7, 1), (1, 8, 1), (1, 9, 1), (1, 1, 2)],
    [0], [2]⟩

theorem Kd_lang [Nonempty A] : Kd.lang 10 = (comap (KNFA A)).accepts := by
  refine (Spec.accepts_eq_of_sim (comap (KNFA A)) (Kd.toNFA 10) (fun s => s.1.val)
    (fun s c => ?_) ?_ (fun s => ?_)).symm
  · ext t
    obtain ⟨i, v⟩ := s
    simp only [Problem.NFAData.toNFA, comap, KNFA, Set.mem_setOf_eq, Set.mem_image, Prod.exists]
    have hA : Nonempty (Fin 2 → A) := inferInstance
    constructor
    · intro h
      fin_cases i <;> fin_cases c <;> simp [Kd] at h <;> subst h <;>
        first
          | exact ⟨1, Classical.arbitrary _, by decide, rfl⟩
          | exact ⟨2, Classical.arbitrary _, by decide, rfl⟩
    · rintro ⟨j, v', hj, rfl⟩
      fin_cases i <;> fin_cases c <;> fin_cases j <;> simp_all [Kd, kNext, kInner, Lt.ofFin] <;> decide
  · ext t
    simp only [Problem.NFAData.toNFA, comap, KNFA, Set.mem_setOf_eq, Set.mem_image, Prod.exists]
    constructor
    · intro h
      simp [Kd] at h
      subst h
      exact ⟨0, Classical.arbitrary _, rfl, rfl⟩
    · rintro ⟨j, v', rfl, rfl⟩
      simp [Kd]
  · obtain ⟨i, v⟩ := s
    simp only [Problem.NFAData.toNFA, comap, KNFA, Set.mem_setOf_eq]
    fin_cases i <;> simp [Kd]

end

end Proof
