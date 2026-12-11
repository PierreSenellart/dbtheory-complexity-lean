import Proof.Sem
import DescriptiveComplexity.Problems.Hamilton

/-! # Bijective closed walks from the least vertex are Hamilton circuits -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem DescriptiveComplexity

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

theorem enum_symm_bot : (((enum A).symm (bot A)) : ℕ) = 0 := by
  have h : (enum A).symm (bot A) ≤ (enum A).symm (enum A ⟨0, Fintype.card_pos⟩) :=
    (enum A).symm.monotone (bot_le _)
  simp only [OrderIso.symm_apply_apply] at h
  have : ((enum A).symm (bot A) : ℕ) ≤ 0 := h
  omega

theorem isSucc_enum (i j : Fin (Fintype.card A)) :
    IsSucc (enum A i) (enum A j) ↔ (j : ℕ) = i + 1 := by
  unfold IsSucc
  simp only [OrderIso.lt_iff_lt]
  constructor
  · rintro ⟨hij, hb⟩
    by_contra hne
    have hlt : (i : ℕ) + 1 < j := by
      have : (i : ℕ) < j := hij
      omega
    apply hb (enum A ⟨i + 1, by omega⟩)
    simp only [OrderIso.lt_iff_lt, Fin.lt_def]
    omega
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun z hz => ?_⟩
    obtain ⟨k, rfl⟩ := (enum A).surjective z
    simp only [OrderIso.lt_iff_lt, Fin.lt_def] at hz
    omega

theorem isSucc_iff (v w : A) :
    IsSucc v w ↔ (((enum A).symm w) : ℕ) = (enum A).symm v + 1 := by
  rw [← isSucc_enum]
  simp

theorem noSucc_iff (v : A) :
    (∀ w, ¬IsSucc v w) ↔ (((enum A).symm v) : ℕ) + 1 = Fintype.card A := by
  constructor
  · intro h
    by_contra hne
    have hlt : (((enum A).symm v) : ℕ) + 1 < Fintype.card A := by
      have := ((enum A).symm v).2
      omega
    apply h (enum A ⟨_, hlt⟩)
    rw [isSucc_iff]
    simp
  · intro h w hw
    rw [isSucc_iff] at hw
    have := ((enum A).symm w).2
    omega

theorem good_iff_tour : (∃ g, Good R g ∧ Function.Bijective g) ↔ TourOn R := by
  rw [tourOn_iff_enum]
  constructor
  · rintro ⟨g, hg, hb⟩
    refine ⟨Fintype.card A, (enum A).toEquiv.trans (Equiv.ofBijective g hb), fun i => ?_⟩
    show R (g (enum A i)) (g (enum A (nextIdx i)))
    by_cases hi : (i : ℕ) + 1 < Fintype.card A
    · have hn : (nextIdx i : ℕ) = i + 1 := by
        simp [nextIdx, Nat.mod_eq_of_lt hi]
      apply hg.2.1
      rw [isSucc_enum, hn]
    · have hn : (nextIdx i : ℕ) = 0 := by
        have : (i : ℕ) + 1 = Fintype.card A := by have := i.2; omega
        simp [nextIdx, this]
      have h0 : enum A (nextIdx i) = bot A := by
        apply (enum A).symm.injective
        apply Fin.ext
        rw [OrderIso.symm_apply_apply, hn, enum_symm_bot]
      rw [h0, hg.1]
      apply hg.2.2
      rw [noSucc_iff]
      simp only [OrderIso.symm_apply_apply]
      have := i.2
      omega
  · rintro ⟨m, f, hf⟩
    have hm : m = Fintype.card A := by simpa using Fintype.card_congr f
    have hmpos : 0 < m := hm ▸ Fintype.card_pos
    have hkm : ((f.symm (bot A)) : ℕ) < m := (f.symm (bot A)).2
    let rot : ℕ → Fin m := fun i => ⟨(i + (f.symm (bot A) : ℕ)) % m, Nat.mod_lt _ hmpos⟩
    let g : A → A := fun a => f (rot ((enum A).symm a))
    have hginj : Function.Injective g := by
      intro a b h
      have h' := congrArg Fin.val (f.injective h)
      simp only [rot] at h'
      have := Nat.ModEq.add_right_cancel' _ h'
      have ha := ((enum A).symm a).2
      have hb := ((enum A).symm b).2
      exact (enum A).symm.injective (Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)))
    refine ⟨g, ⟨?_, fun v w hvw => ?_, fun v hv => ?_⟩, Finite.injective_iff_bijective.mp hginj⟩
    · have : rot ((enum A).symm (bot A)) = f.symm (bot A) := by
        apply Fin.ext
        simp only [rot, enum_symm_bot, zero_add, Nat.mod_eq_of_lt hkm]
      simp only [g, this, Equiv.apply_symm_apply]
    · rw [isSucc_iff] at hvw
      have := hf (rot ((enum A).symm v))
      have hn : nextIdx (rot ((enum A).symm v)) = rot ((enum A).symm w) := by
        apply Fin.ext
        simp only [rot, nextIdx, hvw]
        rw [Nat.mod_add_mod]
        congr 1
        ring
      rw [hn] at this
      exact this
    · rw [noSucc_iff] at hv
      have := hf (rot ((enum A).symm v))
      have hn : nextIdx (rot ((enum A).symm v)) = f.symm (bot A) := by
        apply Fin.ext
        simp only [rot, nextIdx]
        rw [Nat.mod_add_mod, show ((enum A).symm v : ℕ) + (f.symm (bot A) : ℕ) + 1 =
          m + (f.symm (bot A) : ℕ) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hkm]
      rw [hn, Equiv.apply_symm_apply] at this
      exact this

end Proof
