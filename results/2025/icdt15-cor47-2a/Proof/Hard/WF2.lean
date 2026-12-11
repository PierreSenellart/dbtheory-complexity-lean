import Proof.Hard.WF

/-!
# Hardness, part 8: the produced structure is well-formed (continued)
-/

namespace HWF

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

@[simp] theorem ix_0 : ix 0 = 0 := rfl
@[simp] theorem ix_1 : ix 1 = 1 := rfl
@[simp] theorem ix_2 : ix 2 = 2 := rfl
@[simp] theorem ix_3 : ix 3 = 3 := rfl

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem idxE_idx (k : IK) (a : A) : Idx (idxE k a) := (idx_iff _).mpr trivial

/-! ### Bits -/

theorem bit_sorts (n i : Out A) (h : Bit n i) : Num n ∧ Idx i := by
  rw [bit_iff] at h
  rw [num_iff, idx_iff]
  revert h
  generalize n.1.1 = τ
  generalize i.1.1 = τ'
  intro h
  cases τ <;> cases τ' <;> simp_all [BitS, OT.isNum, OT.isIdx]

theorem bits_ext (n n' : Out A) (hn : Num n) (hn' : Num n')
    (h : ∀ i : Out A, Idx i → (Bit n i ↔ Bit n' i)) : n = n' := by
  have key : ∀ k a, (BitS n.1.1 n.1.2 (.idx k) (tupN k.np ![a, a, a, a]) ↔
      BitS n'.1.1 n'.1.2 (.idx k) (tupN k.np ![a, a, a, a])) := by
    intro k a
    have := h (idxE k a) (idxE_idx k a)
    rwa [bit_iff, bit_iff] at this
  rw [num_iff] at hn hn'
  obtain ⟨ν, hν⟩ : ∃ ν, n.1.1 = .num ν := by
    revert hn; generalize n.1.1 = τ; intro hn; cases τ <;> simp_all [OT.isNum]
  obtain ⟨ν', hν'⟩ : ∃ ν, n'.1.1 = .num ν := by
    revert hn'; generalize n'.1.1 = τ; intro hn; cases τ <;> simp_all [OT.isNum]
  have k0 := (key (.tb ν) (m0 A)).mp (by rw [hν]; exact Or.inl rfl)
  rw [hν'] at k0
  have hνν : ν = ν' := by
    rcases k0 with h0 | ⟨h0, -⟩ | ⟨h0, -⟩
    · exact IK.tb.inj h0
    · exact absurd h0 (by simp)
    · exact absurd h0 (by simp)
  subst hνν
  apply out_ext (hν.trans hν'.symm)
  intro k hk
  rw [hν] at hk
  simp only [OT.np] at hk
  have hle := np_num_le ν
  have hk2 : k.1 = 0 ∨ k.1 = 1 := by omega
  rcases hk2 with hk2 | hk2
  · have hk0 : k = 0 := Fin.ext hk2
    subst hk0
    have := (key .c0 (n.1.2 0)).mp (by
      rw [hν]; refine Or.inr (Or.inl ⟨rfl, by omega, ?_⟩)
      rw [tupN_lt (by simp [IK.np])]; rfl)
    rw [hν'] at this
    rcases this with h1 | ⟨-, -, h1⟩ | ⟨h1, -⟩
    · exact absurd h1 (by simp)
    · rw [tupN_lt (by simp [IK.np])] at h1; exact h1
    · exact absurd h1 (by simp)
  · have hk1 : k = 1 := Fin.ext hk2
    subst hk1
    have := (key .c1 (n.1.2 1)).mp (by
      rw [hν]; refine Or.inr (Or.inr ⟨rfl, by omega, ?_⟩)
      rw [tupN_lt (by simp [IK.np])]; rfl)
    rw [hν'] at this
    rcases this with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · rw [tupN_lt (by simp [IK.np])] at h1; exact h1

/-! ### Relation symbols -/

theorem rel_sorts (a n : Out A) (h : Rel a n) : (QAtom a ∨ CAtom a ∨ Fct a) ∧ Num n := by
  rw [rel_iff] at h
  rw [qatom_iff, catom_iff, fct_iff, num_iff]
  revert h
  generalize a.1.1 = τ
  generalize n.1.1 = τ'
  intro h
  simp only [RelS] at h
  cases τ <;> simp [relSpec] at h <;> simp [h.1, OT.isQA, OT.isCA, OT.isFct, OT.isNum]

theorem rel_fun (a n n' : Out A) (h : Rel a n) (h' : Rel a n') : n = n' := by
  rw [rel_iff] at h h'
  simp only [RelS] at h h'
  revert h h'
  rcases hs : relSpec a.1.1 with _ | ⟨σ, o⟩
  · intro h; exact h.elim
  · intro h h'
    apply out_ext (h.1.trans h'.1.symm)
    intro k hk
    rw [h.1] at hk
    simp only [OT.np, NK.np] at hk
    rw [h.2 k hk, h'.2 k hk]

theorem symCond_of (a : Out A) (σ : SK) (o : ℕ) (hs : relSpec a.1.1 = some (σ, o)) :
    symCond σ (a.1.2 (ix o)) (a.1.2 (ix (o + 1))) := by
  have hc := (condD_of a).2
  revert hs hc
  generalize a.1.1 = τ
  generalize a.1.2 = w
  intro hs hc
  cases τ <;> simp [relSpec] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> simp only [HSpec.cond] at hc ⊢
  · simpa using hc
  · simpa using hc.1
  · simpa [shift] using hc.2.1
  · simpa using hc.2.1

theorem rel_exists (a : Out A) (ha : QAtom a ∨ CAtom a ∨ Fct a) : ∃ n : Out A, Rel a n := by
  rw [qatom_iff, catom_iff, fct_iff] at ha
  obtain ⟨σ, o, hs⟩ : ∃ σ o, relSpec a.1.1 = some (σ, o) := by
    revert ha; generalize a.1.1 = τ; intro ha
    cases τ <;> simp [OT.isQA, OT.isCA, OT.isFct] at ha <;> simp [relSpec]
  refine ⟨symE σ (a.1.2 (ix o)) (a.1.2 (ix (o + 1))) (symCond_of a σ o hs), ?_⟩
  rw [rel_iff]
  simp only [RelS, hs]
  refine ⟨rfl, fun k hk => ?_⟩
  show tupN σ.np _ k = _
  rw [tupN_lt hk]
  have hle := np_sym_le σ
  have hk2 : k.1 = 0 ∨ k.1 = 1 := by omega
  rcases hk2 with hk2 | hk2
  · have : k = 0 := Fin.ext hk2
    subst this; simp
  · have : k = 1 := Fin.ext hk2
    subst this; simp

end HWF
