import Proof.TMRun

/-! # Local correctness of the windows -/

namespace Proof

open DescriptiveComplexity

namespace TMP

noncomputable section

open Classical

variable {A : Type} {M : TMData A} (C : Ctx M)

namespace Ctx

theorem rowLab_c1 (c : Config A) (r : ℕ) (s q : A) (h : C.rowLab c r = .c1 s q) :
    2 ≤ r ∧ ∃ hr : r - 2 < C.posL.length, C.posL[r - 2] = c.head ∧ s = c.tape c.head ∧
      q = c.state := by
  unfold rowLab at h
  split_ifs at h with h2
  split at h
  · rename_i p hp
    unfold labOf at h
    split_ifs at h with hh
    cases h
    obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    exact ⟨by omega, hr, hh.symm, by rw [hh], rfl⟩
  · cases h

theorem rowLab_ne_sep (c : Config A) (r : ℕ) (h2 : 2 ≤ r) (hr : r - 2 < C.posL.length) :
    C.rowLab c r ≠ .sep := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 2 := ⟨r - 2, by omega⟩
  rw [C.rowLab_cell c i (by simpa using hr)]
  unfold labOf; split_ifs <;> simp

theorem labOf_head (c : Config A) : labOf c c.head = .c1 (c.tape c.head) c.state := by
  simp [labOf]

theorem labOf_ne {c : Config A} {p : A} (h : c.head ≠ p) : labOf c p = .c0 (c.tape p) := by
  simp [labOf, h]

end Ctx

variable (hwf : M.WellFormed) (hdet : M.Deterministic)
include hwf hdet

/-- **The window is correct**: the label one row later is the successor of the window. -/
theorem core (c : Config A) (hh : M.Posn c.head) (i : ℕ) (hi : i < C.posL.length) :
    Succ3 M (C.rowLab c (i + 1)) (C.rowLab c (i + 2)) (C.rowLab c (i + 3))
      (C.rowLab (nxt M c) (i + 2)) := by
  have hlin := hwf.1
  obtain ⟨ih, hih, hhd⟩ := C.exists_idx hh
  rw [C.rowLab_cell c i hi, C.rowLab_cell _ i hi]
  -- facts about the neighbours
  have hleft_c1 : ∀ s q, C.rowLab c (i + 1) = .c1 s q →
      1 ≤ i ∧ ∃ h : i - 1 < C.posL.length, C.posL[i - 1] = c.head ∧ s = c.tape c.head ∧
        q = c.state := by
    intro s q h
    obtain ⟨h2, hr, h3⟩ := C.rowLab_c1 c _ s q h
    exact ⟨by omega, by simpa using hr, by simpa using h3⟩
  have hright_c1 : ∀ s q, C.rowLab c (i + 3) = .c1 s q →
      ∃ h : i + 1 < C.posL.length, C.posL[i + 1] = c.head ∧ s = c.tape c.head ∧
        q = c.state := by
    intro s q h
    obtain ⟨h2, hr, h3⟩ := C.rowLab_c1 c _ s q h
    exact ⟨by simpa using hr, by simpa using h3⟩
  have hleft_ne : 1 ≤ i → C.rowLab c (i + 1) ≠ .sep := fun h =>
    C.rowLab_ne_sep c _ (by omega) (by omega)
  have hright_ne : i + 1 < C.posL.length → C.rowLab c (i + 3) ≠ .sep := fun h =>
    C.rowLab_ne_sep c _ (by omega) (by omega)
  have hleft_sep : i = 0 → C.rowLab c (i + 1) = .sep := fun h =>
    C.rowLab_small c _ (by omega)
  have hright_sep : C.posL.length ≤ i + 1 → C.rowLab c (i + 3) = .sep := fun h =>
    C.rowLab_out c (i + 1) h
  have hleft_get : ∀ h1 : 1 ≤ i, C.rowLab c (i + 1) =
      Ctx.labOf c (C.posL[i - 1]'(by omega)) := by
    intro h1
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simpa using C.rowLab_cell c k (by omega)
  have hright_get : ∀ h1 : i + 1 < C.posL.length, C.rowLab c (i + 3) =
      Ctx.labOf c (C.posL[i + 1]) := fun h1 => C.rowLab_cell c (i + 1) h1
  by_cases hstep : ∃ c', M.Step c c'
  · -- the machine moves
    have hn : M.Step c (nxt M c) := by
      rw [nxt, dif_pos hstep]; exact Classical.choose_spec hstep
    set c' := nxt M c with hc'
    obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hframe, hmove⟩ := hn
    have hhead_ne : c'.head ≠ c.head := by
      rcases hmove with ⟨-, -, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩
      · exact Ne.symm h
      · exact h
    -- a transition read off a neighbour is `τ`
    have hτR : ∀ q' w, MvR M c.state (c.tape c.head) q' w → M.Right τ := by
      rintro q' w ⟨τ', ht', hs', hr', -, -, hR⟩
      rw [hdet.2.1 τ τ' _ _ htr ht' hsrc hs' hrd hr']; exact hR
    have hτL : ∀ q' w, MvL M c.state (c.tape c.head) q' w → ¬ M.Right τ := by
      rintro q' w ⟨τ', ht', hs', hr', -, -, hR⟩
      rw [hdet.2.1 τ τ' _ _ htr ht' hsrc hs' hrd hr']; exact hR
    by_cases hp : C.posL[i] = c.head
    · -- the head cell
      have hii : ih = i := C.getElem_inj hih hi (hhd.trans hp.symm)
      subst hii
      rw [hp, Ctx.labOf_head, Ctx.labOf_ne hhead_ne]
      refine Or.inl ⟨c'.tape c.head, ⟨c'.state, ?_⟩, rfl⟩
      rcases hmove with ⟨hR, hs⟩ | ⟨hR, hs⟩
      · refine Or.inl ⟨⟨τ, htr, hsrc, hrd, hdst, hwr, hR⟩, hright_ne ?_⟩
        obtain ⟨j, hj, e1, -⟩ := (C.succPos_iff hlin _ _).mp hs
        have := C.getElem_inj (by omega) hih (e1.trans hhd.symm)
        omega
      · refine Or.inr ⟨⟨τ, htr, hsrc, hrd, hdst, hwr, hR⟩, hleft_ne ?_⟩
        obtain ⟨j, hj, -, e2⟩ := (C.succPos_iff hlin _ _).mp hs
        have := C.getElem_inj hj hih (e2.trans hhd.symm)
        omega
    · rw [Ctx.labOf_ne (Ne.symm hp)]
      by_cases hp' : C.posL[i] = c'.head
      · rw [hp', Ctx.labOf_head]
        rw [hframe _ (hp' ▸ hp)]
        rcases hmove with ⟨hR, hs⟩ | ⟨hR, hs⟩
        · obtain ⟨j, hj, e1, e2⟩ := (C.succPos_iff hlin _ _).mp hs
          have hji : j + 1 = i := C.getElem_inj hj hi (e2.trans hp'.symm)
          have hl := hleft_get (by omega)
          refine Or.inl ⟨c'.state, ⟨c.tape c.head, c.state, c'.tape c.head, ?_,
            ⟨τ, htr, hsrc, hrd, hdst, hwr, hR⟩⟩, rfl⟩
          rw [hl]
          have : C.posL[i - 1]'(by omega) = c.head := by
            rw [← e1]; congr 1; omega
          rw [this, Ctx.labOf_head]
        · obtain ⟨j, hj, e1, e2⟩ := (C.succPos_iff hlin _ _).mp hs
          have hji : j = i := C.getElem_inj (by omega) hi (e1.trans hp'.symm)
          subst hji
          refine Or.inr (Or.inl ⟨?_, c'.state, ⟨c.tape c.head, c.state, c'.tape c.head, ?_,
            ⟨τ, htr, hsrc, hrd, hdst, hwr, hR⟩⟩, rfl⟩)
          · rintro ⟨q', s', q'', w', hl, -⟩
            obtain ⟨h1, h2, h3, -⟩ := hleft_c1 _ _ hl
            have := C.getElem_inj h2 hj (h3.trans e2.symm)
            omega
          · rw [hright_get hj, e2, Ctx.labOf_head]
      · rw [Ctx.labOf_ne (Ne.symm hp'), hframe _ hp]
        refine Or.inr (Or.inr ⟨?_, ?_, rfl⟩)
        · rintro ⟨q', s', q'', w', hl, hm⟩
          obtain ⟨h1, h2, h3, rfl, rfl⟩ := hleft_c1 _ _ hl
          have hR := hτR _ _ hm
          rcases hmove with ⟨-, hs⟩ | ⟨hR', -⟩
          · obtain ⟨j, hj, e1, e2⟩ := (C.succPos_iff hlin _ _).mp hs
            have := C.getElem_inj (by omega) h2 (e1.trans h3.symm)
            apply hp'
            rw [← e2]; congr 1; omega
          · exact hR' hR
        · rintro ⟨q', s', q'', w', hr, hm⟩
          obtain ⟨h2, h3, rfl, rfl⟩ := hright_c1 _ _ hr
          have hR := hτL _ _ hm
          rcases hmove with ⟨hR', -⟩ | ⟨-, hs⟩
          · exact hR hR'
          · obtain ⟨j, hj, e1, e2⟩ := (C.succPos_iff hlin _ _).mp hs
            have := C.getElem_inj (by omega) h2 (e2.trans h3.symm)
            apply hp'
            rw [← e1]; congr 1; omega
  · -- the machine is stuck: the configuration repeats
    have hn : nxt M c = c := by rw [nxt, dif_neg hstep]
    rw [hn]
    by_cases hp : C.posL[i] = c.head
    · have hii : ih = i := C.getElem_inj hih hi (hhd.trans hp.symm)
      subst hii
      rw [hp, Ctx.labOf_head]
      refine Or.inr ⟨?_, rfl⟩
      rintro ⟨w, q', ⟨hm, hne⟩ | ⟨hm, hne⟩⟩
      · have h1 : ih + 1 < C.posL.length := by
          by_contra h; exact hne (hright_sep (by omega))
        exact hstep ⟨_, mkStepR hm ((C.succPos_iff hlin _ _).mpr ⟨ih, h1, hhd, rfl⟩)⟩
      · have h1 : 1 ≤ ih := by
          by_contra h; exact hne (hleft_sep (by omega))
        exact hstep ⟨_, mkStepL hm ((C.succPos_iff hlin _ _).mpr ⟨ih - 1, by omega,
          rfl, by rw [← hhd]; congr 1; omega⟩)⟩
    · rw [Ctx.labOf_ne (Ne.symm hp)]
      refine Or.inr (Or.inr ⟨?_, ?_, rfl⟩)
      · rintro ⟨q', s', q'', w', hl, hm⟩
        obtain ⟨h1, h2, h3, rfl, rfl⟩ := hleft_c1 _ _ hl
        exact hstep ⟨_, mkStepR hm ((C.succPos_iff hlin _ _).mpr ⟨i - 1, by omega, h3,
          by congr 1 <;> omega⟩)⟩
      · rintro ⟨q', s', q'', w', hr, hm⟩
        obtain ⟨h2, h3, rfl, rfl⟩ := hright_c1 _ _ hr
        exact hstep ⟨_, mkStepL hm ((C.succPos_iff hlin _ _).mpr ⟨i, h2, rfl, h3⟩)⟩

end

end TMP

end Proof
