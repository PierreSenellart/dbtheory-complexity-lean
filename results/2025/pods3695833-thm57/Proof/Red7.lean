import Proof.Red6

/-!
# The threshold and the marks of the interpreted structure
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Thr

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem num_enum (j : Fin (NP A)) :
    DVNum (enum j) ↔ ((j : ℕ) = 0 ∨ nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j)) := by
  rw [num_iff]
  have key : (∃ g r, tg (enum j) = Tg.ps g r ∧ numS g r (cw (enum j))) ↔
      numS ⟨(dec (Fintype.card A) j).1, (dec_bounds j j.2 card_pos').1⟩
        ⟨(dec (Fintype.card A) j).2.2.2, (dec_bounds j j.2 card_pos').2.2.2⟩ (cw (enum j)) := by
    constructor
    · rintro ⟨g, r, h1, h2⟩; rw [tg_enum] at h1; simp only [Tg.ps.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1; exact h2
    · intro h; exact ⟨_, _, tg_enum j, h⟩
  rw [key, hpos00]
  obtain ⟨e0, e1⟩ := ix_cw_enum j
  have hE0 : SSElem (cw (enum j) 0) ↔ (dec (Fintype.card A) j).2.1 ∈ EE A := by rw [← e0, mem_EE]
  have hF0 : SSFam (cw (enum j) 0) ↔ (dec (Fintype.card A) j).2.1 ∈ FF A := by rw [← e0, mem_FF]
  have hF1 : SSFam (cw (enum j) 1) ↔ (dec (Fintype.card A) j).2.2.1 ∈ FF A := by rw [← e1, mem_FF]
  have hM : SSMem (cw (enum j) 0) (cw (enum j) 1) ↔ MM A (dec (Fintype.card A) j).2.1 (dec (Fintype.card A) j).2.2.1 := by
    rw [← e0, ← e1, MM_iff]
  have hm0 : (∀ a, cw (enum j) 0 ≤ a) ↔ (dec (Fintype.card A) j).2.1 = 0 := by rw [min_iff, e0]
  have hm1 : (∀ a, cw (enum j) 1 ≤ a) ↔ (dec (Fintype.card A) j).2.2.1 = 0 := by rw [min_iff, e1]
  unfold numS nodeKind
  simp only [fin8_eq, fin4_eq, hE0, hF0, hF1, hM, hm0, hm1]
  generalize (dec (Fintype.card A) ↑j).1 = G
  generalize (dec (Fintype.card A) ↑j).2.2.2 = R
  generalize (dec (Fintype.card A) ↑j).2.1 = a
  generalize (dec (Fintype.card A) ↑j).2.2.1 = b
  simp only [show ((0 : Fin 8) : ℕ) = 0 from rfl, show ((1 : Fin 8) : ℕ) = 1 from rfl,
    show ((2 : Fin 8) : ℕ) = 2 from rfl, show ((3 : Fin 8) : ℕ) = 3 from rfl,
    show ((4 : Fin 8) : ℕ) = 4 from rfl, show ((5 : Fin 8) : ℕ) = 5 from rfl,
    show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1 | h1, h2, h3, h4⟩ |
      ⟨h1 | h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, h3, h4, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h4, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, h2, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, h4, h2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3, h4, h2⟩)))))
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, h4, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h3, h4, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h1, h3, h4, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h1, h3, h4, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h1, h4, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr h1, h4, h2, h3⟩)))

open Classical in
theorem Pw_thr :
    Pw (S0 A) + 1 = ∑ i ∈ (Finset.range (NP A)).filter
      (fun j => j = 0 ∨ nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j)), 2 ^ i := by
  classical
  have hn := card_pos' (A := A)
  have hI : ∀ f : ℕ, Choice (({0, 1} : Finset ℕ)) := fun _ => choice_full
  have hne : (S0 A).Nonempty := (chain_props _ 1 {0} (valid_top hn EE_lt FF_lt hI hI) (by simp)
    (by intro x hx; simp at hx; subst hx; positivity)).1
  set M := max (bnd (S0 A)) (NP A)
  rw [Pw_nodes' hne (le_max_left _ _ : bnd (S0 A) ≤ M)]
  have hNP : 1 ≤ NP A := by unfold NP; nlinarith
  rw [← Finset.sum_Ico_consecutive _ hNP (le_max_right _ _ : NP A ≤ M)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (NP A) M)]
  · rw [add_zero]
    have h1 : ∀ j ∈ Finset.Ico 1 (NP A), nodes (S0 A) j * 2 ^ j =
        if nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j) then 2 ^ j else 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      unfold S0
      rw [nodes_inst_dec hn EE_lt FF_lt hI hI hj.1]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hsplit : (Finset.range (NP A)).filter (fun j => j = 0 ∨ nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j)) =
        insert 0 ((Finset.Ico 1 (NP A)).filter (fun j => nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl h2
        · rcases Nat.eq_zero_or_pos j with h | h
          · exact Or.inl h
          · exact Or.inr ⟨⟨h, h1⟩, h2⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨hNP, Or.inl rfl⟩
        · exact ⟨h2, Or.inr h3⟩
    rw [hsplit, Finset.sum_insert (by simp)]
    simp; ring
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have hj1 : 1 ≤ j := le_trans hNP hj.1
    unfold S0
    rw [nodes_inst_dec hn EE_lt FF_lt hI hI hj1]
    rw [if_neg]; · simp
    have : 8 ≤ (dec (Fintype.card A) j).1 := by
      unfold dec NP at *
      set n := Fintype.card A
      have : 8 * n * n ≤ j / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith [hj.1]
      have : 8 * n ≤ j / 4 / n := by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    unfold nodeKind; omega

open Classical in
theorem numOf_eq : numOf (B A) = Pw (S0 A) + 1 := by
  unfold numOf
  rw [binNum_eq _ ((Finset.range (NP A)).filter
      (fun j => j = 0 ∨ nodeKind (EE A) (FF A) (MM A) (dec (Fintype.card A) j)))
    (by intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; exact hi.1) (fun j => by
    rw [num_enum j]; simp only [Finset.mem_filter, Finset.mem_range]; simp [j.2]), Pw_thr]

theorem denOf_eq : denOf (B A) = 1 := by
  unfold denOf
  have : ∀ j : Fin (NP A), DVDen (enum j) ↔ (j : ℕ) ∈ ({0} : Finset ℕ) := by
    intro j
    rw [den_iff, Finset.mem_singleton, hpos00]
    constructor
    · rintro ⟨g, r, h1, h2, h3, h4, h5⟩
      rw [tg_enum] at h1; simp only [Tg.ps.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [fin8_eq, fin4_eq] at h2 h3
      exact ⟨h2, h4, h5, h3⟩
    · rintro ⟨h2, h4, h5, h3⟩
      exact ⟨_, _, tg_enum j, by rw [fin8_eq]; exact h2, by rw [fin4_eq]; exact h3, h4, h5⟩
  rw [binNum_eq _ {0} (by intro i hi; simp at hi; subst hi; unfold NP; have := card_pos' (A := A); nlinarith) this]
  simp

end Thr

end Proof.Red
