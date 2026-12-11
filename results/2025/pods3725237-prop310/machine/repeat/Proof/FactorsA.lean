import Proof.Patterns

/-!
# Factors of encoded words: counter, horizontal, initial-head and structure errors
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

section Block

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

lemma encW_block {b i : ℕ} (hb : b < B) (hi : i ≤ m) :
    (encW m B β ls).getD (1 + b * (m + 1) + i) 0 =
      if i < m then bitC k St i (β b i) else code k St (ls b) := by
  split_ifs with h
  · exact encW_bit m B β ls hb h
  · rw [show i = m by omega]; exact encW_letter m B β ls hb

lemma pos_next (b m i : ℕ) : 1 + b * (m + 1) + (m + 1 + i) = 1 + (b + 1) * (m + 1) + i := by ring

/-- The block after `b` exists if a bit of it is read. -/
lemma next_of_bit {b r : ℕ} {x : Bool} (hr : r < m)
    (h : (encW m B β ls).getD (1 + (b + 1) * (m + 1) + r) 0 = bitC k St r x) :
    b + 1 < B ∧ x = β (b + 1) r := by
  obtain ⟨b', hb', hp, hx⟩ := encW_pos_bit hr h
  have : (b + 1) * (m + 1) = b' * (m + 1) := by omega
  have := Nat.eq_of_mul_eq_mul_right (by omega) this
  subst this
  exact ⟨hb', hx⟩

lemma len_ok {b j : ℕ} (hb : b + 1 < B) (hj : j < m) :
    1 + b * (m + 1) + (m + 2 + j) ≤ B * (m + 1) + 2 := by
  have h1 : (b + 2) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (b + 2) * (m + 1) = b * (m + 1) + 2 * m + 2 := by ring
  omega

lemma ctr_eq_zero_iff (m : ℕ) (β : ℕ → ℕ → Bool) (b : ℕ) :
    ctr m β b = 0 ↔ ∀ r < m, β b r = false := by
  have h0 : bval (fun _ => false) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [bval, ih]
  constructor
  · intro h r hr
    have := bval_inj (f := β b) (g := fun _ => false) (by rw [h0]; exact h) r hr
    simpa using this
  · intro h
    rw [ctr, bval_congr (g := fun _ => false) h, h0]

end Block

/-! ## Counter increment errors -/

section F1

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

theorem factor_f1 :
    (∃ g, g <:+: encW m B β ls ∧ ∃ P ∈ f1pats k St m, LinLang P g) ↔
      ∃ b, b + 1 < B ∧ ctr m β (b + 1) ≠ (ctr m β b + 1) % 2 ^ m := by
  have hlen := encW_length m B β ls
  constructor
  · rintro ⟨g, hg, P, hP, hl⟩
    simp only [f1pats, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hP
    obtain ⟨j, hj, x, -, hP⟩ := hP
    rcases hP with rfl | ⟨i0, hi0, rfl⟩
    · -- with a carry
      obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [Nat.add_zero] at h0
      have h0' : (encW m B β ls).getD s 0 ∈ bitAt (k := k) (St := St) 0 := by
        rw [mem_bitAt]
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0; simp at h0; exact ⟨_, h0⟩
        · simp [hj0] at h0; exact ⟨_, h0⟩
      obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt (by omega) h0'
      simp only [Nat.add_zero] at hs hpos ⊢
      have hlast := hpos (m + 1 + j) (by omega)
      rw [pos_next] at hlast
      simp only [show ¬ (m + 1 + j < j) by omega, show m + 1 + j ≠ j by omega,
        show ¬ (m + 1 + j < m) by omega, show m + 1 + j ≠ m by omega,
        show ¬ (m + 1 + j < m + 1 + j) by omega, if_false, List.mem_singleton] at hlast
      obtain ⟨hb1, hb1j⟩ := next_of_bit hj hlast
      refine ⟨b, hb1, fun hsucc => ?_⟩
      have hinc := (bval_succ_iff _ _ m).mp hsucc j hj
      have hlow : ∀ r < j, β b r = true := by
        intro r hr
        have := hpos r (by omega)
        rw [encW_block hb (by omega)] at this
        simp only [show r < m by omega, hr, if_true, List.mem_singleton] at this
        exact (bitC_inj this).2
      have hbj : β b j = x := by
        have := hpos j (by omega)
        rw [encW_block hb (by omega)] at this
        simp only [hj, lt_irrefl, if_true, if_false, List.mem_singleton] at this
        exact (bitC_inj this).2
      have hd : decide (∀ r < j, β b r = true) = true := decide_eq_true hlow
      simp only [incr, hd, hbj, ← hb1j] at hinc
      cases x <;> simp at hinc
    · -- without carry
      obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [Nat.add_zero] at h0
      have h0' : (encW m B β ls).getD s 0 ∈ bitAt (k := k) (St := St) 0 := by
        rcases Nat.eq_zero_or_pos i0 with hi00 | hi00
        · subst hi00; simp at h0; rw [mem_bitAt]; exact ⟨_, h0⟩
        · simp [show 0 ≠ i0 by omega, show 0 < j by omega] at h0; exact h0
      obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt (by omega) h0'
      simp only [Nat.add_zero] at hs hpos ⊢
      have hlast := hpos (m + 1 + j) (by omega)
      rw [pos_next] at hlast
      simp only [show m + 1 + j ≠ i0 by omega, show ¬ (m + 1 + j < j) by omega,
        show m + 1 + j ≠ j by omega, show ¬ (m + 1 + j < m) by omega,
        show m + 1 + j ≠ m by omega, show ¬ (m + 1 + j < m + 1 + j) by omega, if_false,
        List.mem_singleton] at hlast
      obtain ⟨hb1, hb1j⟩ := next_of_bit hj hlast
      refine ⟨b, hb1, fun hsucc => ?_⟩
      have hinc := (bval_succ_iff _ _ m).mp hsucc j hj
      have hi0' : β b i0 = false := by
        have := hpos i0 (by omega)
        rw [encW_block hb (by omega)] at this
        simp only [show i0 < m by omega, if_true, List.mem_singleton] at this
        exact (bitC_inj this).2
      have hbj : β b j = x := by
        have := hpos j (by omega)
        rw [encW_block hb (by omega)] at this
        simp only [hj, show j ≠ i0 by omega, lt_irrefl, if_true, if_false,
          List.mem_singleton] at this
        exact (bitC_inj this).2
      have hd : decide (∀ r < j, β b r = true) = false :=
        decide_eq_false fun h => by have := h i0 hi0; rw [hi0'] at this; simp at this
      simp only [incr, hd, hbj, ← hb1j] at hinc
      cases x <;> simp at hinc
  · rintro ⟨b, hb1, hne⟩
    have hb : b < B := by omega
    obtain ⟨j, hj, hjne⟩ : ∃ j < m, β (b + 1) j ≠ incr (β b) j := by
      by_contra hc; push_neg at hc
      exact hne ((bval_succ_iff _ _ m).mpr hc)
    have hlenB : 1 + b * (m + 1) + (m + 2 + j) ≤ B * (m + 1) + 2 := len_ok hb1 hj
    have hnext : ∀ i, m < i → 1 + b * (m + 1) + i = 1 + (b + 1) * (m + 1) + (i - (m + 1)) := by
      intro i hi; rw [← pos_next]; congr 1; omega
    by_cases hcarry : ∀ r < j, β b r = true
    · have hd : decide (∀ r < j, β b r = true) = true := decide_eq_true hcarry
      have hinc : incr (β b) j = !(β b j) := by simp [incr, hd]
      have hb1j : β (b + 1) j = β b j := by
        rw [hinc] at hjne; cases h1 : β (b + 1) j <;> cases h2 : β b j <;> simp_all
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧ LinLang (f1carry k St m j (β b j)) g := by
        unfold f1carry
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1), by rw [hlen]; exact hlenB, fun i hi => ?_⟩
        by_cases h1 : i ≤ m
        · rw [encW_block hb h1]
          by_cases h2 : i < j
          · simp [h2, show i < m by omega, hcarry i h2]
          by_cases h3 : i = j
          · subst h3; simp [hj]
          by_cases h4 : i < m
          · simp [h2, h3, h4, mem_bitAt]
          · have him : i = m := by omega
            subst him
            simp [show ¬ i < j by omega, show i ≠ j by omega, lamAll, code_mem_lset]
        · rw [hnext i (by omega), encW_bit _ _ _ _ hb1 (by omega)]
          by_cases h5 : i < m + 1 + j
          · simp [show ¬ i < j by omega, show i ≠ j by omega, show ¬ i < m by omega,
              show i ≠ m by omega, h5, mem_bitAt]
          · simp [show ¬ i < j by omega, show i ≠ j by omega, show ¬ i < m by omega,
              show i ≠ m by omega, h5, show i - (m + 1) = j by omega, hb1j]
      refine ⟨g, hg, f1carry k St m j (β b j), ?_, hl⟩
      simp only [f1pats, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact ⟨j, hj, β b j, by cases β b j <;> simp, Or.inl rfl⟩
    · push_neg at hcarry
      obtain ⟨i0, hi0, hi0f⟩ := hcarry
      have hi0f' : β b i0 = false := by simpa using hi0f
      have hd : decide (∀ r < j, β b r = true) = false :=
        decide_eq_false fun h => by have := h i0 hi0; rw [hi0f'] at this; simp at this
      have hinc : incr (β b) j = β b j := by simp [incr, hd]
      have hb1j : β (b + 1) j = !(β b j) := by
        rw [hinc] at hjne; cases h1 : β (b + 1) j <;> cases h2 : β b j <;> simp_all
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧
          LinLang (f1nocarry k St m i0 j (β b j)) g := by
        unfold f1nocarry
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1), by rw [hlen]; exact hlenB, fun i hi => ?_⟩
        by_cases h1 : i ≤ m
        · rw [encW_block hb h1]
          by_cases h0 : i = i0
          · subst h0; simp [show i < m by omega, hi0f']
          by_cases h2 : i < j
          · simp [h0, h2, show i < m by omega, mem_bitAt]
          by_cases h3 : i = j
          · subst h3; simp [hj, h0]
          by_cases h4 : i < m
          · simp [h0, h2, h3, h4, mem_bitAt]
          · have him : i = m := by omega
            subst him
            simp [show i ≠ i0 by omega, show ¬ i < j by omega, show i ≠ j by omega, lamAll,
              code_mem_lset]
        · rw [hnext i (by omega), encW_bit _ _ _ _ hb1 (by omega)]
          by_cases h5 : i < m + 1 + j
          · simp [show i ≠ i0 by omega, show ¬ i < j by omega, show i ≠ j by omega,
              show ¬ i < m by omega, show i ≠ m by omega, h5, mem_bitAt]
          · simp [show i ≠ i0 by omega, show ¬ i < j by omega, show i ≠ j by omega,
              show ¬ i < m by omega, show i ≠ m by omega, h5, show i - (m + 1) = j by omega, hb1j]
      refine ⟨g, hg, f1nocarry k St m i0 j (β b j), ?_, hl⟩
      simp only [f1pats, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
      exact ⟨j, hj, β b j, by cases β b j <;> simp, Or.inr ⟨i0, hi0, rfl⟩⟩

end F1

section Uniq

lemma pos_eq {m b b' i i' : ℕ} (hi : i ≤ m) (hi' : i' ≤ m)
    (h : 1 + b * (m + 1) + i = 1 + b' * (m + 1) + i') : b = b' ∧ i = i' := by
  rcases lt_trichotomy b b' with hb | hb | hb
  · have : (b + 1) * (m + 1) ≤ b' * (m + 1) := Nat.mul_le_mul_right _ hb
    have e : (b + 1) * (m + 1) = b * (m + 1) + m + 1 := by ring
    omega
  · subst hb; exact ⟨rfl, by omega⟩
  · have : (b' + 1) * (m + 1) ≤ b * (m + 1) := Nat.mul_le_mul_right _ hb
    have e : (b' + 1) * (m + 1) = b' * (m + 1) + m + 1 := by ring
    omega

lemma len_ok2 {m B b : ℕ} (hb : b + 1 < B) : 1 + b * (m + 1) + m + (m + 2) ≤ B * (m + 1) + 2 := by
  have h1 : (b + 2) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (b + 2) * (m + 1) = b * (m + 1) + 2 * m + 2 := by ring
  omega

lemma pos_after_letter (b m r : ℕ) : 1 + b * (m + 1) + m + (1 + r) = 1 + (b + 1) * (m + 1) + r := by
  ring

end Uniq

/-! ## Horizontal errors -/

section F2

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

theorem factor_f2 (hm : 0 < m) :
    (∃ g, g <:+: encW m B β ls ∧ ∃ P ∈ f2pats k St m, LinLang P g) ↔
      ∃ b, b + 1 < B ∧ ¬ HC (decide (ctr m β (b + 1) = 0)) (ls b) (ls (b + 1)) := by
  have hlen := encW_length m B β ls
  constructor
  · rintro ⟨g, hg, P, hP, hl⟩
    simp only [f2pats, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hP
    obtain ⟨l, -, hP⟩ := hP
    rcases hP with rfl | ⟨i0, hi0, rfl⟩
    · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [if_true, Nat.add_zero, List.mem_singleton] at h0
      obtain ⟨b, hb, rfl, rfl⟩ := encW_pos_letter h0
      have hbits : ∀ r < m, (encW m B β ls).getD (1 + (b + 1) * (m + 1) + r) 0 = bitC k St r false := by
        intro r hr
        have := hpos (1 + r) (by omega)
        rw [pos_after_letter] at this
        simpa [show 1 + r ≠ 0 by omega, show 1 + r ≤ m by omega] using this
      obtain ⟨hb1, -⟩ := next_of_bit hm (hbits 0 hm)
      have hz : ctr m β (b + 1) = 0 := (ctr_eq_zero_iff m β (b + 1)).mpr fun r hr =>
        ((next_of_bit hr (hbits r hr)).2).symm
      refine ⟨b, hb1, ?_⟩
      have := hpos (m + 1) (by omega)
      rw [show 1 + b * (m + 1) + m + (m + 1) = 1 + (b + 1) * (m + 1) + m by ring,
        encW_letter _ _ _ _ hb1] at this
      simp only [show m + 1 ≠ 0 by omega, show ¬ (m + 1 ≤ m) by omega, if_false,
        code_mem_lset] at this
      simpa [hz] using this
    · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [if_true, Nat.add_zero, List.mem_singleton] at h0
      obtain ⟨b, hb, rfl, rfl⟩ := encW_pos_letter h0
      have hbit : (encW m B β ls).getD (1 + (b + 1) * (m + 1) + i0) 0 = bitC k St i0 true := by
        have := hpos (i0 + 1) (by omega)
        rw [show 1 + b * (m + 1) + m + (i0 + 1) = 1 + (b + 1) * (m + 1) + i0 by ring] at this
        simpa using this
      obtain ⟨hb1, hx⟩ := next_of_bit hi0 hbit
      have hz : ctr m β (b + 1) ≠ 0 := fun h =>
        by have := (ctr_eq_zero_iff m β (b + 1)).mp h i0 hi0; rw [← hx] at this; simp at this
      refine ⟨b, hb1, ?_⟩
      have := hpos (m + 1) (by omega)
      rw [show 1 + b * (m + 1) + m + (m + 1) = 1 + (b + 1) * (m + 1) + m by ring,
        encW_letter _ _ _ _ hb1] at this
      simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ i0 + 1 by omega,
        show ¬ (m + 1 ≤ m) by omega, if_false, code_mem_lset] at this
      simpa [hz] using this
  · rintro ⟨b, hb1, hhc⟩
    have hb : b < B := by omega
    have hL : 1 + b * (m + 1) + m + (m + 2) ≤ (encW m B β ls).length := by
      rw [hlen]; exact len_ok2 hb1
    by_cases hz : ctr m β (b + 1) = 0
    · have hbits := (ctr_eq_zero_iff m β (b + 1)).mp hz
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧ LinLang (f2zero k St m (ls b)) g := by
        unfold f2zero
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1) + m, hL, fun i hi => ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [Nat.add_zero, encW_letter _ _ _ _ hb]; simp
        by_cases him : i ≤ m
        · rw [show 1 + b * (m + 1) + m + i = 1 + (b + 1) * (m + 1) + (i - 1) by
            rw [← pos_after_letter]; congr 1; omega, encW_bit _ _ _ _ hb1 (by omega)]
          simp [show i ≠ 0 by omega, him, hbits (i - 1) (by omega)]
        · rw [show i = m + 1 by omega, show 1 + b * (m + 1) + m + (m + 1) =
            1 + (b + 1) * (m + 1) + m by ring, encW_letter _ _ _ _ hb1]
          simp only [show m + 1 ≠ 0 by omega, show ¬ (m + 1 ≤ m) by omega, if_false, code_mem_lset]
          simpa [hz] using hhc
      refine ⟨g, hg, f2zero k St m (ls b), ?_, hl⟩
      simp only [f2pats, List.mem_flatMap, List.mem_cons]
      exact ⟨ls b, by simp [letters], Or.inl rfl⟩
    · obtain ⟨i0, hi0, hi0t⟩ : ∃ i0 < m, β (b + 1) i0 = true := by
        by_contra hc; push_neg at hc
        exact hz ((ctr_eq_zero_iff m β (b + 1)).mpr fun r hr => by simpa using hc r hr)
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧ LinLang (f2nz k St m i0 (ls b)) g := by
        unfold f2nz
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1) + m, hL, fun i hi => ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0'
        · simp only [Nat.add_zero]; rw [encW_letter _ _ _ _ hb]; simp
        by_cases him : i ≤ m
        · rw [show 1 + b * (m + 1) + m + i = 1 + (b + 1) * (m + 1) + (i - 1) by
            rw [← pos_after_letter]; congr 1; omega, encW_bit _ _ _ _ hb1 (by omega)]
          by_cases hii : i = i0 + 1
          · subst hii; simp [hi0t]
          · simp [show i ≠ 0 by omega, hii, him, mem_bitAt]
        · rw [show i = m + 1 by omega, show 1 + b * (m + 1) + m + (m + 1) =
            1 + (b + 1) * (m + 1) + m by ring, encW_letter _ _ _ _ hb1]
          simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ i0 + 1 by omega,
            show ¬ (m + 1 ≤ m) by omega, if_false, code_mem_lset]
          simpa [hz] using hhc
      refine ⟨g, hg, f2nz k St m i0 (ls b), ?_, hl⟩
      simp only [f2pats, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range]
      exact ⟨ls b, by simp [letters], Or.inr ⟨i0, hi0, rfl⟩⟩

end F2

/-! ## Initial heads -/

section F5

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

lemma orig_lt (hm : 0 < m) : orig m < 2 ^ m := by
  simp only [orig]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma ctr_eq_orig_iff (hm : 0 < m) (b : ℕ) :
    ctr m β b = orig m ↔ ∀ r < m, β b r = (orig m).testBit r := by
  have h := bval_testBit (orig m) m
  rw [Nat.mod_eq_of_lt (orig_lt hm)] at h
  constructor
  · intro h'; exact bval_inj (h'.trans h.symm)
  · intro h'; rw [ctr, bval_congr h', h]

theorem factor_f5 (hm : 0 < m) :
    (∃ g, g <:+: encW m B β ls ∧ ∃ P ∈ f5pats k St m, LinLang P g) ↔
      ∃ b < B, (ls b).init = true ∧ ((ctr m β b = orig m ∧ ∃ j, (ls b).mid.heads j = false) ∨
        (ctr m β b ≠ orig m ∧ ∃ j, (ls b).mid.heads j = true)) := by
  have hlen := encW_length m B β ls
  constructor
  · rintro ⟨g, hg, P, hP, hl⟩
    simp only [f5pats, List.mem_cons, List.mem_map, List.mem_range] at hP
    rcases hP with rfl | ⟨i0, hi0, rfl⟩
    · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [hm, if_true, Nat.add_zero, List.mem_singleton] at h0
      obtain ⟨b, hb, rfl, -⟩ := encW_pos_bit hm h0
      simp only [Nat.add_zero] at hpos
      have hbits : ∀ r < m, β b r = (orig m).testBit r := by
        intro r hr
        have := hpos r (by omega)
        rw [encW_block hb hr.le] at this
        simp only [hr, if_true, List.mem_singleton] at this
        exact (bitC_inj this).2
      have := hpos m (by omega)
      rw [encW_block hb le_rfl] at this
      simp only [lt_irrefl, if_false, code_mem_lset] at this
      exact ⟨b, hb, this.1, Or.inl ⟨(ctr_eq_orig_iff hm b).mpr hbits, this.2⟩⟩
    · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
      have h0 := hpos 0 (by omega)
      simp only [Nat.add_zero] at h0
      have h0' : (encW m B β ls).getD s 0 ∈ bitAt (k := k) (St := St) 0 := by
        rcases Nat.eq_zero_or_pos i0 with h | h
        · subst h; simp at h0; rw [mem_bitAt]; exact ⟨_, h0⟩
        · simp [show 0 ≠ i0 by omega, hm] at h0; exact h0
      obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt hm h0'
      simp only [Nat.add_zero] at hpos
      have hbit : β b i0 = !(orig m).testBit i0 := by
        have := hpos i0 (by omega)
        rw [encW_block hb hi0.le] at this
        simp only [hi0, if_true, List.mem_singleton] at this
        exact (bitC_inj this).2
      have := hpos m (by omega)
      rw [encW_block hb le_rfl] at this
      simp only [lt_irrefl, show m ≠ i0 by omega, if_false, code_mem_lset] at this
      refine ⟨b, hb, this.1, Or.inr ⟨fun h => ?_, this.2⟩⟩
      have := (ctr_eq_orig_iff hm b).mp h i0 hi0
      rw [hbit] at this; cases (orig m).testBit i0 <;> simp at this
  · rintro ⟨b, hb, hinit, (⟨he, j, hj⟩ | ⟨hne, j, hj⟩)⟩
    · have hbits := (ctr_eq_orig_iff hm b).mp he
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧ LinLang (f5eq k St m) g := by
        unfold f5eq
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1), ?_, fun i hi => ?_⟩
        · rw [hlen]; have : (b + 1) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ (by omega)
          have e : (b + 1) * (m + 1) = b * (m + 1) + m + 1 := by ring
          omega
        · rw [encW_block hb (by omega)]
          by_cases h : i < m
          · simp [h, hbits i h]
          · simp only [h, if_false, code_mem_lset]; exact ⟨hinit, j, hj⟩
      exact ⟨g, hg, f5eq k St m, by simp [f5pats], hl⟩
    · obtain ⟨i0, hi0, hi0t⟩ : ∃ i0 < m, β b i0 ≠ (orig m).testBit i0 := by
        by_contra hc; push_neg at hc
        exact hne ((ctr_eq_orig_iff hm b).mpr hc)
      obtain ⟨g, hg, hl⟩ : ∃ g, g <:+: encW m B β ls ∧ LinLang (f5neq k St m i0) g := by
        unfold f5neq
        refine (infix_fpat _ _ _).mpr ⟨1 + b * (m + 1), ?_, fun i hi => ?_⟩
        · rw [hlen]; have : (b + 1) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ (by omega)
          have e : (b + 1) * (m + 1) = b * (m + 1) + m + 1 := by ring
          omega
        · rw [encW_block hb (by omega)]
          by_cases h : i < m
          · by_cases hii : i = i0
            · subst hii; simp only [h, if_true, List.mem_singleton]
              congr 1; revert hi0t; cases β b i <;> cases (orig m).testBit i <;> simp
            · simp [h, hii, mem_bitAt]
          · simp only [h, show i ≠ i0 by omega, if_false, code_mem_lset]; exact ⟨hinit, j, hj⟩
      exact ⟨g, hg, f5neq k St m i0, by simp [f5pats]; exact Or.inr ⟨i0, hi0, rfl⟩, hl⟩

end F5

/-! ## Structure -/

section F6

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

theorem factor_f6 (hm : 0 < m) :
    ¬ ∃ g, g <:+: encW m B β ls ∧ ∃ P ∈ f6pats k St m, LinLang P g := by
  rintro ⟨g, hg, P, hP, hl⟩
  simp only [f6pats, List.mem_cons, List.mem_map, List.mem_range] at hP
  rcases hP with rfl | rfl | ⟨r, hr, rfl⟩
  · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
    have h0 := hpos 0 (by omega)
    simp only [if_true, Nat.add_zero, lamAll] at h0
    obtain ⟨b, hb, rfl, -⟩ := encW_pos_lset h0
    have h1 := hpos 1 (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append, List.mem_flatMap,
      List.mem_range, lamAll] at h1
    rcases h1 with h1 | ⟨r, hr, h1⟩
    · obtain ⟨b', -, he, -⟩ := encW_pos_lset h1
      rw [show 1 + b * (m + 1) + m + 1 = 1 + (b + 1) * (m + 1) + 0 by ring] at he
      have := pos_eq (by omega) (by omega) he; omega
    · split_ifs at h1 with hr0
      · simp at h1
      · obtain ⟨b', -, he⟩ := encW_pos_bitAt hr h1
        rw [show 1 + b * (m + 1) + m + 1 = 1 + (b + 1) * (m + 1) + 0 by ring] at he
        have := pos_eq (by omega) (by omega) he; omega
  · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
    have h0 := hpos 0 (by omega)
    simp only [if_true, Nat.add_zero] at h0
    obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt (by omega) h0
    have h1 := hpos 1 (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, if_false] at h1
    rw [show 1 + b * (m + 1) + (m - 1) + 1 = 1 + b * (m + 1) + m by omega,
      encW_letter _ _ _ _ hb, mem_allBits] at h1
    obtain ⟨r, -, x, hx⟩ := h1
    exact code_ne_bitC _ _ _ hx
  · obtain ⟨s, hs, hpos⟩ := (infix_fpat _ _ _).mp ⟨g, hg, hl⟩
    have h0 := hpos 0 (by omega)
    simp only [if_true, Nat.add_zero] at h0
    obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt (by omega) h0
    have h1 := hpos 1 (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append, List.mem_flatMap,
      List.mem_range, lamAll] at h1
    rw [show 1 + b * (m + 1) + r + 1 = 1 + b * (m + 1) + (r + 1) by omega,
      encW_bit _ _ _ _ hb (by omega)] at h1
    rcases h1 with h1 | ⟨r', hr', h1⟩
    · exact bitC_not_mem_lset _ _ h1
    · split_ifs at h1 with hr'0
      · simp at h1
      · obtain ⟨x, hx⟩ := mem_bitAt.mp h1
        exact hr'0 (bitC_inj hx).1.symm

end F6

end Proof
