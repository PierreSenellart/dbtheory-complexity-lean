import Proof.Tiling.Shapes

/-!
# The honest word of a tiling has no error factor
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

section

variable {S : Sys Γ} {m T : ℕ} {r : ℕ → ℕ → Γ}

theorem at_of_eq {pre suf : List ℕ} {c : ℕ} (h : pre ++ c :: suf = honest m T r) :
    pre.length < 1 + (T + 1) * rL m ∧ letterAt m r pre.length = c := by
  have := letterAt_of_infix (v₁ := pre) (x := [c]) (v₂ := suf) (by simpa using h) 0 (by simp)
  simpa using this

theorem at_word {pre w suf : List ℕ} (h : pre ++ w ++ suf = honest m T r) (i : ℕ)
    (hi : i < w.length) : letterAt m r (pre.length + i) = w[i] :=
  (letterAt_of_infix h i hi).2

theorem tile_pos' {p : ℕ} (h6 : 6 ≤ letterAt m r p) (hp : p < 1 + (T + 1) * rL m) :
    ∃ t a, t ≤ T ∧ a < 2 ^ m ∧ p = 1 + t * rL m + a * (m + 1) ∧ letterAt m r p = code (r t a) := by
  obtain ⟨t, a, ha, hpa, hc⟩ := tile_pos h6
  refine ⟨t, a, ?_, ha, hpa, hc⟩
  by_contra ht
  push Not at ht
  have : (T + 1) * rL m ≤ t * rL m := Nat.mul_le_mul_right _ ht
  omega

theorem sep_pos' {p : ℕ} (h : letterAt m r p = LH) (hp : p < 1 + (T + 1) * rL m) :
    ∃ t ≤ T, p = 1 + t * rL m + 2 ^ m * (m + 1) := by
  obtain ⟨t, rfl⟩ := sep_pos h
  refine ⟨t, ?_, rfl⟩
  by_contra ht
  push Not at ht
  have : (T + 1) * rL m ≤ t * rL m := Nat.mul_le_mul_right _ ht
  omega

theorem next_tile {p t a : ℕ} (ha : a < 2 ^ m) (hp : p = 1 + t * rL m + a * (m + 1))
    (h6 : 6 ≤ letterAt m r (p + (m + 1))) :
    a + 1 < 2 ^ m ∧ letterAt m r (p + (m + 1)) = code (r t (a + 1)) := by
  obtain ⟨t', a', ha', hp', hc⟩ := tile_pos h6
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  have hl' := cell_lt_row (m := m) ha'
  have e : t * rL m + (a + 1) * (m + 1) = t' * rL m + a' * (m + 1) := by
    rw [Nat.add_mul, one_mul]; omega
  by_cases h1 : a + 1 < 2 ^ m
  · have hl := cell_lt_row (m := m) h1
    obtain ⟨rfl, h2⟩ := divmod_unique e (by omega) (by omega)
    have : a + 1 = a' := Nat.eq_of_mul_eq_mul_right (by omega) h2
    subst this
    exact ⟨h1, hc⟩
  · have : a + 1 = 2 ^ m := by omega
    rw [this] at e
    obtain ⟨-, h2⟩ := divmod_unique e (by omega) (by omega)
    omega

theorem sep_after {p t a : ℕ} (ha : a < 2 ^ m) (hp : p = 1 + t * rL m + a * (m + 1))
    (h : letterAt m r (p + (m + 1)) = LH) : a + 1 = 2 ^ m := by
  obtain ⟨t', ht'⟩ := sep_pos h
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  have e : t * rL m + (a + 1) * (m + 1) = t' * rL m + 2 ^ m * (m + 1) := by
    rw [Nat.add_mul, one_mul]; omega
  have : (a + 1) * (m + 1) ≤ 2 ^ m * (m + 1) := Nat.mul_le_mul_right _ ha
  obtain ⟨-, h2⟩ := divmod_unique e (by omega) (by omega)
  exact Nat.eq_of_mul_eq_mul_right (by omega) h2

theorem addr_of_word {pre w suf : List ℕ} {t a : ℕ} (ha : a < 2 ^ m)
    (hpre : pre.length = 1 + t * rL m + a * (m + 1) + 1) (hw : w.length = m)
    (h : pre ++ w ++ suf = honest m T r) : w = addrW m a := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  have := at_word h i h1
  rw [hpre, letterAt_bit ha (by omega)] at this
  rw [← this]; simp

theorem not_errF (hH : ∀ t ≤ T, ∀ a, a + 1 < 2 ^ m → S.H (r t a) (r t (a + 1)))
    (hE : ∀ t ≤ T, S.EL (r t 0) ∧ S.ER (r t (2 ^ m - 1)))
    {v₁ x v₂ : List ℕ} (hx : v₁ ++ x ++ v₂ = honest m T r) (hF : x ∈ (errF S m).matches') :
    False := by
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  rw [errF, mem_alt] at hF
  obtain ⟨e, he, hxe⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · -- horizontal error
    obtain ⟨σ, τ, w, hστ, hw, rfl⟩ := shape_errH hxe
    have hwl := (mem_bitsPat.1 hw).1
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ [code τ] ++ v₂) (by rw [← hx]; simp)
    obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
    have hσ : σ = r t a := code_injective (hl1.symm.trans hc)
    obtain ⟨-, hl2⟩ := at_of_eq (c := code τ) (pre := v₁ ++ code σ :: w) (suf := v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_cons, hwl] at hl2
    obtain ⟨ha1, hc2⟩ := next_tile (r := r) ha hpos (by rw [hl2]; exact six_le_code τ)
    have hτ : τ = r t (a + 1) := code_injective (hl2.symm.trans hc2)
    exact hστ (hσ ▸ hτ ▸ hH t ht a ha1)
  · -- left border error
    obtain ⟨σ, c, hσ, hc, rfl⟩ := shape_errEL hxe
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := c) (pre := v₁) (suf := code σ :: v₂) (by rw [← hx]; simp)
    obtain ⟨hp2, hl2⟩ := at_of_eq (c := code σ) (pre := v₁ ++ [c]) (suf := v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_singleton] at hp2 hl2
    obtain ⟨t', a', ht', ha', hpos', hc'⟩ := tile_pos' (by rw [hl2]; exact six_le_code σ) hp2
    have hσ' : σ = r t' a' := code_injective (hl2.symm.trans hc')
    rcases hc with rfl | rfl
    · obtain ⟨t, -, ht⟩ := sep_pos' hl1 hp1
      have e : (t + 1) * rL m + 0 = t' * rL m + a' * (m + 1) := by
        rw [Nat.add_mul, one_mul]; omega
      obtain ⟨-, h2⟩ := divmod_unique e (by omega) (by have := cell_lt_row (m := m) ha'; omega)
      have : a' = 0 := by
        rcases Nat.eq_zero_or_pos a' with h | h
        · exact h
        · have : 1 * (m + 1) ≤ a' * (m + 1) := Nat.mul_le_mul_right _ h
          omega
      subst this
      exact hσ (hσ' ▸ (hE t' ht').1)
    · have h0 := start_pos hl1
      rw [h0] at hpos'
      have e : 0 * rL m + 0 = t' * rL m + a' * (m + 1) := by omega
      obtain ⟨h1, h2⟩ := divmod_unique e (by omega) (by have := cell_lt_row (m := m) ha'; omega)
      have : a' = 0 := by
        rcases Nat.eq_zero_or_pos a' with h | h
        · exact h
        · have : 1 * (m + 1) ≤ a' * (m + 1) := Nat.mul_le_mul_right _ h
          omega
      subst this
      exact hσ (hσ' ▸ (hE t' ht').1)
  · -- right border error
    obtain ⟨σ, w, hσ, hw, rfl⟩ := shape_errER hxe
    have hwl := (mem_bitsPat.1 hw).1
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ [LH] ++ v₂) (by rw [← hx]; simp)
    obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
    have hσ' : σ = r t a := code_injective (hl1.symm.trans hc)
    obtain ⟨-, hl2⟩ := at_of_eq (c := LH) (pre := v₁ ++ code σ :: w) (suf := v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_cons, hwl] at hl2
    have := sep_after (r := r) ha hpos hl2
    have ha' : a = 2 ^ m - 1 := by omega
    exact hσ (hσ' ▸ ha' ▸ (hE t ht).2)
  · -- a cell after the last address
    obtain ⟨σ, τ, w, hw, rfl⟩ := shape_errC3 (Γ := Γ) hxe
    have hwl := (mem_bitsPat.1 hw).1
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ [code τ] ++ v₂) (by rw [← hx]; simp)
    obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
    have haddr := addr_of_word (pre := v₁ ++ [code σ]) (suf := [code τ] ++ v₂) ha
      (by simp; omega) hwl (by rw [← hx]; simp)
    have hall : ∀ i < m, a.testBit i = true := by
      intro i hi
      have := (mem_bitsPat.1 hw).2 i (by omega)
      simp only [onesP, allowed, List.mem_singleton] at this
      have h2 : w[i] = bitL (a.testBit i) := by subst haddr; simp
      rw [h2] at this
      exact bitL_injective this
    have := testBit_lt_of_all ha hall
    obtain ⟨-, hl2⟩ := at_of_eq (c := code τ) (pre := v₁ ++ code σ :: w) (suf := v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_cons, hwl] at hl2
    obtain ⟨ha1, -⟩ := next_tile (r := r) ha hpos (by rw [hl2]; exact six_le_code τ)
    omega
  · -- counter error, first kind
    obtain ⟨l, hl, v, σ, τ, w, w', hw, hw', rfl⟩ := shape_errC1 (Γ := Γ) hxe
    have hwl := (mem_bitsPat.1 hw).1
    have hwl' := (mem_bitsPat.1 hw').1
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ code τ :: w' ++ v₂) (by rw [← hx]; simp)
    obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
    have haddr := addr_of_word (pre := v₁ ++ [code σ]) (suf := code τ :: w' ++ v₂) ha
      (by simp; omega) hwl (by rw [← hx]; simp)
    obtain ⟨-, hl2⟩ := at_of_eq (c := code τ) (pre := v₁ ++ code σ :: w) (suf := w' ++ v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_cons, hwl] at hl2
    obtain ⟨ha1, -⟩ := next_tile (r := r) ha hpos (by rw [hl2]; exact six_le_code τ)
    have haddr' := addr_of_word (pre := v₁ ++ code σ :: w ++ [code τ]) (suf := v₂) ha1
      (by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil,
        hwl, hpos]; ring) hwl' (by rw [← hx]; simp)
    have hlow : ∀ i < l, a.testBit i = true := by
      intro i hi
      have := (mem_bitsPat.1 hw).2 i (by omega)
      simp only [p1, hi, ite_true, allowed, List.mem_singleton] at this
      have h2 : w[i] = bitL (a.testBit i) := by subst haddr; simp
      rw [h2] at this
      exact bitL_injective this
    have hal : a.testBit l = v := by
      have := (mem_bitsPat.1 hw).2 l (by omega)
      simp only [p1, lt_irrefl, ite_false, ite_true, allowed, List.mem_singleton] at this
      have h2 : w[l] = bitL (a.testBit l) := by subst haddr; simp
      rw [h2] at this
      exact bitL_injective this
    have hal' : (a + 1).testBit l = v := by
      have := (mem_bitsPat.1 hw').2 l (by omega)
      simp only [singleP, ite_true, allowed, List.mem_singleton] at this
      have h2 : w'[l] = bitL ((a + 1).testBit l) := by subst haddr'; simp
      rw [h2] at this
      exact bitL_injective this
    rw [testBit_succ_eq, hal, decide_eq_true hlow] at hal'
    cases v <;> simp at hal'
  · -- counter error, second kind
    obtain ⟨l, hl, j, hj, v, σ, τ, w, w', hw, hw', rfl⟩ := shape_errC2 (Γ := Γ) hxe
    have hwl := (mem_bitsPat.1 hw).1
    have hwl' := (mem_bitsPat.1 hw').1
    obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ code τ :: w' ++ v₂) (by rw [← hx]; simp)
    obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
    have haddr := addr_of_word (pre := v₁ ++ [code σ]) (suf := code τ :: w' ++ v₂) ha
      (by simp; omega) hwl (by rw [← hx]; simp)
    obtain ⟨-, hl2⟩ := at_of_eq (c := code τ) (pre := v₁ ++ code σ :: w) (suf := w' ++ v₂) (by rw [← hx]; simp)
    simp only [List.length_append, List.length_cons, hwl] at hl2
    obtain ⟨ha1, -⟩ := next_tile (r := r) ha hpos (by rw [hl2]; exact six_le_code τ)
    have haddr' := addr_of_word (pre := v₁ ++ code σ :: w ++ [code τ]) (suf := v₂) ha1
      (by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil,
        hwl, hpos]; ring) hwl' (by rw [← hx]; simp)
    have haj : a.testBit j = false := by
      have := (mem_bitsPat.1 hw).2 j (by omega)
      simp only [p2, ite_true, allowed, List.mem_singleton] at this
      have h2 : w[j] = bitL (a.testBit j) := by subst haddr; simp
      rw [h2] at this
      exact bitL_injective this
    have hal : a.testBit l = v := by
      have := (mem_bitsPat.1 hw).2 l (by omega)
      simp only [p2, show l ≠ j by omega, ite_false, ite_true, allowed, List.mem_singleton] at this
      have h2 : w[l] = bitL (a.testBit l) := by subst haddr; simp
      rw [h2] at this
      exact bitL_injective this
    have hal' : (a + 1).testBit l = !v := by
      have := (mem_bitsPat.1 hw').2 l (by omega)
      simp only [singleP, ite_true, allowed, List.mem_singleton] at this
      have h2 : w'[l] = bitL ((a + 1).testBit l) := by subst haddr'; simp
      rw [h2] at this
      exact bitL_injective this
    have hnot : ¬ ∀ i < l, a.testBit i = true := fun h => by simp [h j hj] at haj
    rw [testBit_succ_eq, hal, decide_eq_false hnot] at hal'
    cases v <;> simp at hal'

theorem not_errG (hV : ∀ t < T, ∀ a < 2 ^ m, S.V (r t a) (r (t + 1) a))
    {v₁ x v₂ : List ℕ} (hx : v₁ ++ x ++ v₂ = honest m T r) (hG0 : x ∈ (errG0 S m).matches')
    (hG : ∀ l < m, x ∈ (errG (Γ := Γ) m l).matches') : False := by
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  obtain ⟨σ, τ, w, n₁, n₂, w', hστ, hw, hn₁, hn₂, hw', rfl⟩ := shape_errG0 hG0
  have hwl := (mem_bitsPat.1 hw).1
  have hwl' := (mem_bitsPat.1 hw').1
  -- the first cell
  obtain ⟨hp1, hl1⟩ := at_of_eq (c := code σ) (pre := v₁) (suf := w ++ n₁ ++ LH :: (n₂ ++ code τ :: w') ++ v₂)
    (by rw [← hx]; simp)
  obtain ⟨t, a, ht, ha, hpos, hc⟩ := tile_pos' (by rw [hl1]; exact six_le_code σ) hp1
  have hσ : σ = r t a := code_injective (hl1.symm.trans hc)
  have haddr := addr_of_word (pre := v₁ ++ [code σ])
    (suf := n₁ ++ LH :: (n₂ ++ code τ :: w') ++ v₂) ha (by simp; omega) hwl
    (by rw [← hx]; simp)
  -- the separator
  obtain ⟨hp2, hl2⟩ := at_of_eq (c := LH) (pre := v₁ ++ code σ :: (w ++ n₁)) (suf := n₂ ++ code τ :: w' ++ v₂)
    (by rw [← hx]; simp)
  simp only [List.length_append, List.length_cons, hwl] at hp2 hl2
  obtain ⟨t'', ht'', hpos''⟩ := sep_pos' hl2 hp2
  have hnot1 : ∀ k, v₁.length < k → k < v₁.length + (m + n₁.length + 1) → letterAt m r k ≠ LH := by
    intro k hk1 hk2
    have := at_word (pre := v₁ ++ [code σ]) (w := w ++ n₁)
      (suf := LH :: (n₂ ++ code τ :: w') ++ v₂) (by rw [← hx]; simp) (k - v₁.length - 1)
      (by simp; omega)
    simp only [List.length_append, List.length_singleton] at this
    rw [show v₁.length + 1 + (k - v₁.length - 1) = k by omega] at this
    rw [this]
    have hmem : (w ++ n₁)[k - v₁.length - 1]'(by simp; omega) ∈ w ++ n₁ := List.getElem_mem _
    rcases List.mem_append.1 hmem with h | h
    · have := bits_lt_two hw _ h; simp [LH]; omega
    · have := hn₁ _ h
      simp only [List.mem_cons] at this
      rcases this with h0 | h0 | h0
      · simp [h0, LH]
      · simp [h0, LH]
      · obtain ⟨ρ, hρ⟩ := mem_tileCodes.1 h0
        have := six_le_code ρ; simp [LH]; omega
  -- the last cell
  obtain ⟨hp3, hl3⟩ := at_of_eq (c := code τ) (pre := v₁ ++ code σ :: (w ++ n₁ ++ LH :: n₂)) (suf := w' ++ v₂)
    (by rw [← hx]; simp)
  simp only [List.length_append, List.length_cons, hwl] at hp3 hl3
  obtain ⟨t', a', ht', ha', hpos', hc'⟩ := tile_pos' (by rw [hl3]; exact six_le_code τ) hp3
  have hτ : τ = r t' a' := code_injective (hl3.symm.trans hc')
  have haddr' := addr_of_word (t := t') (pre := v₁ ++ code σ :: (w ++ n₁ ++ LH :: n₂ ++ [code τ]))
    (suf := v₂) ha' (by simp only [List.length_append, List.length_cons,
      List.length_nil, hwl]; omega) hwl' (by rw [← hx]; simp)
  have hnot2 : ∀ k, v₁.length + (m + n₁.length + 1) < k →
      k < v₁.length + (m + n₁.length + 1) + n₂.length + 1 → letterAt m r k ≠ LH := by
    intro k hk1 hk2
    have := at_word (pre := v₁ ++ code σ :: (w ++ n₁ ++ [LH])) (w := n₂)
      (suf := code τ :: w' ++ v₂) (by rw [← hx]; simp)
      (k - v₁.length - (m + n₁.length + 1) - 1) (by omega)
    have hk : letterAt m r k = n₂[k - v₁.length - (m + n₁.length + 1) - 1]'(by omega) := by
      convert this using 2
      simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil, hwl]
      omega
    rw [hk]
    have hmem : n₂[k - v₁.length - (m + n₁.length + 1) - 1]'(by omega) ∈ n₂ := List.getElem_mem _
    have := hn₂ _ hmem
    simp only [List.mem_cons] at this
    rcases this with h0 | h0 | h0
    · simp [h0, LH]
    · simp [h0, LH]
    · obtain ⟨ρ, hρ⟩ := mem_tileCodes.1 h0
      have := six_le_code ρ; simp [LH]; omega
  -- equal addresses
  have hbits : ∀ l < m, a.testBit l = a'.testBit l := by
    intro l hl
    obtain ⟨v, c, c', u, mid, u', hu, hu', hxu⟩ := shape_errG (hG l hl)
    have hul := (mem_bitsPat.1 hu).1
    have hul' := (mem_bitsPat.1 hu').1
    simp only [List.cons.injEq] at hxu
    obtain ⟨-, hxu⟩ := hxu
    have e1 : w = u := by
      have := congrArg (List.take m) hxu
      simp only [List.append_assoc] at this
      rwa [List.take_left' hwl, List.take_left' hul] at this
    have e2 : w' = u' := by
      have h' : (w ++ n₁ ++ LH :: n₂ ++ [code τ]) ++ w' = (u ++ mid ++ [c']) ++ u' := by
        simpa using hxu
      exact (List.append_inj' h' (by rw [hwl', hul'])).2
    have h1 := (mem_bitsPat.1 hu).2 l (by omega)
    have h2 := (mem_bitsPat.1 hu').2 l (by omega)
    simp only [singleP, ite_true, allowed, List.mem_singleton] at h1 h2
    subst e1 e2
    subst haddr haddr'
    simp only [getElem_addrW] at h1 h2
    exact bitL_injective (h1.trans h2.symm)
  have haa : a = a' := by
    apply addrW_injective ha ha'
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [getElem_addrW]
    rw [hbits i (by simpa using h1)]
  subst haa
  -- row arithmetic
  have hal := cell_lt_row (m := m) ha
  have htt'' : t'' = t := by
    have h1 : t ≤ t'' := le_of_mul_add_lt (R := rL m) (x := a * (m + 1)) (y := 2 ^ m * (m + 1))
      (by omega) (by omega)
    by_contra hne
    have h2 : t < t'' := by omega
    have h3 := lt_mul_add (R := rL m) (x := 2 ^ m * (m + 1)) h2 (by omega)
    exact hnot1 (1 + t * rL m + 2 ^ m * (m + 1)) (by omega) (by omega) (letterAt_sep t)
  subst htt''
  have htt' : t' = t'' + 1 := by
    have h1 : t'' < t' := by
      have h0 : t'' ≤ t' := le_of_mul_add_lt (R := rL m) (x := 2 ^ m * (m + 1)) (y := a * (m + 1))
        (by omega) (by omega)
      rcases Nat.lt_or_eq_of_le h0 with h | h
      · exact h
      · subst h; omega
    by_contra hne
    have h2 : t'' + 1 < t' := by omega
    have h3 := lt_mul_add (R := rL m) (x := 2 ^ m * (m + 1)) h2 (by omega)
    have h4 : (t'' + 1) * rL m = t'' * rL m + rL m := by rw [Nat.add_mul, one_mul]
    exact hnot2 (1 + (t'' + 1) * rL m + 2 ^ m * (m + 1)) (by omega) (by omega) (letterAt_sep _)
  subst htt'
  exact hστ (hσ ▸ hτ ▸ hV t'' (by omega) a ha)

end

end ProofTiling
