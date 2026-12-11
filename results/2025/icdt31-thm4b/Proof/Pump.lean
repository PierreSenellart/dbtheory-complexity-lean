import Mathlib

/-!
# A pumping lemma for one-counter graphs

A graph on pairs `(state, height)` whose steps change the height by at most one,
and whose steps and accepting nodes do not depend on the height above a threshold
`R`. A shortest accepting path starting at height `≤ R` never goes above
`R + s² + s`, where `s` bounds the number of states on the path. This is the
loop-removal argument of the paper (proof of Lemma 22 of the full version).
-/

namespace Proof

set_option autoImplicit false

section IVT

/-- Discrete intermediate value theorem, upwards. -/
theorem ivt_up (x : ℕ → ℤ) (hx : ∀ i, x (i + 1) ≤ x i + 1) {i j : ℕ} {c : ℤ} (hij : i ≤ j)
    (hi : x i ≤ c) (hj : c ≤ x j) : ∃ k, i ≤ k ∧ k ≤ j ∧ x k = c := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact ⟨0, hij, le_rfl, by omega⟩
  | succ j ih =>
    by_cases he : x (j + 1) = c
    · exact ⟨j + 1, hij, le_rfl, he⟩
    · have hij' : i ≤ j := by
        rcases Nat.lt_or_ge j i with h | h
        · have : i = j + 1 := by omega
          subst this; omega
        · exact h
      have := hx j
      obtain ⟨k, h1, h2, h3⟩ := ih hij' (by omega)
      exact ⟨k, h1, by omega, h3⟩

/-- Discrete intermediate value theorem, downwards. -/
theorem ivt_down (x : ℕ → ℤ) (hx' : ∀ i, x i ≤ x (i + 1) + 1)
    {i j : ℕ} {c : ℤ} (hij : i ≤ j) (hi : c ≤ x i) (hj : x j ≤ c) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ x k = c := by
  obtain ⟨k, h1, h2, h3⟩ := ivt_up (fun i => -x i) (fun i => by have := hx' i; omega) hij
    (c := -c) (by simp; omega) (by simp; omega)
  exact ⟨k, h1, h2, by simp at h3; omega⟩

end IVT

/-- `f` is a path of length `L`. -/
def IsPath {α : Type*} (R : α → α → Prop) (L : ℕ) (f : ℕ → α) : Prop := ∀ i < L, R (f i) (f (i + 1))

variable {σ : Type*} (Step : σ × ℤ → σ × ℤ → Prop) (Acc : σ × ℤ → Prop)

/-- Shift a node down by `d`. -/
def sh (d : ℤ) (u : σ × ℤ) : σ × ℤ := (u.1, u.2 - d)


variable {Step}

/-- Surgery with three pieces: prefix `[0, i₁]`, the shifted segment `[i₂, j₂]`,
suffix `[j₁, L]`. -/
theorem surgery3 {L : ℕ} {f : ℕ → σ × ℤ} (hf : IsPath Step L f) {i₁ i₂ j₂ j₁ : ℕ} {d : ℤ}
    (h12 : i₁ ≤ i₂) (h22 : i₂ ≤ j₂) (h21 : j₂ ≤ j₁) (h1L : j₁ ≤ L)
    (e1 : f i₁ = sh d (f i₂)) (e2 : f j₁ = sh d (f j₂))
    (hmid : ∀ j, i₂ ≤ j → j < j₂ → Step (sh d (f j)) (sh d (f (j + 1)))) :
    ∃ g : ℕ → σ × ℤ, g 0 = f 0 ∧ IsPath Step (L - (i₂ - i₁) - (j₁ - j₂)) g ∧
      g (L - (i₂ - i₁) - (j₁ - j₂)) = f L := by
  classical
  set M := i₁ + (j₂ - i₂) with hM
  let g : ℕ → σ × ℤ := fun i =>
    if i < i₁ then f i else if i < M then sh d (f (i - i₁ + i₂)) else f (i - M + j₁)
  have gA : ∀ i, i < i₁ → g i = f i := fun i hi => by simp [g, hi]
  have gB : ∀ i, i₁ ≤ i → i < M → g i = sh d (f (i - i₁ + i₂)) := fun i h1 h2 => by
    simp [g, h2, not_lt.mpr h1]
  have gC : ∀ i, M ≤ i → g i = f (i - M + j₁) := fun i h1 => by
    have : ¬ i < i₁ := by omega
    simp [g, this, not_lt.mpr h1]
  -- the value at i₁ and at M
  have gi₁ : g i₁ = f i₁ := by
    by_cases h : i₁ < M
    · rw [gB i₁ le_rfl h, Nat.sub_self, zero_add, e1]
    · have hm : M = i₁ := by omega
      rw [gC i₁ (by omega), hm, Nat.sub_self, zero_add, e2, e1]
      congr 2; omega
  have gM : g M = f j₁ := by rw [gC M le_rfl, Nat.sub_self, zero_add]
  refine ⟨g, ?_, ?_, ?_⟩
  · by_cases h : 0 < i₁
    · exact gA 0 h
    · have : i₁ = 0 := by omega
      rw [← this, gi₁, this]
  · intro i hi
    rcases lt_or_ge (i + 1) i₁ with h | h
    · rw [gA i (by omega), gA (i + 1) h]; exact hf i (by omega)
    · rcases Nat.lt_or_ge i i₁ with h' | h'
      · -- i + 1 = i₁
        have : i + 1 = i₁ := by omega
        rw [gA i h', this, gi₁, ← this]; exact hf i (by omega)
      · rcases Nat.lt_or_ge i M with h'' | h''
        · -- in the middle
          rw [gB i h' h'']
          rcases Nat.lt_or_ge (i + 1) M with h3 | h3
          · rw [gB (i + 1) (by omega) h3, show i + 1 - i₁ + i₂ = i - i₁ + i₂ + 1 by omega]
            exact hmid _ (by omega) (by omega)
          · have : i + 1 = M := by omega
            rw [this, gM, e2, show j₂ = i - i₁ + i₂ + 1 by omega]
            exact hmid _ (by omega) (by omega)
        · rw [gC i h'', gC (i + 1) (by omega), show i + 1 - M + j₁ = i - M + j₁ + 1 by omega]
          exact hf _ (by omega)
  · rw [gC _ (by omega)]
    congr 1; omega

/-- Surgery with two pieces: prefix `[0, i₁]`, then the shifted suffix `[i₂, L]`. -/
theorem surgery2 {L : ℕ} {f : ℕ → σ × ℤ} (hf : IsPath Step L f) {i₁ i₂ : ℕ} {d : ℤ}
    (h12 : i₁ ≤ i₂) (h2L : i₂ ≤ L) (e1 : f i₁ = sh d (f i₂))
    (hmid : ∀ j, i₂ ≤ j → j < L → Step (sh d (f j)) (sh d (f (j + 1)))) :
    ∃ g : ℕ → σ × ℤ, g 0 = f 0 ∧ IsPath Step (L - (i₂ - i₁)) g ∧
      g (L - (i₂ - i₁)) = sh d (f L) := by
  classical
  let g : ℕ → σ × ℤ := fun i => if i < i₁ then f i else sh d (f (i - i₁ + i₂))
  have gA : ∀ i, i < i₁ → g i = f i := fun i hi => by simp [g, hi]
  have gB : ∀ i, i₁ ≤ i → g i = sh d (f (i - i₁ + i₂)) := fun i h1 => by
    simp [g, not_lt.mpr h1]
  have gi₁ : g i₁ = f i₁ := by rw [gB i₁ le_rfl, Nat.sub_self, zero_add, e1]
  refine ⟨g, ?_, ?_, ?_⟩
  · by_cases h : 0 < i₁
    · exact gA 0 h
    · have : i₁ = 0 := by omega
      rw [← this, gi₁, this]
  · intro i hi
    rcases lt_or_ge (i + 1) i₁ with h | h
    · rw [gA i (by omega), gA (i + 1) h]; exact hf i (by omega)
    · rcases Nat.lt_or_ge i i₁ with h' | h'
      · have : i + 1 = i₁ := by omega
        rw [gA i h', this, gi₁, ← this]; exact hf i (by omega)
      · rw [gB i h', gB (i + 1) (by omega), show i + 1 - i₁ + i₂ = i - i₁ + i₂ + 1 by omega]
        exact hmid _ (by omega) (by omega)
  · rw [gB _ (by omega)]
    congr 2; omega

variable (Step)

/-- **The pumping lemma.** A shortest accepting path starting at height at most `R`
stays below `R + s² + s`, where `s` is the size of a set containing its states. -/
theorem pump_upper (Q : Finset σ) (R : ℤ)
    (hup : ∀ a b, Step a b → b.2 ≤ a.2 + 1) (hdown : ∀ a b, Step a b → a.2 ≤ b.2 + 1)
    (hinv : ∀ (p p' : σ) (x x' d : ℤ), R < x → R < x' →
      (Step (p, x) (p', x + d) ↔ Step (p, x') (p', x' + d)))
    (hacc : ∀ (p : σ) (x x' : ℤ), R < x → R < x' → (Acc (p, x) ↔ Acc (p, x')))
    (L : ℕ) (f : ℕ → σ × ℤ) (hf : IsPath Step L f) (hA : Acc (f L)) (h0 : (f 0).2 ≤ R)
    (hQ : ∀ i ≤ L, (f i).1 ∈ Q)
    (hmin : ∀ L' < L, ∀ g : ℕ → σ × ℤ, g 0 = f 0 → IsPath Step L' g → Acc (g L') → False) :
    ∀ i ≤ L, (f i).2 ≤ R + (Q.card : ℤ) ^ 2 + Q.card := by
  classical
  by_contra hcon
  push Not at hcon
  set x : ℕ → ℤ := fun i => (f i).2 with hxdef
  -- steps of x are bounded only along the path; extend by a constant after L
  set x' : ℕ → ℤ := fun i => x (min i L) with hx'def
  have hx'up : ∀ i, x' (i + 1) ≤ x' i + 1 := by
    intro i
    simp only [hx'def]
    by_cases h : i + 1 ≤ L
    · rw [min_eq_left h, min_eq_left (by omega)]; exact hup _ _ (hf i (by omega))
    · rw [min_eq_right (by omega), min_eq_right (by omega)]; omega
  have hx'down : ∀ i, x' i ≤ x' (i + 1) + 1 := by
    intro i
    simp only [hx'def]
    by_cases h : i + 1 ≤ L
    · rw [min_eq_left h, min_eq_left (by omega)]; exact hdown _ _ (hf i (by omega))
    · rw [min_eq_right (by omega), min_eq_right (by omega)]; omega
  have hxx' : ∀ i ≤ L, x' i = x i := fun i hi => by simp [hx'def, min_eq_left hi]
  have hx0 : x 0 ≤ R := h0
  -- the maximum
  obtain ⟨m, hmL, hmax⟩ : ∃ m ∈ Finset.range (L + 1), ∀ i ∈ Finset.range (L + 1), x i ≤ x m :=
    Finset.exists_max_image _ x ⟨0, by simp⟩
  simp only [Finset.mem_range] at hmL hmax
  set H := x m with hH
  obtain ⟨i₀, hi₀L, hi₀⟩ := hcon
  have hHbig : R + (Q.card : ℤ) ^ 2 + Q.card < H := lt_of_lt_of_le hi₀ (hmax i₀ (by omega))
  -- the minimum after m
  obtain ⟨m', hm', hmin'⟩ : ∃ m' ∈ Finset.Icc m L, ∀ i ∈ Finset.Icc m L, x m' ≤ x i :=
    Finset.exists_min_image _ x ⟨m, by simp; omega⟩
  simp only [Finset.mem_Icc] at hm' hmin'
  set y := x m' with hy
  have hsQ := Q.card
  -- last visit before m
  have hex_a : ∀ h : ℤ, R < h → h ≤ H → ∃ k, k ≤ m ∧ x k = h := by
    intro h hR hH'
    obtain ⟨k, -, hk2, hk3⟩ := ivt_up x' hx'up (Nat.zero_le m) (c := h)
      (by rw [hxx' 0 (by omega)]; omega) (by rw [hxx' m (by omega)]; omega)
    exact ⟨k, hk2, by rw [← hxx' k (by omega)]; exact hk3⟩
  let a : ℤ → ℕ := fun h => Nat.findGreatest (fun k => x k = h) m
  have a_spec : ∀ h, R < h → h ≤ H → a h ≤ m ∧ x (a h) = h := by
    intro h hR hH'
    obtain ⟨k, hk, hkx⟩ := hex_a h hR hH'
    exact ⟨Nat.findGreatest_le m, Nat.findGreatest_spec (P := fun k => x k = h) hk hkx⟩
  have a_above : ∀ h, R < h → h ≤ H → ∀ k, a h < k → k ≤ m → h < x k := by
    intro h hR hH' k hk1 hk2
    by_contra hle
    push Not at hle
    obtain ⟨k', hk'1, hk'2, hk'3⟩ := ivt_up x' hx'up hk2 (c := h)
      (by rw [hxx' k (by omega)]; exact hle) (by rw [hxx' m (by omega)]; exact hH')
    exact Nat.findGreatest_is_greatest (lt_of_lt_of_le hk1 hk'1) hk'2
      (by rw [← hxx' k' (by omega)]; exact hk'3)
  have a_mono : ∀ h h', R < h → h < h' → h' ≤ H → a h < a h' := by
    intro h h' hR hh hH'
    obtain ⟨ha1, ha2⟩ := a_spec h hR (by omega)
    obtain ⟨ha1', ha2'⟩ := a_spec h' (by omega) hH'
    by_contra hle
    push Not at hle
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rw [he] at ha2'; omega
    · have := a_above h' (by omega) hH' (a h) hlt ha1
      omega
  -- states along the path lie in Q
  have hfQ : ∀ i ≤ L, (f i).1 ∈ Q := hQ
  -- shifted steps are steps, high enough
  have shstep : ∀ (d : ℤ) (j : ℕ), j < L → R < x j → R < x j - d →
      Step (sh d (f j)) (sh d (f (j + 1))) := by
    intro d j hj h1 h2
    have hs := hf j hj
    have h1' : R < (f j).2 := h1
    have h2' : R < (f j).2 - d := h2
    have key := (hinv (f j).1 (f (j + 1)).1 (f j).2 ((f j).2 - d) ((f (j + 1)).2 - (f j).2)
      h1' h2').mp (by simpa using hs)
    simp only [sh]
    convert key using 2
    ring
  have hsq : (0 : ℤ) ≤ (Q.card : ℤ) ^ 2 := by positivity
  have hcardIoc : ((Finset.Ioc R H).card : ℤ) = H - R := by
    rw [Int.card_Ioc]; omega
  rcases le_or_gt ((Finset.Ioc R (min y H)).card) Q.card with hS1 | hS1
  · -- many levels above y
    have hS2 : (Q ×ˢ Q).card < (Finset.Ioc (max R y) H).card := by
      have hsub : Finset.Ioc R H ⊆ Finset.Ioc R (min y H) ∪ Finset.Ioc (max R y) H := by
        intro h hh
        simp only [Finset.mem_Ioc, Finset.mem_union] at hh ⊢
        omega
      have := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Finset.Ioc R (min y H)) (Finset.Ioc (max R y) H)
      rw [Finset.card_product]
      have : ((Q.card * Q.card : ℕ) : ℤ) < (Finset.Ioc (max R y) H).card := by
        push_cast; nlinarith
      exact_mod_cast this
    -- first visit after m
    have hex_b : ∀ h : ℤ, y < h → h ≤ H → ∃ k, m ≤ k ∧ k ≤ L ∧ x k = h := by
      intro h hy' hH'
      obtain ⟨k, hk1, hk2, hk3⟩ := ivt_down x' hx'down hm'.1 (c := h)
        (by rw [hxx' m (by omega)]; exact hH') (by rw [hxx' m' hm'.2]; omega)
      exact ⟨k, hk1, by omega, by rw [← hxx' k (by omega)]; exact hk3⟩
    let b : ℤ → ℕ := fun h => if hh : y < h ∧ h ≤ H then Nat.find (hex_b h hh.1 hh.2) else 0
    have b_spec : ∀ h, y < h → h ≤ H → m ≤ b h ∧ b h ≤ L ∧ x (b h) = h ∧
        ∀ k, m ≤ k → k < b h → h < x k := by
      intro h hy' hH'
      have hb : b h = Nat.find (hex_b h hy' hH') := by simp [b, hy', hH']
      have hs := Nat.find_spec (hex_b h hy' hH')
      rw [← hb] at hs
      refine ⟨hs.1, hs.2.1, hs.2.2, fun k hk1 hk2 => ?_⟩
      by_contra hle
      push Not at hle
      obtain ⟨k', hk'1, hk'2, hk'3⟩ := ivt_down x' hx'down hk1 (c := h)
        (by rw [hxx' m (by omega)]; exact hH') (by rw [hxx' k (by omega)]; exact hle)
      have := Nat.find_min (hex_b h hy' hH') (m := k') (by rw [← hb]; omega)
      exact this ⟨hk'1, by omega, by rw [← hxx' k' (by omega)]; exact hk'3⟩
    obtain ⟨h, hh, h', hh', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hS2
      (f := fun h => ((f (a h)).1, (f (b h)).1)) (by
        intro h hh
        have hh := Finset.mem_coe.mp hh
        simp only [Finset.mem_Ioc] at hh
        obtain ⟨ha1, -⟩ := a_spec h (by omega) hh.2
        obtain ⟨-, hb2, -⟩ := b_spec h (by omega) hh.2
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hfQ _ (by omega), hfQ _ hb2⟩))
    simp only [Finset.mem_Ioc] at hh hh'
    simp only [Prod.mk.injEq] at heq
    -- wlog h < h'
    have key : ∀ h h' : ℤ, max R y < h → h ≤ H → max R y < h' → h' ≤ H → h < h' →
        (f (a h)).1 = (f (a h')).1 → (f (b h)).1 = (f (b h')).1 → False := by
      intro h h' hh1 hh2 hh1' hh2' hlt e1 e2
      obtain ⟨ha1, ha2⟩ := a_spec h (by omega) hh2
      obtain ⟨ha1', ha2'⟩ := a_spec h' (by omega) hh2'
      obtain ⟨hb1, hb2, hb3, hb4⟩ := b_spec h (by omega) hh2
      obtain ⟨hb1', hb2', hb3', hb4'⟩ := b_spec h' (by omega) hh2'
      have hai := a_mono h h' (by omega) hlt hh2'
      have hbj : b h' < b h := by
        by_contra hle
        push Not at hle
        rcases Nat.eq_or_lt_of_le hle with he | hlt'
        · rw [← he] at hb3'; omega
        · have := hb4' (b h) hb1 hlt'; omega
      set d := h' - h
      have E1 : f (a h) = sh d (f (a h')) := by
        apply Prod.ext
        · exact e1
        · simp only [sh]; simp only [hxdef] at ha2 ha2'; rw [ha2, ha2']; ring
      have E2 : f (b h) = sh d (f (b h')) := by
        apply Prod.ext
        · exact e2
        · simp only [sh]; simp only [hxdef] at hb3 hb3'; rw [hb3, hb3']; ring
      obtain ⟨g, hg0, hgp, hgL⟩ := surgery3 hf (le_of_lt hai) (by omega) (le_of_lt hbj) hb2 E1 E2
        (fun j hj1 hj2 => by
          have hxj : h' ≤ x j := by
            rcases Nat.lt_or_ge (a h') j with hl | hl
            · rcases Nat.lt_or_ge m j with hl2 | hl2
              · exact le_of_lt (hb4' j (by omega) hj2)
              · exact le_of_lt (a_above h' (by omega) hh2' j hl hl2)
            · have : j = a h' := by omega
              rw [this, ha2']
          exact shstep d j (by omega) (by omega) (by omega))
      exact hmin _ (by omega) g hg0 hgp (by rw [hgL]; exact hA)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key h h' hh.1 hh.2 hh'.1 hh'.2 hlt heq.1 heq.2
    · exact key h' h hh'.1 hh'.2 hh.1 hh.2 hlt heq.1.symm heq.2.symm
  · -- many levels below y
    obtain ⟨h, hh, h', hh', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hS1
      (f := fun h => (f (a h)).1) (by
        intro h hh
        have hh := Finset.mem_coe.mp hh
        simp only [Finset.mem_Ioc] at hh
        obtain ⟨ha1, -⟩ := a_spec h hh.1 (by omega)
        exact Finset.mem_coe.mpr (hfQ _ (by omega)))
    simp only [Finset.mem_Ioc] at hh hh'
    have key : ∀ h h' : ℤ, R < h → h ≤ min y H → R < h' → h' ≤ min y H → h < h' →
        (f (a h)).1 = (f (a h')).1 → False := by
      intro h h' hh1 hh2 hh1' hh2' hlt e1
      obtain ⟨ha1, ha2⟩ := a_spec h hh1 (by omega)
      obtain ⟨ha1', ha2'⟩ := a_spec h' hh1' (by omega)
      have hai := a_mono h h' hh1 hlt (by omega)
      set d := h' - h
      have E1 : f (a h) = sh d (f (a h')) := by
        apply Prod.ext
        · exact e1
        · simp only [sh]; simp only [hxdef] at ha2 ha2'; rw [ha2, ha2']; ring
      have hxj : ∀ j, a h' ≤ j → j ≤ L → h' ≤ x j := by
        intro j hj1 hj2
        rcases Nat.lt_or_ge (a h') j with hl | hl
        · rcases Nat.lt_or_ge m j with hl2 | hl2
          · have := hmin' j ⟨by omega, hj2⟩; omega
          · exact le_of_lt (a_above h' hh1' (by omega) j hl hl2)
        · have : j = a h' := by omega
          rw [this, ha2']
      obtain ⟨g, hg0, hgp, hgL⟩ := surgery2 hf (le_of_lt hai) (by omega) E1
        (fun j hj1 hj2 => shstep d j hj2 (by have := hxj j hj1 (by omega); omega)
          (by have := hxj j hj1 (by omega); omega))
      refine hmin _ (by omega) g hg0 hgp ?_
      rw [hgL]
      have hxL : h' ≤ (f L).2 := hxj L (by omega) le_rfl
      have := (hacc (f L).1 (f L).2 ((f L).2 - d) (by omega) (by omega)).mp (by simpa using hA)
      simpa [sh] using this
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key h h' hh.1 hh.2 hh'.1 hh'.2 hlt heq
    · exact key h' h hh'.1 hh'.2 hh.1 hh.2 hlt heq.symm

end Proof
