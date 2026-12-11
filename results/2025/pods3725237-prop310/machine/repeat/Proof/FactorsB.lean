import Proof.FactorsA

/-!
# Factors of encoded words: vertical errors
-/

namespace Proof

open Classical Turing

/-! ## Splitting patterns -/

lemma linLang_split3 (A C : List Item) (L S : List ℕ) (f : List ℕ) :
    LinLang (A ++ [(L, S)] ++ C) f ↔ ∃ u1 v a u3, f = u1 ++ v ++ [a] ++ u3 ∧ LinLang A u1 ∧
      (∀ y ∈ v, y ∈ L) ∧ a ∈ S ∧ LinLang C u3 := by
  rw [linLang_append]
  constructor
  · rintro ⟨x, u3, rfl, hx, hu3⟩
    obtain ⟨u1, y, rfl, hu1, hy⟩ := (linLang_append _ _ _).mp hx
    obtain ⟨v, a, rfl, hv, ha⟩ := (linLang_single _ _ _).mp hy
    exact ⟨u1, v, a, u3, by simp, hu1, hv, ha, hu3⟩
  · rintro ⟨u1, v, a, u3, rfl, hu1, hv, ha, hu3⟩
    exact ⟨u1 ++ v ++ [a], u3, rfl, (linLang_append _ _ _).mpr ⟨u1, v ++ [a], by simp, hu1,
      (linLang_single _ _ _).mpr ⟨v, a, rfl, hv, ha⟩⟩, hu3⟩

lemma linLang_split4 (A C : List Item) (L1 S1 L2 S2 : List ℕ) (f : List ℕ) :
    LinLang (A ++ [(L1, S1), (L2, S2)] ++ C) f ↔ ∃ u1 v1 a1 v2 a2 u3,
      f = u1 ++ v1 ++ [a1] ++ v2 ++ [a2] ++ u3 ∧ LinLang A u1 ∧ (∀ y ∈ v1, y ∈ L1) ∧ a1 ∈ S1 ∧
      (∀ y ∈ v2, y ∈ L2) ∧ a2 ∈ S2 ∧ LinLang C u3 := by
  have e : A ++ [(L1, S1), (L2, S2)] ++ C = (A ++ [(L1, S1)]) ++ [(L2, S2)] ++ C := by simp
  rw [e, linLang_split3]
  constructor
  · rintro ⟨x, v2, a2, u3, rfl, hx, hv2, ha2, hu3⟩
    obtain ⟨u1, v1, a1, u3', rfl, hu1, hv1, ha1, hu3'⟩ := (linLang_split3 _ _ _ _ _).mp
      (by simpa using hx)
    simp only [LinLang] at hu3'; subst hu3'
    exact ⟨u1, v1, a1, v2, a2, u3, by simp, hu1, hv1, ha1, hv2, ha2, hu3⟩
  · rintro ⟨u1, v1, a1, v2, a2, u3, rfl, hu1, hv1, ha1, hv2, ha2, hu3⟩
    refine ⟨u1 ++ v1 ++ [a1], v2, a2, u3, by simp, ?_, hv2, ha2, hu3⟩
    have := (linLang_split3 A [] L1 S1 (u1 ++ v1 ++ [a1])).mpr
      ⟨u1, v1, a1, [], by simp, hu1, hv1, ha1, rfl⟩
    simpa using this

/-! ## Slices -/

lemma slice_append (w : List ℕ) (s a b : ℕ) : slice w s a ++ slice w (s + a) b = slice w s (a + b) := by
  simp only [slice, List.take_add, List.drop_drop, Nat.add_comm s a]

lemma slice_one (w : List ℕ) (p : ℕ) (hp : p < w.length) : slice w p 1 = [w.getD p 0] := by
  simp only [slice]
  rw [List.getD_eq_getElem _ _ hp, List.drop_eq_getElem_cons hp]; rfl

lemma mem_slice {w : List ℕ} {p l : ℕ} {y : ℕ} (hy : y ∈ slice w p l) :
    ∃ q < l, y = w.getD (p + q) 0 := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  have hq' : q < l := by simp [slice] at hq; omega
  refine ⟨q, hq', ?_⟩
  rw [← List.getD_eq_getElem _ 0 hq, slice_getD _ _ _ _ hq']

lemma slice_split (w : List ℕ) (s a b : ℕ) : slice w s (a + b) = slice w s a ++ slice w (s + a) b :=
  (slice_append w s a b).symm

lemma slice_zero (w : List ℕ) (s : ℕ) : slice w s 0 = [] := by simp [slice]

lemma slice_dec3 (w : List ℕ) (s a b c : ℕ) (h : s + a + b < w.length) :
    slice w s (a + b + 1 + c) =
      slice w s a ++ slice w (s + a) b ++ [w.getD (s + a + b) 0] ++ slice w (s + a + b + 1) c := by
  rw [slice_split, slice_split, slice_split, slice_one _ _ (by omega)]
  simp only [Nat.add_assoc]

lemma slice_dec5 (w : List ℕ) (s a b d c : ℕ) (h : s + a + b + 1 + d < w.length) :
    slice w s (a + b + 1 + d + 1 + c) =
      slice w s a ++ slice w (s + a) b ++ [w.getD (s + a + b) 0] ++ slice w (s + a + b + 1) d ++
        [w.getD (s + a + b + 1 + d) 0] ++ slice w (s + a + b + 1 + d + 1) c := by
  rw [slice_split, slice_split, slice_split, slice_split, slice_split,
    slice_one _ (s + (a + b)) (by omega), slice_one _ (s + (a + b + 1 + d)) (by omega)]
  simp only [Nat.add_assoc, List.append_assoc]

lemma lin_fpat_slice {w : List ℕ} {p L : ℕ} {f : ℕ → List ℕ} (hp : p + L ≤ w.length)
    (h : ∀ i < L, w.getD (p + i) 0 ∈ f i) : LinLang (fpat L f) (slice w p L) :=
  (linLang_fpat _ _ _).mpr ⟨slice_length hp, fun i hi => by rw [slice_getD _ _ _ _ hi]; exact h i hi⟩

lemma sub_slice {w : List ℕ} {p l : ℕ} {S : List ℕ} (h : ∀ q < l, w.getD (p + q) 0 ∈ S) :
    ∀ y ∈ slice w p l, y ∈ S := fun y hy => by
  obtain ⟨q, hq, rfl⟩ := mem_slice hy; exact h q hq

/-! ## Positions in concatenations -/

lemma getD_app4_1 (u1 v : List ℕ) (a : ℕ) (u3 : List ℕ) {i : ℕ} (hi : i < u1.length) :
    (u1 ++ v ++ [a] ++ u3).getD i 0 = u1.getD i 0 := by
  rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ hi]

lemma getD_app4_2 (u1 v : List ℕ) (a : ℕ) (u3 : List ℕ) {q : ℕ} (hq : q < v.length) :
    (u1 ++ v ++ [a] ++ u3).getD (u1.length + q) 0 = v.getD q 0 := by
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left, ← List.append_assoc, List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append _ _ _ _ hq]

lemma getD_app4_3 (u1 v : List ℕ) (a : ℕ) (u3 : List ℕ) :
    (u1 ++ v ++ [a] ++ u3).getD (u1.length + v.length) 0 = a := by
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left, List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
  simp

lemma getD_app4_4 (u1 v : List ℕ) (a : ℕ) (u3 : List ℕ) (i : ℕ) :
    (u1 ++ v ++ [a] ++ u3).getD (u1.length + v.length + 1 + i) 0 = u3.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  congr 1; simp; omega

lemma length_app4 (u1 v : List ℕ) (a : ℕ) (u3 : List ℕ) :
    (u1 ++ v ++ [a] ++ u3).length = u1.length + v.length + 1 + u3.length := by simp; omega

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

/-- One configuration starts exactly once strictly after `b` and up to `b'`. -/
def OneFirst (ls : ℕ → Letter k St) (b b' : ℕ) : Prop :=
  ((ls b').left = none ∧ ∀ c, b < c → c < b' → (ls c).left ≠ none) ∨
  ((ls b').left ≠ none ∧ ∃ c, b < c ∧ c < b' ∧ (ls c).left = none ∧
    ∀ c', b < c' → c' < b' → c' ≠ c → (ls c').left ≠ none)

section G

variable {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

lemma encW_interior {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ B * (m + 1)) :
    (∃ r < m, ∃ x, (encW m B β ls).getD p 0 = bitC k St r x) ∨
    ∃ c < B, p = 1 + c * (m + 1) + m ∧ (encW m B β ls).getD p 0 = code k St (ls c) := by
  have hc : (p - 1) / (m + 1) < B := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hp : p = 1 + (p - 1) / (m + 1) * (m + 1) + (p - 1) % (m + 1) := by
    have := Nat.div_add_mod' (p - 1) (m + 1); omega
  have hr : (p - 1) % (m + 1) ≤ m := by have := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega); omega
  rw [hp, encW_block hc hr]
  split_ifs with h
  · exact Or.inl ⟨_, h, _, rfl⟩
  · exact Or.inr ⟨_, hc, by omega, rfl⟩

lemma encW_mem_sig {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ B * (m + 1)) :
    (encW m B β ls).getD p 0 ∈ sig k St m := by
  rcases encW_interior (β := β) (ls := ls) h1 h2 with ⟨r, hr, x, h⟩ | ⟨c, hc, -, h⟩
  · rw [h, sig, List.mem_append, mem_allBits]; exact Or.inl ⟨r, hr, x, rfl⟩
  · rw [h, sig, List.mem_append, lamAll, code_mem_lset]; exact Or.inr trivial

lemma encW_mem_sigNF {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ B * (m + 1))
    (hl : ∀ c < B, p = 1 + c * (m + 1) + m → (ls c).left ≠ none) :
    (encW m B β ls).getD p 0 ∈ sigNF k St m := by
  rcases encW_interior (β := β) (ls := ls) h1 h2 with ⟨r, hr, x, h⟩ | ⟨c, hc, hp, h⟩
  · rw [h, sigNF, List.mem_append, mem_allBits]; exact Or.inl ⟨r, hr, x, rfl⟩
  · rw [h, sigNF, List.mem_append, code_mem_lset]; exact Or.inr (hl c hc hp)

/-- Letters in `sigNF` do not start a configuration. -/
lemma left_of_sigNF {p c : ℕ} (hc : c < B) (hp : p = 1 + c * (m + 1) + m)
    (h : (encW m B β ls).getD p 0 ∈ sigNF k St m) : (ls c).left ≠ none := by
  rw [hp, encW_letter _ _ _ _ hc, sigNF, List.mem_append, mem_allBits, code_mem_lset] at h
  rcases h with ⟨r, -, x, hx⟩ | h
  · exact absurd hx (code_ne_bitC _ _ _)
  · exact h

lemma blocks_lt {b b' : ℕ} (h : 1 + b * (m + 1) + m < 1 + b' * (m + 1)) : b < b' := by
  by_contra hc
  have : b' * (m + 1) ≤ b * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Positions of the letters between two blocks. -/
lemma letter_between {b b' c : ℕ} (h1 : b < c) (h2 : c < b') :
    1 + b * (m + 1) + m < 1 + c * (m + 1) + m ∧ 1 + c * (m + 1) + m < 1 + b' * (m + 1) := by
  have e1 : (b + 1) * (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_right _ h1
  have e2 : (c + 1) * (m + 1) ≤ b' * (m + 1) := Nat.mul_le_mul_right _ h2
  constructor <;> nlinarith

/-- The `gj` patterns force equal counters at both ends. -/
lemma ctr_eq_of_gj {f : List ℕ} {s τ b b' : ℕ} (hb : b < B) (hb' : b' < B)
    (hs : s = 1 + b * (m + 1)) (hτ : s + τ = 1 + b' * (m + 1)) (hfl : f.length = τ + m + 1)
    (hsl : ∀ q < f.length, f.getD q 0 = (encW m B β ls).getD (s + q) 0)
    (hgj : ∀ j < m, ∃ P ∈ gjpats k St m j, LinLang P f) : ctr m β b = ctr m β b' := by
  apply bval_congr
  intro j hj
  obtain ⟨P', hP', hl'⟩ := hgj j hj
  simp only [gjpats, List.mem_cons, List.not_mem_nil, or_false] at hP'
  obtain ⟨x, rfl⟩ : ∃ x, P' = gj k St m j x := by rcases hP' with rfl | rfl <;> exact ⟨_, rfl⟩
  rw [gj, linLang_split4] at hl'
  obtain ⟨w1, y1, a1, y2, a2, w3, he, hw1, hy1, ha1, hy2, ha2, hw3⟩ := hl'
  have hw1l : w1.length = j := ((linLang_fpat _ _ _).mp hw1).1
  have hw3l : w3.length = m - j := ((linLang_fpat _ _ _).mp hw3).1
  have hy1e : y1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
    simpa [one] using hy1 y hy
  subst hy1e
  simp only [one, List.mem_singleton] at ha1 ha2
  subst ha1 ha2
  have hlen' := congrArg List.length he
  simp only [List.length_append, List.length_singleton, List.length_nil, hw1l, hw3l] at hlen'
  have e1 : f.getD j 0 = bitC k St j x := by
    rw [he]; simp only [List.append_nil]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getD_append_right _ _ _ _ (by omega), hw1l, Nat.sub_self]; simp
  have e2 : f.getD (τ + j) 0 = bitC k St j x := by
    rw [he]; simp only [List.append_nil]
    rw [show w1 ++ [bitC k St j x] ++ y2 ++ [bitC k St j x] ++ w3 =
      w1 ++ [bitC k St j x] ++ y2 ++ ([bitC k St j x] ++ w3) by simp,
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_singleton, hw1l]
    rw [show τ + j - (j + 1 + y2.length) = 0 by omega]; simp
  rw [hsl j (by omega), hs, encW_bit _ _ _ _ hb hj] at e1
  rw [hsl _ (by omega), show s + (τ + j) = 1 + b' * (m + 1) + j by omega,
    encW_bit _ _ _ _ hb' hj] at e2
  exact (bitC_inj e1).2.trans (bitC_inj e2).2.symm

variable (tm : MultiTapeTM k Bool St)

theorem factor_g (hm : 0 < m) :
    (∃ g, g <:+: encW m B β ls ∧ (∃ P ∈ g0pats k St tm m, LinLang P g) ∧
        ∀ j < m, ∃ P ∈ gjpats k St m j, LinLang P g) ↔
      ∃ b b', b < b' ∧ b' < B ∧ ctr m β b = ctr m β b' ∧ OneFirst ls b b' ∧
        ¬ VC tm (ls b) (ls b') := by
  have hlen := encW_length m B β ls
  constructor
  · rintro ⟨g, hg, ⟨P, hP, hl⟩, hgj⟩
    obtain ⟨s, hs, hsl⟩ := infix_iff_slice.mp hg
    -- the first block
    have first : ∀ (l : Letter k St), LinLang (g0first k St m l) (g.take (m + 1)) →
        (m + 1 ≤ g.length) → ∃ b < B, s = 1 + b * (m + 1) ∧ l = ls b := by
      intro l hl1 hgl
      rw [g0first, linLang_fpat] at hl1
      have h0 := hl1.2 0 (by omega)
      simp only [hm, if_true] at h0
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega),
        ← List.getD_eq_getElem?_getD, hsl 0 (by omega), Nat.add_zero] at h0
      obtain ⟨b, hb, rfl⟩ := encW_pos_bitAt hm h0
      have hm' := hl1.2 m (by omega)
      simp only [lt_irrefl, if_false, List.mem_singleton] at hm'
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega),
        ← List.getD_eq_getElem?_getD, hsl m (by omega), Nat.add_zero, encW_letter _ _ _ _ hb] at hm'
      exact ⟨b, hb, by omega, code_inj hm'.symm⟩
    simp only [g0pats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hP
    obtain ⟨l, -, hP⟩ := hP
    -- the last block: from the `gj` patterns, its bits are those of the first block
    rcases hP with rfl | rfl
    · rw [g0a, linLang_split3] at hl
      obtain ⟨u1, v, a, u3, rfl, hu1, hv, ha, hu3⟩ := hl
      have hu1l : u1.length = m + 1 := ((linLang_fpat _ _ _).mp hu1).1
      have hu3l : u3.length = m := ((linLang_fpat _ _ _).mp hu3).1
      have htake : (u1 ++ v ++ [a] ++ u3).take (m + 1) = u1 := by
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      obtain ⟨b, hb, rfl, rfl⟩ := first l (by rw [htake]; exact hu1)
        (by rw [length_app4]; omega)
      rw [length_app4, hu1l, hu3l] at hs
      rw [length_app4, hu1l, hu3l] at hsl
      -- the bit 0 of the last block
      have ha' := hsl (u1.length + v.length) (by omega)
      rw [getD_app4_3, hu1l] at ha'
      rw [ha'] at ha
      obtain ⟨b', hb', hpos'⟩ := encW_pos_bitAt (m := m) (r := 0) hm ha
      have hbb' : b < b' := blocks_lt (m := m) (by omega)
      -- the letter of the last block
      have hlast := hsl (u1.length + v.length + 1 + (m - 1)) (by omega)
      rw [getD_app4_4, hu1l] at hlast
      have hu3m := ((linLang_fpat _ _ _).mp hu3).2 (m - 1) (by omega)
      simp only [show ¬ (m - 1 + 1 < m) by omega, if_false] at hu3m
      rw [hlast, show 1 + b * (m + 1) + (m + 1 + v.length + 1 + (m - 1)) =
        1 + b' * (m + 1) + m by omega, encW_letter _ _ _ _ hb', code_mem_lset] at hu3m
      refine ⟨b, b', hbb', hb', ?_, Or.inl ⟨hu3m.1, fun c hc1 hc2 => ?_⟩, hu3m.2⟩
      · -- counters
        exact ctr_eq_of_gj hb hb' rfl (by omega) (by rw [length_app4]; omega)
          (by rw [length_app4, hu1l, hu3l]; exact hsl) hgj
      · -- letters in between
        obtain ⟨e1, e2⟩ := letter_between (m := m) hc1 hc2
        set q := c * (m + 1) + m - b * (m + 1) - m - 1
        have hq : q < v.length := by omega
        have := hsl (u1.length + q) (by omega)
        rw [getD_app4_2 _ _ _ _ hq, hu1l] at this
        have hv' := hv (v.getD q 0) (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
        rw [this] at hv'
        exact left_of_sigNF (by omega) (by omega) hv'
    · rw [g0b, linLang_split4] at hl
      obtain ⟨u1, v1, a1, v2, a2, u3, rfl, hu1, hv1, ha1, hv2, ha2, hu3⟩ := hl
      have hu1l : u1.length = m + 1 := ((linLang_fpat _ _ _).mp hu1).1
      have hu3l : u3.length = m := ((linLang_fpat _ _ _).mp hu3).1
      have hflen : (u1 ++ v1 ++ [a1] ++ v2 ++ [a2] ++ u3).length =
          m + 1 + v1.length + 1 + v2.length + 1 + m := by simp [hu1l, hu3l]; omega
      have htake : (u1 ++ v1 ++ [a1] ++ v2 ++ [a2] ++ u3).take (m + 1) = u1 := by
        simp only [List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      obtain ⟨b, hb, rfl, rfl⟩ := first l (by rw [htake]; exact hu1) (by rw [hflen]; omega)
      rw [hflen] at hs hsl
      -- regroupings
      have g1 : u1 ++ v1 ++ [a1] ++ v2 ++ [a2] ++ u3 = u1 ++ v1 ++ [a1] ++ (v2 ++ [a2] ++ u3) := by
        simp
      have g2 : u1 ++ v1 ++ [a1] ++ v2 ++ [a2] ++ u3 = (u1 ++ v1 ++ [a1]) ++ v2 ++ [a2] ++ u3 := by
        simp
      -- the letter starting a configuration
      have ha1' := hsl (u1.length + v1.length) (by omega)
      rw [g1, getD_app4_3, hu1l] at ha1'
      rw [ha1', lamF] at ha1
      obtain ⟨c0, hc0, hpc0, hc0l⟩ := encW_pos_lset ha1
      -- bit 0 of the last block
      have ha2' := hsl ((u1 ++ v1 ++ [a1]).length + v2.length) (by simp; omega)
      rw [g2, getD_app4_3] at ha2'
      simp only [List.length_append, List.length_singleton, hu1l] at ha2'
      rw [ha2'] at ha2
      obtain ⟨b', hb', hpos'⟩ := encW_pos_bitAt (m := m) (r := 0) hm ha2
      have hbc0 : b < c0 := by
        by_contra hc
        have : c0 * (m + 1) ≤ b * (m + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hc0b' : c0 < b' := by
        by_contra hc
        have : b' * (m + 1) ≤ c0 * (m + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      -- the letter of the last block
      have hlast := hsl ((u1 ++ v1 ++ [a1]).length + v2.length + 1 + (m - 1)) (by simp; omega)
      rw [g2, getD_app4_4] at hlast
      simp only [List.length_append, List.length_singleton, hu1l] at hlast
      have hu3m := ((linLang_fpat _ _ _).mp hu3).2 (m - 1) (by omega)
      simp only [show ¬ (m - 1 + 1 < m) by omega, if_false] at hu3m
      rw [hlast, show 1 + b * (m + 1) + (m + 1 + v1.length + 1 + v2.length + 1 + (m - 1)) =
        1 + b' * (m + 1) + m by omega, encW_letter _ _ _ _ hb', code_mem_lset] at hu3m
      refine ⟨b, b', by omega, hb', ?_, Or.inr ⟨hu3m.1, c0, hbc0, hc0b', hc0l, fun c hc1 hc2 hcc0 => ?_⟩,
        hu3m.2⟩
      · exact ctr_eq_of_gj hb hb' rfl (by omega) (by rw [hflen]; omega)
          (by rw [hflen]; exact hsl) hgj
      · obtain ⟨e1, e2⟩ := letter_between (m := m) hc1 hc2
        rcases Nat.lt_or_gt_of_ne hcc0 with hlt | hgt
        · -- in `v1`
          obtain ⟨e3, -⟩ := letter_between (m := m) hc1 hlt
          have e3' : 1 + c * (m + 1) + m < 1 + c0 * (m + 1) + m := by
            have : (c + 1) * (m + 1) ≤ c0 * (m + 1) := Nat.mul_le_mul_right _ hlt
            nlinarith
          set q := c * (m + 1) + m - b * (m + 1) - m - 1
          have hq : q < v1.length := by omega
          have := hsl (u1.length + q) (by omega)
          rw [g1, getD_app4_2 _ _ _ _ hq, hu1l] at this
          have hv' := hv1 (v1.getD q 0) (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
          rw [this] at hv'
          exact left_of_sigNF (by omega) (by omega) hv'
        · -- in `v2`
          have e3' : 1 + c0 * (m + 1) + m < 1 + c * (m + 1) + m := by
            have : (c0 + 1) * (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_right _ hgt
            nlinarith
          set q := c * (m + 1) + m - b * (m + 1) - m - 1 - v1.length - 1
          have hq : q < v2.length := by omega
          have := hsl ((u1 ++ v1 ++ [a1]).length + q) (by simp; omega)
          rw [g2, getD_app4_2 _ _ _ _ hq] at this
          simp only [List.length_append, List.length_singleton, hu1l] at this
          have hv' := hv2 (v2.getD q 0) (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
          rw [this] at hv'
          exact left_of_sigNF (by omega) (by omega) hv'
  · rintro ⟨b, b', hbb', hb', hctr, hone, hvc⟩
    have hb : b < B := by omega
    set s := 1 + b * (m + 1) with hs
    have hbm : (b + 1) * (m + 1) ≤ b' * (m + 1) := Nat.mul_le_mul_right _ hbb'
    have hbm' : (b' + 1) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ hb'
    have e1 : (b + 1) * (m + 1) = b * (m + 1) + m + 1 := by ring
    have e2 : (b' + 1) * (m + 1) = b' * (m + 1) + m + 1 := by ring
    set τ := b' * (m + 1) - b * (m + 1) with hτ
    have hsτ : s + τ = 1 + b' * (m + 1) := by omega
    have hτm : m + 1 ≤ τ := by omega
    have hfit : s + (τ + m + 1) ≤ (encW m B β ls).length := by rw [hlen]; omega
    set w := encW m B β ls with hw
    refine ⟨slice w s (τ + m + 1), slice_infix _ _ _, ?_, fun j hj => ?_⟩
    · -- the `g0` patterns
      have hu1 : LinLang (g0first k St m (ls b)) (slice w s (m + 1)) := by
        refine lin_fpat_slice (by omega) fun i hi => ?_
        rw [encW_block hb (by omega)]
        split_ifs with h
        · rw [mem_bitAt]; exact ⟨_, rfl⟩
        · simp
      rcases hone with ⟨hl', hbetw⟩ | ⟨hl', c0, hc1, hc2, hc0l, hbetw⟩
      · refine ⟨g0a k St tm m (ls b), by simp [g0pats, letters]; exact ⟨ls b, Or.inl rfl⟩, ?_⟩
        rw [show τ + m + 1 = (m + 1) + (τ - (m + 1)) + 1 + m by omega,
          slice_dec3 _ _ _ _ _ (by omega), g0a, linLang_split3]
        refine ⟨_, _, _, _, rfl, hu1, sub_slice fun q hq => ?_, ?_, ?_⟩
        · refine encW_mem_sigNF (by omega) (by omega) fun c hc hp => ?_
          refine hbetw c ?_ ?_
          · by_contra hcc
            have : c * (m + 1) ≤ b * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · by_contra hcc
            have : b' * (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
        · rw [show s + (m + 1) + (τ - (m + 1)) = 1 + b' * (m + 1) + 0 by omega,
            encW_bit _ _ _ _ hb' hm, mem_bitAt]; exact ⟨_, rfl⟩
        · refine lin_fpat_slice (by omega) fun i hi => ?_
          by_cases hi' : i + 1 < m
          · rw [show s + (m + 1) + (τ - (m + 1)) + 1 + i = 1 + b' * (m + 1) + (i + 1) by omega,
              encW_bit _ _ _ _ hb' hi']
            simp [hi', mem_bitAt]
          · rw [show s + (m + 1) + (τ - (m + 1)) + 1 + i = 1 + b' * (m + 1) + m by omega,
              encW_letter _ _ _ _ hb']
            simp only [hi', if_false, code_mem_lset]
            exact ⟨hl', hvc⟩
      · refine ⟨g0b k St tm m (ls b), by simp [g0pats, letters]; exact ⟨ls b, Or.inr rfl⟩, ?_⟩
        have hc0a : (b + 1) * (m + 1) ≤ c0 * (m + 1) := Nat.mul_le_mul_right _ hc1
        have hc0b : (c0 + 1) * (m + 1) ≤ b' * (m + 1) := Nat.mul_le_mul_right _ hc2
        have e3 : (c0 + 1) * (m + 1) = c0 * (m + 1) + m + 1 := by ring
        set ρ := c0 * (m + 1) + m - b * (m + 1) with hρ
        rw [show τ + m + 1 = (m + 1) + (ρ - (m + 1)) + 1 + (τ - ρ - 1) + 1 + m by omega,
          slice_dec5 _ _ _ _ _ _ (by omega), g0b, linLang_split4]
        refine ⟨_, _, _, _, _, _, rfl, hu1, sub_slice fun q hq => ?_, ?_, sub_slice fun q hq => ?_,
          ?_, ?_⟩
        · refine encW_mem_sigNF (by omega) (by omega) fun c hc hp => ?_
          refine hbetw c ?_ ?_ ?_
          · by_contra hcc
            have : c * (m + 1) ≤ b * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · by_contra hcc
            have : c0 * (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · rintro rfl; omega
        · rw [show s + (m + 1) + (ρ - (m + 1)) = 1 + c0 * (m + 1) + m by omega,
            encW_letter _ _ _ _ (by omega), lamF, code_mem_lset]
          exact hc0l
        · refine encW_mem_sigNF (by omega) (by omega) fun c hc hp => ?_
          refine hbetw c ?_ ?_ ?_
          · by_contra hcc
            have : c * (m + 1) ≤ c0 * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · by_contra hcc
            have : b' * (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · rintro rfl; omega
        · rw [show s + (m + 1) + (ρ - (m + 1)) + 1 + (τ - ρ - 1) = 1 + b' * (m + 1) + 0 by omega,
            encW_bit _ _ _ _ hb' hm, mem_bitAt]; exact ⟨_, rfl⟩
        · refine lin_fpat_slice (by omega) fun i hi => ?_
          by_cases hi' : i + 1 < m
          · rw [show s + (m + 1) + (ρ - (m + 1)) + 1 + (τ - ρ - 1) + 1 + i =
              1 + b' * (m + 1) + (i + 1) by omega, encW_bit _ _ _ _ hb' hi']
            simp [hi', mem_bitAt]
          · rw [show s + (m + 1) + (ρ - (m + 1)) + 1 + (τ - ρ - 1) + 1 + i =
              1 + b' * (m + 1) + m by omega, encW_letter _ _ _ _ hb']
            simp only [hi', if_false, code_mem_lset]
            exact ⟨hl', hvc⟩
    · -- the `gj` patterns
      have hbits : β b j = β b' j := bval_inj hctr j hj
      refine ⟨gj k St m j (β b j), by simp [gjpats]; cases β b j <;> simp, ?_⟩
      rw [show τ + m + 1 = j + 0 + 1 + (τ - 1) + 1 + (m - j) by omega,
        slice_dec5 w s j 0 (τ - 1) (m - j) (by omega), gj, linLang_split4]
      refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_, sub_slice fun q hq => ?_, ?_, ?_⟩
      · exact lin_fpat_slice (by omega) fun i hi => encW_mem_sig (by omega) (by omega)
      · rw [slice_zero]; simp
      · rw [show s + j + 0 = 1 + b * (m + 1) + j by omega, encW_bit _ _ _ _ hb hj]; simp [one]
      · exact encW_mem_sig (by omega) (by omega)
      · rw [show s + j + 0 + 1 + (τ - 1) = 1 + b' * (m + 1) + j by omega, encW_bit _ _ _ _ hb' hj,
          hbits]; simp
      · exact lin_fpat_slice (by omega) fun i hi => encW_mem_sig (by omega) (by omega)

end G

end Proof
