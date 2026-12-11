import Proof.MemBasic

/-!
# Numbers on the wide positions

The positions are the pairs of elements, ordered lexicographically by a guessed linear
order. Ripple-carry certificates compute additions; every number below `2 ^ (n * n)` is
written by some set of positions.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable {A : Type} [Finite A] {O : A → A → Prop}

theorem isLinOrd_wide (h : IsLinOrd O) : IsLinOrd (wideLe O) := isLinOrd_lexRel h h

/-- The number of wide positions. -/
noncomputable def nW (A : Type) : ℕ := ({w : A × A | True} : Set (A × A)).ncard

theorem minPos_iff (h : IsLinOrd O) (w : A × A) :
    MinPos (wideLe O) (fun _ => True) w ↔ minW O w := by
  obtain ⟨a, b⟩ := w
  rw [show (fun _ : A × A => True) = WidePosn (fun _ : A => True) from rfl, minPos_wide h]
  simp [MinPos, minW, isMinO]

theorem maxPos_iff (h : IsLinOrd O) (w : A × A) :
    MaxPos (wideLe O) (fun _ => True) w ↔ maxW O w := by
  obtain ⟨a, b⟩ := w
  rw [show (fun _ : A × A => True) = WidePosn (fun _ : A => True) from rfl, maxPos_wide h]
  simp [MaxPos, maxW, isMaxO]

theorem succPos_iff (h : IsLinOrd O) (w w' : A × A) :
    SuccPos (wideLe O) (fun _ => True) w w' ↔ succW O w w' := by
  obtain ⟨a, b⟩ := w
  obtain ⟨a', b'⟩ := w'
  rw [show (fun _ : A × A => True) = WidePosn (fun _ : A => True) from rfl, succPos_wide h]
  simp [SuccPos, succW, succO, MinPos, MaxPos, isMinO, isMaxO]

theorem iff_xor {s x y c : Prop} : (s ↔ (x ↔ (y ↔ c))) ↔ (s ↔ Xor x (Xor y c)) := by
  by_cases hs : s <;> by_cases hx : x <;> by_cases hy : y <;> by_cases hc : c <;> simp [Xor, *]

theorem num_congr {s s' : A × A → Prop} (h : ∀ w, s w ↔ s' w) : num O s = num O s' :=
  binNum_congr h

theorem num_ripple (h : IsLinOrd O) {x y s c : A × A → Prop} (hr : Ripple O x y s c) :
    num O s = num O x + num O y := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have := binNum_ripple (isLinOrd_wide h) (nW A) (fun _ => True) c False False rfl
    (fun w _ => iff_xor.mp (h1 w))
    (fun w w' hs => h2 w w' ((succPos_iff h w w').mp hs))
    (fun w hm => iff_false_intro (h3 w ((minPos_iff h w).mp hm)))
    (fun w hm => iff_of_false (fun h => h) (h4 w ((maxPos_iff h w).mp hm)))
    (fun _ => Iff.rfl)
  simpa [num] using this

theorem num_lt (h : IsLinOrd O) (s : A × A → Prop) : num O s < 2 ^ nW A :=
  binNum_lt_two_pow (isLinOrd_wide h) (nW A) (fun _ => True) rfl s

theorem bits_of_num_eq (h : IsLinOrd O) {s s' : A × A → Prop} (he : num O s = num O s') :
    ∀ w, s w ↔ s' w := fun w =>
  binNum_inj_on (isLinOrd_wide h) (nW A) (fun _ => True) rfl s s' he w trivial

theorem exists_ripple_of (h : IsLinOrd O) {x y s : A × A → Prop}
    (he : num O s = num O x + num O y) : ∃ c, Ripple O x y s c := by
  have hs := num_lt h s
  unfold num at he hs
  obtain ⟨s', c, h1, h2, h3, h4, h5⟩ :=
    exists_ripple (isLinOrd_wide h) (nW A) (fun _ => True) x y False rfl (by
      simp only [if_false, Nat.add_zero]
      omega)
  have hbits : ∀ w, s w ↔ s' w := bits_of_num_eq h (by
    unfold num
    rw [he, h5]
    simp)
  refine ⟨c, fun w => ?_, fun w w' hs => h2 w w' ((succPos_iff h w w').mpr hs),
    fun w hm hc => (h3 w ((minPos_iff h w).mpr hm)).mp hc,
    fun w hm => h4 w ((maxPos_iff h w).mpr hm)⟩
  rw [hbits w, iff_xor]
  exact h1 w trivial

theorem exists_num (h : IsLinOrd O) : ∀ k, k < 2 ^ nW A → ∃ s : A × A → Prop, num O s = k
  | 0, _ => ⟨fun _ => False, by simp [num]⟩
  | k + 1, hk => by
    classical
    obtain ⟨s, hs⟩ := exists_num h k (by omega)
    obtain ⟨s', c, -, -, -, -, h5⟩ := exists_ripple (isLinOrd_wide h) (nW A) (fun _ => True)
      s (fun _ => False) True rfl (by
        unfold num at hs
        simp only [binNum_bot, if_true, Nat.add_zero]
        omega)
    refine ⟨s', ?_⟩
    unfold num at hs ⊢
    rw [h5, hs]
    simp

open Classical in
theorem num_min_single (h : IsLinOrd O) [Nonempty A] (C : Prop) :
    num O (fun w => C ∧ minW O w) = if C then 1 else 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, ∀ y, O a₀ y := by
    letI := h.toLinearOrder
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.min' Finset.univ_nonempty, fun y => Finset.min'_le _ _ (Finset.mem_univ y)⟩
  by_cases hC : C
  · have hset : {w : A × A | True ∧ (C ∧ minW O w)} = {(a₀, a₀)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_setOf_eq, true_and, hC, Set.mem_singleton_iff, Prod.mk.injEq, minW,
        isMinO]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h.2.2.1 _ _ (h1 a₀) (ha₀ a), h.2.2.1 _ _ (h2 a₀) (ha₀ b)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨ha₀, ha₀⟩
    rw [if_pos hC, num, binNum, hset, finsum_mem_singleton]
    have : bitRank (wideLe O) (fun _ => True) (a₀, a₀) = 0 := by
      unfold bitRank
      rw [Set.ncard_eq_zero]
      ext ⟨a, b⟩
      simp only [Set.mem_setOf_eq, true_and, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hne
      apply hne
      rcases hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h.2.2.1 _ _ h1 (ha₀ a)) h2
      · simp only at h1 h2
        rw [h1, h.2.2.1 _ _ h2 (ha₀ b)]
    rw [this, pow_zero]
  · rw [if_neg hC]
    rw [num_congr (s' := fun _ => False) (fun w => by simp [hC])]
    simp [num]

theorem num_rank (h : IsLinOrd O) [Nonempty A] (b : A) :
    num O (fun w => isMinO O w.1 ∧ w.2 = b) =
      2 ^ ({y : A | O y b ∧ y ≠ b} : Set A).ncard := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, ∀ y, O a₀ y := by
    letI := h.toLinearOrder
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.min' Finset.univ_nonempty, fun y => Finset.min'_le _ _ (Finset.mem_univ y)⟩
  have := binNum_wide_bot (Posn := fun _ : A => True) h ha₀ (fun y => y = b)
  unfold num isMinO
  rw [show (fun _ : A × A => True) = WidePosn (fun _ : A => True) from rfl, this, binNum]
  have hset : {p : A | True ∧ p = b} = {b} := by ext; simp
  rw [hset, finsum_mem_singleton]
  unfold bitRank
  congr 2
  ext y
  simp

theorem nW_eq (A : Type) [Fintype A] : nW A = Fintype.card A * Fintype.card A := by
  unfold nW
  rw [show ({w : A × A | True} : Set (A × A)) = Set.univ from rfl, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod]

end ProofDC.Mem
