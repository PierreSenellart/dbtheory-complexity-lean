import Proof.Ultra

/-!
# `δ` is a monotone diversity function extending `u`
-/

namespace Thm57

open Finset

/-! ### Sets of two elements -/

theorem sort_pair {p q : ℕ} (h : p < q) : ({p, q} : Finset ℕ).sort (· ≤ ·) = [p, q] := by
  rw [Finset.sort_insert (· ≤ ·) (fun b hb => by simp at hb; omega) (by simp; omega),
    Finset.sort_singleton]

theorem δ_pair {p q : ℕ} (h : p ≠ q) : δ {p, q} = u p q := by
  have hc : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair h
  unfold δ
  rw [if_neg (by omega), if_pos hc]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [sort_pair h']; rfl
  · rw [Finset.pair_comm, sort_pair h']; exact u_symm _ _

theorem δ_card_le_one {S : Finset ℕ} (h : S.card ≤ 1) : δ S = 0 := by
  unfold δ; rw [if_pos h]

open Classical in
theorem δ_card_ge_three {S : Finset ℕ} (h : 3 ≤ S.card) :
    δ S = ((S.card - 1 : ℕ) : ℚ≥0) + if good S then 1 else 0 := by
  unfold δ; rw [if_neg (by omega), if_neg (by omega)]

/-! ### Listings -/

theorem card_image_inj {ℓ : ℕ} {a : Fin ℓ → ℕ} (ha : Function.Injective a) :
    (univ.image a).card = ℓ := by
  rw [Finset.card_image_of_injective _ ha]; simp

theorem SigN_image {ℓ : ℕ} {a : Fin ℓ → ℕ} (ha : Function.Injective a) :
    SigN (univ.image a) = ∑ i, ∑ j, Unum (a i) (a j) := by
  unfold SigN
  rw [Finset.sum_image (fun x _ y _ h => ha h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => ha h)]

/-! ### Within a block -/

theorem u_eq_div {a b : ℕ} (hs : same a b) :
    (u a b : ℚ) = (Unum a b : ℚ) / (Qd (blk a) : ℚ) := by
  by_cases hab : a = b
  · subst hab; simp [u_self, Unum]
  · exact u_coe_same hab hs

/-- Inside one block, comparing distances is comparing numerators. -/
theorem Unum_le_of_u_le {a b a' b' : ℕ} (hs : same a b) (hs' : same a' b')
    (hx : blk a = blk a') (h : u a b ≤ u a' b') : Unum a b ≤ Unum a' b' := by
  have h' : (u a b : ℚ) ≤ (u a' b' : ℚ) := by exact_mod_cast h
  rw [u_eq_div hs, u_eq_div hs', hx] at h'
  have hQ : (0 : ℚ) < Qd (blk a') := by exact_mod_cast Qd_pos _
  have := (div_le_div_iff_of_pos_right hQ).mp h'
  exact_mod_cast this

theorem u_eq_of_Unum_eq {a b a' b' : ℕ} (hs : same a b) (hs' : same a' b')
    (hx : blk a = blk a') (h : Unum a b = Unum a' b') : u a b = u a' b' := by
  have : (u a b : ℚ) = (u a' b' : ℚ) := by rw [u_eq_div hs, u_eq_div hs', hx, h]
  exact_mod_cast this

/-- The numerator of the distance between the two a's of cluster `c` occurs only for them. -/
theorem Unum_eq_aa {a b : ℕ} (hab : a ≠ b) (hs : same a b) {c : ℕ} (hc : c < NN (blk a))
    (h : Unum a b = base (blk a) + 2 * (3 * c + 1)) :
    (a = Nat.pair (blk a) (5 * c) ∧ b = Nat.pair (blk a) (5 * c + 1)) ∨
      (a = Nat.pair (blk a) (5 * c + 1) ∧ b = Nat.pair (blk a) (5 * c)) := by
  by_cases hcl : cl a = cl b
  · rw [Unum_clus hab hcl] at h
    have hk1 := kind_ge (pt a) (pt b)
    have hk2 := kind_le (pt a) (pt b)
    have hca : cl a = c := by omega
    have hk : kind (pt a) (pt b) = 1 := by omega
    have hpne := cl_ne_of_ne hab hs hcl
    have ha5 := pt_lt a
    have hb5 := pt_lt b
    unfold kind at hk
    have hpa : pt a < 2 ∧ pt b < 2 := by
      by_contra hcon; rw [if_neg hcon] at hk; split_ifs at hk <;> omega
    have hia := ix_eq a
    have hib := ix_eq b
    have hxb := hs.2.2
    rcases (by omega : (pt a = 0 ∧ pt b = 1) ∨ (pt a = 1 ∧ pt b = 0)) with hp | hp
    · left
      exact ⟨eq_of_blk_ix (by rw [blk_pair]) (by rw [ix_pair]; omega),
        eq_of_blk_ix (by rw [blk_pair, hxb]) (by rw [ix_pair]; omega)⟩
    · right
      exact ⟨eq_of_blk_ix (by rw [blk_pair]) (by rw [ix_pair]; omega),
        eq_of_blk_ix (by rw [blk_pair, hxb]) (by rw [ix_pair]; omega)⟩
  · exfalso
    rw [Unum_cross hab hcl] at h
    unfold Mn base at h
    have : 1 ≤ blk a + 4 := by omega
    nlinarith

theorem same_pair {x i j : ℕ} (hi : i < 5 * NN x) (hj : j < 5 * NN x) :
    same (Nat.pair x i) (Nat.pair x j) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [valid, blk_pair, ix_pair, hi, hj]

theorem Unum_aa (x c : ℕ) :
    Unum (Nat.pair x (5 * c)) (Nat.pair x (5 * c + 1)) = base x + 2 * (3 * c + 1) := by
  have hne : Nat.pair x (5 * c) ≠ Nat.pair x (5 * c + 1) := by
    intro h; have := congrArg ix h; simp [ix_pair] at this
  have hcl : cl (Nat.pair x (5 * c)) = cl (Nat.pair x (5 * c + 1)) := by
    simp [cl, ix_pair]; omega
  rw [Unum_clus hne hcl]
  simp [blk_pair, cl, pt, ix_pair, kind]

/-- If two listings of sets in one block have the same distances, they read the same bits. -/
theorem wbits_eq {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') {x : ℕ}
    (hA : ∀ i, valid (a i) ∧ blk (a i) = x) (hB : ∀ i, valid (a' i) ∧ blk (a' i) = x)
    (heq : ∀ i j, Unum (a i) (a j) = Unum (a' i) (a' j)) :
    wbits x (univ.image a) = wbits x (univ.image a') := by
  -- one direction, applied twice
  have key : ∀ (a a' : Fin ℓ → ℕ), Function.Injective a → Function.Injective a' →
      (∀ i, valid (a i) ∧ blk (a i) = x) → (∀ i, valid (a' i) ∧ blk (a' i) = x) →
      (∀ i j, Unum (a i) (a j) = Unum (a' i) (a' j)) → ∀ c < NN x,
      Nat.pair x (5 * c) ∈ univ.image a → Nat.pair x (5 * c + 1) ∈ univ.image a →
      Nat.pair x (5 * c) ∈ univ.image a' ∧ Nat.pair x (5 * c + 1) ∈ univ.image a' := by
    intro a a' ha ha' hA hB heq c hc h0 h1
    simp only [mem_image, mem_univ, true_and] at h0 h1
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := h1
    have hij : i ≠ j := by
      intro h; subst h; rw [hi] at hj; have := congrArg ix hj; simp [ix_pair] at this
    have hne' : a' i ≠ a' j := fun h => hij (ha' h)
    have hs' : same (a' i) (a' j) := ⟨(hB i).1, (hB j).1, (hB i).2.trans (hB j).2.symm⟩
    have hU : Unum (a' i) (a' j) = base (blk (a' i)) + 2 * (3 * c + 1) := by
      rw [← heq, hi, hj, Unum_aa, (hB i).2]
    rcases Unum_eq_aa hne' hs' (by rw [(hB i).2]; exact hc) hU with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [(hB i).2] at h2 h3
      exact ⟨mem_image.mpr ⟨i, mem_univ _, h2⟩, mem_image.mpr ⟨j, mem_univ _, h3⟩⟩
    · rw [(hB i).2] at h2 h3
      exact ⟨mem_image.mpr ⟨j, mem_univ _, h3⟩, mem_image.mpr ⟨i, mem_univ _, h2⟩⟩
  unfold wbits
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  congr 1
  by_cases h : Nat.pair x (5 * c) ∈ univ.image a ∧ Nat.pair x (5 * c + 1) ∈ univ.image a
  · obtain ⟨h1, h2⟩ := key a a' ha ha' hA hB heq c hc h.1 h.2
    simp [h.1, h.2, h1, h2]
  · by_cases h' : Nat.pair x (5 * c) ∈ univ.image a' ∧ Nat.pair x (5 * c + 1) ∈ univ.image a'
    · exact absurd (key a' a ha' ha hB hA (fun i j => (heq i j).symm) c hc h'.1 h'.2) h
    · rw [Bool.and_eq_false_iff.mpr ?_, Bool.and_eq_false_iff.mpr ?_]
      · by_contra hh; push_neg at hh
        simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hh
        exact h' hh
      · by_contra hh; push_neg at hh
        simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hh
        exact h hh

/-! ### Separation of blocks -/

/-- A set of more than five elements of one block has two elements in different clusters. -/
theorem exists_cross {S : Finset ℕ} {x : ℕ} (hS : ∀ a ∈ S, valid a ∧ blk a = x)
    (hc : 5 < S.card) : ∃ a ∈ S, ∃ b ∈ S, cl a ≠ cl b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a0, ha0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : S ⊆ (range 5).image (fun j => Nat.pair x (5 * cl a0 + j)) := by
    intro b hb
    rw [mem_image]
    refine ⟨pt b, mem_range.mpr (pt_lt b), ?_⟩
    exact eq_of_blk_ix (by rw [blk_pair, (hS b hb).2]) (by rw [ix_pair, ix_eq b, hcon a0 ha0 b hb])
  have := card_le_card hsub
  have h5 := card_image_le (s := range 5) (f := fun j => Nat.pair x (5 * cl a0 + j))
  simp at h5
  omega

/-- A set of more than `NN x` elements of block `x` has two elements in one cluster. -/
theorem exists_clus {S : Finset ℕ} {x : ℕ} (hS : ∀ a ∈ S, valid a ∧ blk a = x)
    (hc : NN x < S.card) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ cl a = cl b := by
  have := exists_ne_map_eq_of_card_lt_of_maps_to (t := range (NN x)) (s := S) (f := cl)
    (by simpa using hc) (fun a ha => by
      have := cl_lt (hS a ha).1; rw [(hS a ha).2] at this; simpa using this)
  obtain ⟨a, ha, b, hb, hne, heq⟩ := this
  exact ⟨a, ha, b, hb, hne, heq⟩

/-! ### Monotonicity -/

theorem good_mono {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') (h : ∀ i j, u (a i) (a j) ≤ u (a' i) (a' j))
    (hg : good (univ.image a)) : good (univ.image a') := by
  set A := univ.image a
  set B := univ.image a'
  have hmemA : ∀ c ∈ A, ∃ i, a i = c := fun c hc => by simpa [A] using hc
  have hmemB : ∀ c ∈ B, ∃ i, a' i = c := fun c hc => by simpa [B] using hc
  rcases hg with ⟨c, hc, d, hd, hcd⟩ | ⟨x, hA, hcard, hcond⟩
  · obtain ⟨i, rfl⟩ := hmemA c hc
    obtain ⟨j, rfl⟩ := hmemA d hd
    left
    refine ⟨a' i, by simp [B], a' j, by simp [B], le_antisymm (u_le_one _ _) ?_⟩
    rw [← hcd]; exact h i j
  by_cases hsp : ∃ c ∈ B, ∃ d ∈ B, u c d = 1
  · exact Or.inl hsp
  right
  push_neg at hsp
  -- `B` lies in one block
  have hsB : ∀ i j, i ≠ j → same (a' i) (a' j) := fun i j hij => by
    by_contra hs
    exact hsp _ (by simp [B]) _ (by simp [B]) (u_coe_not_same (fun e => hij (ha' e)) hs)
  have h0 : (0 : ℕ) < ℓ := by omega
  have h1 : (1 : ℕ) < ℓ := by omega
  set i0 : Fin ℓ := ⟨0, h0⟩
  set i1 : Fin ℓ := ⟨1, h1⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set y := blk (a' i0)
  have hB : ∀ i, valid (a' i) ∧ blk (a' i) = y := fun i => by
    by_cases hi : i = i0
    · subst hi; exact ⟨(hsB _ _ hi01).1, rfl⟩
    · exact ⟨(hsB _ _ hi).1, (hsB _ _ hi).2.2⟩
  have hAi : ∀ i, valid (a i) ∧ blk (a i) = x := fun i => hA _ (by simp [A])
  have hsA : ∀ i j, same (a i) (a j) := fun i j =>
    ⟨(hAi i).1, (hAi j).1, (hAi i).2.trans (hAi j).2.symm⟩
  have hsB' : ∀ i j, same (a' i) (a' j) := fun i j =>
    ⟨(hB i).1, (hB j).1, (hB i).2.trans (hB j).2.symm⟩
  have hcardA : A.card = ℓ := card_image_inj ha
  have hcardB : B.card = ℓ := card_image_inj ha'
  -- the blocks agree
  have hxy : x = y := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso
      obtain ⟨c, hc, d, hd, hcd⟩ := exists_cross hA (by have := two_le_NN x; omega)
      obtain ⟨i, rfl⟩ := hmemA c hc
      obtain ⟨j, rfl⟩ := hmemA d hd
      have hij : i ≠ j := by rintro rfl; exact hcd rfl
      have e1 := u_cross (fun e => hij (ha e)) (hsA i j) hcd
      have e2 := (u_in_block (fun e => hij (ha' e)) (hsB' i j)).2
      have e3 : (u (a i) (a j) : ℚ) ≤ u (a' i) (a' j) := by exact_mod_cast h i j
      rw [(hAi i).2] at e1
      rw [(hB i).2] at e2
      linarith [Mv_anti hlt]
    · exact heq
    · exfalso
      have hNN : NN y ≤ NN x := by unfold NN; have := Nat.size_le_size hgt.le; omega
      obtain ⟨c, hc, d, hd, hne, hcd⟩ := exists_clus (S := B) (x := y)
        (fun c hc => by obtain ⟨i, rfl⟩ := hmemB c hc; exact hB i)
        (by have := two_le_NN x; omega)
      obtain ⟨i, rfl⟩ := hmemB c hc
      obtain ⟨j, rfl⟩ := hmemB d hd
      have hij : i ≠ j := by rintro rfl; exact hne rfl
      have e1 := (u_clus hne (hsB' i j) hcd).2
      have e2 := (u_in_block (fun e => hij (ha e)) (hsA i j)).1
      have e3 : (u (a i) (a j) : ℚ) ≤ u (a' i) (a' j) := by exact_mod_cast h i j
      rw [(hB i).2] at e1
      rw [(hAi i).2] at e2
      linarith [hi_le_lo hgt]
  subst hxy
  have hle : ∀ i j, Unum (a i) (a j) ≤ Unum (a' i) (a' j) := fun i j =>
    Unum_le_of_u_le (hsA i j) (hsB' i j) ((hAi i).2.trans (hB i).2.symm) (h i j)
  have hsum : SigN A ≤ SigN B := by
    rw [SigN_image ha, SigN_image ha']
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
  refine ⟨blk (a' i0), fun c hc => ?_, by rw [hcardB, ← hcardA, hcard], ?_⟩
  · obtain ⟨i, rfl⟩ := hmemB c hc; exact hB i
  rcases hcond with hlt | ⟨heq, hP⟩
  · exact Or.inl (lt_of_lt_of_le hlt hsum)
  rcases lt_or_eq_of_le hsum with hlt | heq'
  · exact Or.inl (heq ▸ hlt)
  right
  refine ⟨heq' ▸ heq, ?_⟩
  -- equal sums force equal distances
  have hall : ∀ i j, Unum (a i) (a j) = Unum (a' i) (a' j) := by
    have e : ∑ p : Fin ℓ × Fin ℓ, Unum (a p.1) (a p.2) = ∑ p : Fin ℓ × Fin ℓ, Unum (a' p.1) (a' p.2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← SigN_image ha, ← SigN_image ha']
      exact heq'
    have := (Finset.sum_eq_sum_iff_of_le (fun p _ => hle p.1 p.2)).mp e
    exact fun i j => this (i, j) (mem_univ _)
  unfold Pv at hP ⊢
  rw [← wbits_eq ha ha' hAi hB hall]
  exact hP

theorem δ_mono : Problem.IsMonotone u δ := by
  intro ℓ a a' ha ha' h
  have hcA := card_image_inj ha
  have hcB := card_image_inj ha'
  rcases (by omega : ℓ ≤ 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ) with hl | hl | hl
  · rw [δ_card_le_one (by omega), δ_card_le_one (by omega)]
  · subst hl
    have e : ∀ (b : Fin 2 → ℕ), univ.image b = {b 0, b 1} := fun b => by
      ext c; simp [Fin.exists_fin_two, eq_comm]
    have hne : a 0 ≠ a 1 := fun e => by have := ha e; simp at this
    have hne' : a' 0 ≠ a' 1 := fun e => by have := ha' e; simp at this
    rw [e, e, δ_pair hne, δ_pair hne']
    exact h 0 1
  · rw [δ_card_ge_three (by omega), δ_card_ge_three (by omega), hcA, hcB]
    gcongr
    by_cases hg : good (univ.image a)
    · rw [if_pos hg, if_pos (good_mono hl ha ha' h hg)]
    · rw [if_neg hg]; split_ifs <;> simp

/-! ### Diversity function -/

open Classical in
theorem δ_eq_zero_iff {S : Finset ℕ} (hS : S.Nonempty) : δ S = 0 ↔ S.card = 1 := by
  have h1 := card_pos.mpr hS
  constructor
  · intro h
    by_contra hc
    rcases (by omega : S.card = 2 ∨ 3 ≤ S.card) with h2 | h3
    · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h2
      rw [δ_pair hpq] at h
      exact (u_pos hpq).ne' h
    · rw [δ_card_ge_three h3] at h
      have : (2 : ℚ≥0) ≤ ((S.card - 1 : ℕ) : ℚ≥0) := by exact_mod_cast (by omega : 2 ≤ S.card - 1)
      have : (0 : ℚ≥0) < ((S.card - 1 : ℕ) : ℚ≥0) + if good S then 1 else 0 := by
        apply lt_of_lt_of_le _ (le_add_of_nonneg_right (by split_ifs <;> simp))
        exact lt_of_lt_of_le (by norm_num) this
      exact this.ne' h
  · intro h; exact δ_card_le_one (by omega)

theorem δ_diversity : Problem.IsDiversityFunction u δ := by
  refine ⟨fun S hS => δ_eq_zero_iff hS, fun a b => ?_, fun f hf S hS => ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [Finset.pair_eq_singleton, δ_card_le_one (by simp), u_self]
    · exact δ_pair hab
  · set ℓ := S.card
    let a : Fin ℓ → ℕ := fun i => S.orderEmbOfFin rfl i
    have ha : Function.Injective a := (S.orderEmbOfFin rfl).injective
    have hA : univ.image a = S := Finset.image_orderEmbOfFin_univ S rfl
    let a' : Fin ℓ → ℕ := fun i => f (a i)
    have ha' : Function.Injective a' := f.injective.comp ha
    have hB : univ.image a' = S.map f.toEmbedding := by
      rw [← hA, Finset.map_eq_image, Finset.image_image]; rfl
    have h1 := δ_mono ℓ a a' ha ha' (fun i j => (hf (a i) (a j)).le)
    have h2 := δ_mono ℓ a' a ha' ha (fun i j => (hf (a i) (a j)).ge)
    rw [hA, hB] at h1 h2
    exact le_antisymm h1 h2

end Thm57
