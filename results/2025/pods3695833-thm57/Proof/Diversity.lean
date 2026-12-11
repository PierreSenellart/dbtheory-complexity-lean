import Proof.Defs

/-!
# `δ` is a monotone diversity function extending `u`
-/

namespace Proof

open Problem Finset

/-! ### Images and kernels -/

theorem card_image_le_of_ker {ι : Type} (s : Finset ι) (g g' : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, g' i = g' j → g i = g j) :
    (s.image g).card ≤ (s.image g').card := by
  classical
  let f : ℕ → ℕ := fun c => if hc : ∃ i ∈ s, g' i = c then g hc.choose else 0
  apply Finset.card_le_card_of_surjOn f
  intro t ht
  simp only [coe_image, Set.mem_image, mem_coe] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  refine ⟨g' i, by simp only [coe_image, Set.mem_image, mem_coe]; exact ⟨i, hi, rfl⟩, ?_⟩
  have hc : ∃ i' ∈ s, g' i' = g' i := ⟨i, hi, rfl⟩
  simp only [f, dite_cond_eq_true (eq_true hc)]
  exact h _ hc.choose_spec.1 _ hi hc.choose_spec.2

theorem ker_of_card_eq {ι : Type} (s : Finset ι) (g g' : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, g' i = g' j → g i = g j)
    (hc : (s.image g).card = (s.image g').card) :
    ∀ i ∈ s, ∀ j ∈ s, g i = g j → g' i = g' j := by
  classical
  let f : ℕ → ℕ := fun c => if hc : ∃ i ∈ s, g' i = c then g hc.choose else 0
  have hf : ∀ i ∈ s, f (g' i) = g i := by
    intro i hi
    have hc : ∃ i' ∈ s, g' i' = g' i := ⟨i, hi, rfl⟩
    simp only [f, dite_cond_eq_true (eq_true hc)]
    exact h _ hc.choose_spec.1 _ hi hc.choose_spec.2
  have hmaps : Set.MapsTo f ↑(s.image g') ↑(s.image g) := by
    intro c hc'
    simp only [coe_image, Set.mem_image, mem_coe] at hc' ⊢
    obtain ⟨i, hi, rfl⟩ := hc'
    exact ⟨i, hi, (hf i hi).symm⟩
  have hsurj : Set.SurjOn f ↑(s.image g') ↑(s.image g) := by
    intro t ht
    simp only [coe_image, Set.mem_image, mem_coe] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact ⟨g' i, by simp only [coe_image, Set.mem_image, mem_coe]; exact ⟨i, hi, rfl⟩, hf i hi⟩
  have hinj := Finset.injOn_of_surjOn_of_card_le f hmaps hsurj hc.ge
  intro i hi j hj hij
  apply hinj (by simp only [coe_image, Set.mem_image, mem_coe]; exact ⟨i, hi, rfl⟩)
    (by simp only [coe_image, Set.mem_image, mem_coe]; exact ⟨j, hj, rfl⟩)
  rw [hf i hi, hf j hj, hij]

theorem card_image_eq_of_ker {ι : Type} (s : Finset ι) (g g' : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j ↔ g' i = g' j) :
    (s.image g).card = (s.image g').card :=
  le_antisymm (card_image_le_of_ker s g g' fun i hi j hj => (h i hi j hj).mpr)
    (card_image_le_of_ker s g' g fun i hi j hj => (h i hi j hj).mp)

/-! ### Bounds -/

theorem shr_eq_zero_of_mem {S : Finset ℕ} {x h : ℕ} (hx : x ∈ S) (hh : S.sup Nat.size ≤ h) :
    x >>> h = 0 := by
  have h1 : Nat.size x ≤ h := le_trans (Finset.le_sup (f := Nat.size) hx) hh
  have := (shr_eq_iff x 0 h).mpr (by simpa using h1)
  simpa using this

theorem bc_eq_one {S : Finset ℕ} (hS : S.Nonempty) {h : ℕ} (hh : S.sup Nat.size ≤ h) :
    bc S h = 1 := by
  unfold bc
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact shr_eq_zero_of_mem hx hh
  · rintro rfl
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, hx, shr_eq_zero_of_mem hx hh⟩

theorem bc_pos {S : Finset ℕ} (hS : S.Nonempty) (h : ℕ) : 1 ≤ bc S h := by
  unfold bc
  exact Finset.card_pos.mpr (hS.image _)

theorem bc_zero (S : Finset ℕ) : bc S 0 = S.card := by
  unfold bc; simp

theorem Pw_eq {S : Finset ℕ} (hS : S.Nonempty) {N : ℕ} (hN : bnd S ≤ N) :
    Pw S = ∑ h ∈ Finset.Ico 1 N, wt h * (bc S h - 1) := by
  unfold Pw
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ bnd S by unfold bnd; omega) hN]
  rw [Finset.sum_eq_zero (s := Finset.Ico (bnd S) N), add_zero]
  intro h hh
  rw [Finset.mem_Ico] at hh
  rw [bc_eq_one hS (by unfold bnd at hh; omega)]
  simp

theorem wt_pos (h : ℕ) : 0 < wt h := by
  unfold wt; split_ifs <;> positivity

theorem wt_even (h : ℕ) (hh : 1 ≤ h) : 2 ∣ wt h := by
  unfold wt
  split_ifs with h1
  · exact dvd_refl 2
  · exact dvd_pow_self 2 (by omega)

theorem Pw_even (S : Finset ℕ) : 2 ∣ Pw S := by
  unfold Pw
  apply Finset.dvd_sum
  intro h hh
  rw [Finset.mem_Ico] at hh
  exact Dvd.dvd.mul_right (wt_even h hh.1) _

/-! ### Shapes -/

/-- Two listings have the same shape when they have the same blocks at every level. -/
def Shape {ℓ : ℕ} (a a' : Fin ℓ → ℕ) : Prop :=
  ∀ i j h, a i >>> h = a j >>> h ↔ a' i >>> h = a' j >>> h

theorem bc_image (ℓ : ℕ) (a : Fin ℓ → ℕ) (h : ℕ) :
    bc (univ.image a) h = (univ.image fun i => a i >>> h).card := by
  unfold bc; rw [Finset.image_image]; rfl

theorem bc_shape {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (hs : Shape a a') (h : ℕ) :
    bc (univ.image a) h = bc (univ.image a') h := by
  rw [bc_image, bc_image]
  exact card_image_eq_of_ker _ _ _ fun i _ j _ => hs i j h

theorem nodes_shape {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (hs : Shape a a') (j : ℕ) :
    nodes (univ.image a) j = nodes (univ.image a') j := by
  unfold nodes; rw [bc_shape hs, bc_shape hs]

theorem covP_shape {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') (hs : Shape a a') (j : ℕ) (i : Fin ℓ) :
    covP (univ.image a) j (a i) ↔ covP (univ.image a') j (a' i) := by
  unfold covP
  simp only [mem_image, mem_univ, true_and, ne_eq, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨y, h1, h2⟩, ⟨y2, z, h3, h4, h5⟩⟩
    refine ⟨⟨y, (hs _ _ _).mp h1, fun h => h2 ((hs _ _ _).mpr h)⟩,
      ⟨y2, z, fun h => h3 (congrArg a (ha' h)), (hs _ _ _).mp h4, (hs _ _ _).mp h5⟩⟩
  · rintro ⟨⟨y, h1, h2⟩, ⟨y2, z, h3, h4, h5⟩⟩
    refine ⟨⟨y, (hs _ _ _).mpr h1, fun h => h2 ((hs _ _ _).mp h)⟩,
      ⟨y2, z, fun h => h3 (congrArg a' (ha h)), (hs _ _ _).mpr h4, (hs _ _ _).mpr h5⟩⟩

theorem cov_shape {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') (hs : Shape a a') (j : ℕ) :
    cov (univ.image a) j = cov (univ.image a') j := by
  classical
  unfold cov
  rw [Finset.filter_image, Finset.filter_image, Finset.image_image, Finset.image_image]
  have hf : (univ.filter fun i => covP (univ.image a) j (a i)) =
      (univ.filter fun i => covP (univ.image a') j (a' i)) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; exact covP_shape ha ha' hs j i
  rw [hf]
  exact card_image_eq_of_ker _ ((fun x => x >>> (j + 1)) ∘ a) ((fun x => x >>> (j + 1)) ∘ a')
    (fun i _ k _ => hs i k (j + 1))

theorem bfold_succ (S : Finset ℕ) (N : ℕ) :
    bfold S (N + 1) = bstep (decide (0 < nodes S N)) (cov S N) N (bfold S N) := by
  unfold bfold
  rw [List.range_succ, List.foldl_append]
  rfl

theorem nodes_eq_zero {S : Finset ℕ} (hS : S.Nonempty) {j : ℕ} (hj : S.sup Nat.size ≤ j) :
    nodes S j = 0 := by
  unfold nodes; rw [bc_eq_one hS hj, bc_eq_one hS (by omega)]

theorem cov_eq_zero {S : Finset ℕ} {j : ℕ} (hj : S.sup Nat.size ≤ j) : cov S j = 0 := by
  classical
  unfold cov
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  rintro x hx ⟨⟨y, hy, -, hne⟩, -⟩
  exact hne (by rw [shr_eq_zero_of_mem hy hj, shr_eq_zero_of_mem hx hj])

theorem bstep_id (j : ℕ) (s : BSt) : bstep false 0 j s = s := by
  unfold bstep; split_ifs <;> simp_all

theorem bfold_stable {S : Finset ℕ} (hS : S.Nonempty) {N : ℕ} (hN : bnd S ≤ N) :
    bfold S N = bfold S (bnd S) := by
  induction N with
  | zero => unfold bnd at hN; omega
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [h]
    · rw [bfold_succ, ih (by omega), nodes_eq_zero hS (by unfold bnd at h; omega),
        cov_eq_zero (by unfold bnd at h; omega)]
      simpa using bstep_id N _

theorem bfold_shape {ℓ : ℕ} {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') (hs : Shape a a') (N : ℕ) :
    bfold (univ.image a) N = bfold (univ.image a') N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [bfold_succ, bfold_succ, ih, nodes_shape hs, cov_shape ha ha' hs]

theorem β_shape {ℓ : ℕ} (hℓ : 0 < ℓ) {a a' : Fin ℓ → ℕ} (ha : Function.Injective a)
    (ha' : Function.Injective a') (hs : Shape a a') :
    β (univ.image a) = β (univ.image a') := by
  have hne : (univ.image a).Nonempty := (univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩).image _
  have hne' : (univ.image a').Nonempty := (univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩).image _
  unfold β
  rw [← bfold_stable hne (le_max_left (bnd (univ.image a)) (bnd (univ.image a'))),
    ← bfold_stable hne' (le_max_right (bnd (univ.image a)) (bnd (univ.image a'))),
    bfold_shape ha ha' hs]

/-! ### `δ` on small sets -/

theorem δ_pair {x y : ℕ} (hxy : x ≠ y) : δ {x, y} = (ud x y : ℚ≥0) := by
  have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
  unfold δ
  rw [dite_cond_eq_true (eq_true hc)]
  rcases lt_or_gt_of_ne hxy with h | h
  · have h1 : ({x, y} : Finset ℕ).min' (Finset.card_pos.mp (by omega)) = x := by
      apply le_antisymm (Finset.min'_le _ _ (by simp))
      apply Finset.le_min'; intro z hz; simp at hz; omega
    have h2 : ({x, y} : Finset ℕ).max' (Finset.card_pos.mp (by omega)) = y := by
      apply le_antisymm _ (Finset.le_max' _ _ (by simp))
      apply Finset.max'_le; intro z hz; simp at hz; omega
    rw [h1, h2]
  · have h1 : ({x, y} : Finset ℕ).min' (Finset.card_pos.mp (by omega)) = y := by
      apply le_antisymm (Finset.min'_le _ _ (by simp))
      apply Finset.le_min'; intro z hz; simp at hz; omega
    have h2 : ({x, y} : Finset ℕ).max' (Finset.card_pos.mp (by omega)) = x := by
      apply le_antisymm _ (Finset.le_max' _ _ (by simp))
      apply Finset.max'_le; intro z hz; simp at hz; omega
    rw [h1, h2, ud_comm]

theorem δ_big {S : Finset ℕ} (hS : 3 ≤ S.card) :
    δ S = ((Pw S + if β S then 1 else 0 : ℕ) : ℚ≥0) := by
  unfold δ
  rw [dif_neg (by omega), if_neg (by omega)]

theorem δ_small {S : Finset ℕ} (hS : S.card ≤ 1) : δ S = 0 := by
  unfold δ
  rw [dif_neg (by omega), if_pos hS]

theorem bc_one_ge_two {S : Finset ℕ} (hS : 3 ≤ S.card) : 2 ≤ bc S 1 := by
  by_contra hlt
  have h1 : bc S 1 = 1 := by
    have := bc_pos (S := S) (Finset.card_pos.mp (by omega)) 1; omega
  unfold bc at h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  have hsub : S ⊆ {2 * c, 2 * c + 1} := by
    intro x hx
    have : x >>> 1 = c := by
      have : x >>> 1 ∈ S.image (· >>> 1) := Finset.mem_image_of_mem _ hx
      rw [hc] at this; simpa using this
    have hx2 : x = 2 * (x >>> 1) + x % 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    simp only [mem_insert, mem_singleton]; omega
  have := Finset.card_le_card hsub
  have := Finset.card_le_two (a := 2 * c) (b := 2 * c + 1)
  omega

theorem Pw_pos {S : Finset ℕ} (hS : 3 ≤ S.card) : 0 < Pw S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hb : 2 ≤ bnd S := by
    by_contra hb
    have h0 : S.sup Nat.size = 0 := by unfold bnd at hb; omega
    have : S ⊆ {0} := by
      intro x hx
      have := Finset.le_sup (f := Nat.size) hx
      rw [h0] at this
      simpa [Nat.size_eq_zero] using Nat.le_zero.mp this
    have := Finset.card_le_card this
    simp at this; omega
  unfold Pw
  apply Finset.sum_pos'
  · intro i _; exact Nat.zero_le _
  · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have := bc_one_ge_two hS
    have := wt_pos 1
    apply Nat.mul_pos this; omega

/-! ### Monotonicity -/

theorem size_le_of_u_le {x y x' y' : ℕ} (h : u x y ≤ u x' y') :
    Nat.size (x ^^^ y) ≤ Nat.size (x' ^^^ y') := by
  unfold u at h
  rw [← ud_le_iff]; exact_mod_cast h

theorem card_image_inj {ℓ : ℕ} {a : Fin ℓ → ℕ} (ha : Function.Injective a) :
    (univ.image a).card = ℓ := by
  rw [Finset.card_image_of_injective _ ha]; simp

theorem δ_monotone : IsMonotone u δ := by
  intro ℓ a a' ha ha' hle
  have hc := card_image_inj ha
  have hc' := card_image_inj ha'
  -- kernel inclusion at every level
  have hker : ∀ h i j, a' i >>> h = a' j >>> h → a i >>> h = a j >>> h := by
    intro h i j e
    rw [shr_eq_iff] at e ⊢
    exact le_trans (size_le_of_u_le (hle i j)) e
  rcases Nat.lt_or_ge ℓ 3 with hl | hl
  · interval_cases ℓ
    · rw [δ_small (by omega)]; exact bot_le
    · rw [δ_small (by omega)]; exact bot_le
    · have e1 : univ.image a = {a 0, a 1} := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      have e2 : univ.image a' = {a' 0, a' 1} := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      rw [e1, e2, δ_pair (fun h => by have := ha h; simp at this),
        δ_pair (fun h => by have := ha' h; simp at this)]
      exact hle 0 1
  · rw [δ_big (by omega), δ_big (by omega)]
    have hne : (univ.image a).Nonempty := Finset.card_pos.mp (by omega)
    have hne' : (univ.image a').Nonempty := Finset.card_pos.mp (by omega)
    set N := max (bnd (univ.image a)) (bnd (univ.image a'))
    have hbc : ∀ h, bc (univ.image a) h ≤ bc (univ.image a') h := by
      intro h
      rw [bc_image, bc_image]
      exact card_image_le_of_ker _ _ _ fun i _ j _ => hker h i j
    have hP : Pw (univ.image a) ≤ Pw (univ.image a') := by
      rw [Pw_eq hne (le_max_left _ _), Pw_eq hne' (le_max_right _ _)]
      apply Finset.sum_le_sum
      intro h _
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hbc h) 1)
    rcases Nat.lt_or_ge (Pw (univ.image a)) (Pw (univ.image a')) with hlt | hge
    · obtain ⟨m, hm⟩ := Pw_even (univ.image a)
      obtain ⟨m', hm'⟩ := Pw_even (univ.image a')
      have : Pw (univ.image a) + 2 ≤ Pw (univ.image a') := by omega
      exact_mod_cast (by split_ifs <;> omega)
    · have heq : Pw (univ.image a) = Pw (univ.image a') := le_antisymm hP hge
      -- all block counts agree
      have hbceq : ∀ h, bc (univ.image a) h = bc (univ.image a') h := by
        intro h
        rcases Nat.eq_zero_or_pos h with rfl | hpos
        · rw [bc_zero, bc_zero, hc, hc']
        rcases Nat.lt_or_ge h N with hN | hN
        · rw [Pw_eq hne (le_max_left _ _), Pw_eq hne' (le_max_right _ _)] at heq
          have := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
            Nat.mul_le_mul_left (wt i) (Nat.sub_le_sub_right (hbc i) 1))).mp heq h
            (Finset.mem_Ico.mpr ⟨hpos, hN⟩)
          have h1 := Nat.eq_of_mul_eq_mul_left (wt_pos h) this
          have := bc_pos hne h
          have := bc_pos hne' h
          omega
        · rw [bc_eq_one hne (by simp only [N, bnd] at hN; omega),
            bc_eq_one hne' (by simp only [N, bnd] at hN; omega)]
      have hs : Shape a a' := by
        intro i j h
        refine ⟨fun e => ?_, hker h i j⟩
        have := ker_of_card_eq univ (fun i => a i >>> h) (fun i => a' i >>> h)
          (fun i _ j _ => hker h i j) (by rw [← bc_image, ← bc_image]; exact hbceq h)
        exact this i (mem_univ _) j (mem_univ _) e
      rw [heq, β_shape (by omega) ha ha' hs]

/-! ### Diversity function -/

theorem δ_eq_zero_iff (S : Finset ℕ) (hS : S.Nonempty) : δ S = 0 ↔ S.card = 1 := by
  have h1 := Finset.card_pos.mpr hS
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_ge S.card 3 with h3 | h3
    · have h2 : S.card = 2 := by omega
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      rw [δ_pair hxy] at h
      have : ud x y = 0 := by exact_mod_cast h
      exact hxy ((ud_eq_zero x y).mp this)
    · rw [δ_big h3] at h
      have : Pw S + (if β S then 1 else 0) = 0 := by exact_mod_cast h
      have := Pw_pos h3
      omega
  · intro h
    exact δ_small (by omega)

theorem δ_diversity : IsDiversityFunction u δ := by
  refine ⟨δ_eq_zero_iff, fun a b => ?_, fun f hf S hS => ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self a)]
      rw [δ_small (by simp)]
      simp [u, (ud_eq_zero a a).mpr rfl]
    · rw [δ_pair hab]; rfl
  · -- iso closure from monotonicity
    let a : Fin S.card → ℕ := fun i => (S.equivFin.symm i).1
    have ha : Function.Injective a := fun i j h =>
      S.equivFin.symm.injective (Subtype.ext h)
    have hia : univ.image a = S := by
      ext x; simp only [mem_image, mem_univ, true_and, a]
      constructor
      · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
      · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
    have hia' : univ.image (fun i => f (a i)) = S.map f.toEmbedding := by
      conv_rhs => rw [← hia]
      rw [Finset.map_eq_image, Finset.image_image]; rfl
    have hfa : Function.Injective (fun i => f (a i)) := f.injective.comp ha
    apply le_antisymm
    · have := δ_monotone S.card a (fun i => f (a i)) ha hfa (fun i j => (hf _ _).le)
      rwa [hia, hia'] at this
    · have := δ_monotone S.card (fun i => f (a i)) a hfa ha (fun i j => (hf _ _).ge)
      rwa [hia, hia'] at this

end Proof
