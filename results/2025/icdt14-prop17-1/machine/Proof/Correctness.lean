import Proof.Reduction

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace X3CRed

variable (C : List (List ℕ))

theorem nodup_elems : (elems C).Nodup := List.nodup_eraseDupsBy_eq _
theorem mem_elems {x : ℕ} : x ∈ elems C ↔ x ∈ C.flatten := List.mem_eraseDupsBy_eq
theorem nodup_sets : (sets C).Nodup := List.nodup_eraseDupsBy_eq _
theorem mem_sets {S : List ℕ} : S ∈ sets C ↔ S ∈ C := List.mem_eraseDupsBy_eq

theorem numPoints_build : (build C).numPoints = (elems C).length + (sets C).length := by
  simp [Instance.numPoints, build, distM]

theorem numCells_build : (build C).numCells = (elems C).length := by
  simp [Instance.numCells, build, cellsL]

theorem D_build (c : Fin (build C).numCells) : (build C).D c = c.val := by
  obtain ⟨c, hc⟩ := c
  change (List.range (elems C).length).get ⟨c, hc⟩ = c
  simp

theorem δ_ee {p q : ℕ} (hp : p < (elems C).length) (hq : q < (elems C).length) :
    (build C).δ p q = if p = q then 0 else 2 := by
  simp [Instance.δ, build, distM, List.getD_eq_getElem?_getD, List.getElem?_append_left, hp, hq,
    (nodup_elems C).getElem_inj_iff]

theorem δ_es {p j : ℕ} (hp : p < (elems C).length) (hj : j < (sets C).length) :
    (build C).δ p ((elems C).length + j) =
      if (elems C).getD p 0 ∈ (sets C).getD j [] then 1 else 2 := by
  simp [Instance.δ, build, distM, List.getD_eq_getElem?_getD, List.getElem?_append_left, hp, hj]

theorem δ_se {p j : ℕ} (hp : p < (elems C).length) (hj : j < (sets C).length) :
    (build C).δ ((elems C).length + j) p =
      if (elems C).getD p 0 ∈ (sets C).getD j [] then 1 else 2 := by
  simp [Instance.δ, build, distM, List.getD_eq_getElem?_getD, List.getElem?_append_left, hp, hj]

theorem δ_ss {j j' : ℕ} (hj : j < (sets C).length) (hj' : j' < (sets C).length) :
    (build C).δ ((elems C).length + j) ((elems C).length + j') = if j = j' then 0 else 2 := by
  simp [Instance.δ, build, distM, List.getD_eq_getElem?_getD, hj, hj',
    (nodup_sets C).getElem_inj_iff]


/-- A distance function with `δ x x = 0`, values in `[1, 2]` off the diagonal, and symmetric,
is a metric. -/
theorem metric_of {N : ℕ} (δ : ℕ → ℕ → ℚ) (h0 : ∀ x < N, δ x x = 0)
    (h12 : ∀ x < N, ∀ y < N, x ≠ y → 1 ≤ δ x y ∧ δ x y ≤ 2)
    (hsym : ∀ x < N, ∀ y < N, δ x y = δ y x) :
    (∀ x < N, ∀ y < N, 0 ≤ δ x y) ∧ (∀ x < N, ∀ y < N, δ x y = 0 ↔ x = y) ∧
    (∀ x < N, ∀ y < N, δ x y = δ y x) ∧
    (∀ x < N, ∀ y < N, ∀ z < N, δ x z ≤ δ x y + δ y z) := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hsym, fun x hx y hy z hz => ?_⟩
  · by_cases h : x = y
    · subst h; rw [h0 x hx]
    · linarith [(h12 x hx y hy h).1]
  · constructor
    · intro h; by_contra hne; linarith [(h12 x hx y hy hne).1]
    · rintro rfl; exact h0 x hx
  · by_cases hxz : x = z
    · subst hxz; rw [h0 x hx]
      by_cases hxy : x = y
      · subst hxy; rw [h0 x hx]; norm_num
      · linarith [(h12 x hx y hy hxy).1, (h12 y hy x hx (Ne.symm hxy)).1]
    · by_cases hxy : x = y
      · subst hxy; rw [h0 x hx]; norm_num
      · by_cases hyz : y = z
        · subst hyz; rw [h0 y hy]; norm_num
        · linarith [(h12 x hx z hz hxz).2, (h12 x hx y hy hxy).1, (h12 y hy z hz hyz).1]

theorem cases_pt {u k x : ℕ} (hx : x < u + k) : x < u ∨ ∃ j < k, x = u + j := by
  by_cases h : x < u
  · exact Or.inl h
  · exact Or.inr ⟨x - u, by omega, by omega⟩

theorem isMetric_build : (build C).IsMetric := by
  unfold Instance.IsMetric
  rw [numPoints_build]
  apply metric_of
  · intro x hx
    rcases cases_pt hx with hx | ⟨j, hj, rfl⟩
    · rw [δ_ee C hx hx]; simp
    · rw [δ_ss C hj hj]; simp
  · intro x hx y hy hxy
    rcases cases_pt hx with hx | ⟨j, hj, rfl⟩ <;> rcases cases_pt hy with hy | ⟨j', hj', rfl⟩
    · rw [δ_ee C hx hy]; simp [hxy]
    · rw [δ_es C hx hj']; split_ifs <;> norm_num
    · rw [δ_se C hy hj]; split_ifs <;> norm_num
    · rw [δ_ss C hj hj']; have : j ≠ j' := by omega
      simp [this]
  · intro x hx y hy
    rcases cases_pt hx with hx | ⟨j, hj, rfl⟩ <;> rcases cases_pt hy with hy | ⟨j', hj', rfl⟩
    · rw [δ_ee C hx hy, δ_ee C hy hx]; simp [eq_comm]
    · rw [δ_es C hx hj', δ_se C hx hj']
    · rw [δ_se C hy hj, δ_es C hy hj]
    · rw [δ_ss C hj hj', δ_ss C hj' hj]; simp [eq_comm]

theorem distIsSquare_build : (build C).DistIsSquare := by
  intro row hrow
  rw [numPoints_build]
  simp only [build, distM, List.mem_append, List.mem_map] at hrow
  rcases hrow with ⟨x, -, rfl⟩ | ⟨S, -, rfl⟩ <;> simp

theorem databaseOverM_build : (build C).DatabaseOverM := by
  intro v hv
  rw [numPoints_build]
  simp only [build, cellsL, List.mem_range] at hv
  omega

theorem elems_ne_nil (hne : C ≠ []) (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) :
    0 < (elems C).length := by
  obtain ⟨S, T, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨a, S', rfl⟩ : ∃ a S', S = a :: S' := by
    have := (ht S (by simp)).1
    cases S with
    | nil => simp at this
    | cons a S' => exact ⟨a, S', rfl⟩
  have : a ∈ elems (((a :: S') :: T)) := (mem_elems _).2 (by simp)
  exact List.length_pos_of_mem this

theorem inconsistent_build (hne : C ≠ []) (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) :
    (build C).Inconsistent := by
  intro hsat
  have hu := elems_ne_nil C hne ht
  have h0 := hsat 0 (by rw [numPoints_build]; omega)
  have hcard : (build C).profile (build C).D 0 = 1 := by
    unfold Instance.profile
    rw [Finset.card_eq_one]
    refine ⟨⟨0, by rw [numCells_build]; exact hu⟩, ?_⟩
    ext c
    simp [D_build, Fin.ext_iff]
  rw [hcard] at h0
  simp [build] at h0


/-- Counting cells whose element lies in a duplicate-free sublist. -/
theorem card_filter_mem {n : ℕ} {U : List ℕ} (hn : n = U.length) (hU : U.Nodup) {T : List ℕ}
    (hT : T.Nodup) (hTU : ∀ x ∈ T, x ∈ U) :
    (Finset.univ.filter (fun c : Fin n => U.getD c.val 0 ∈ T)).card = T.length := by
  subst hn
  have hinj : Function.Injective (fun c : Fin U.length => U.getD c.val 0) := by
    intro a b h
    simp only [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt] at h
    exact Fin.ext ((hU.getElem_inj_iff).1 h)
  rw [← Finset.card_image_of_injective _ hinj, ← List.toFinset_card_of_nodup hT]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hx
    have hxU := hTU x hx
    have hget : U.getD (U.idxOf x) 0 = x := by
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hxU), List.getElem_idxOf]
    exact ⟨⟨U.idxOf x, List.idxOf_lt_length_of_mem hxU⟩, by rw [hget]; exact hx, hget⟩

theorem getD_elems_mem {c : ℕ} (hc : c < (elems C).length) : (elems C).getD c 0 ∈ C.flatten :=
  (mem_elems C).1 (by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc)

theorem getD_sets_mem {j : ℕ} (hj : j < (sets C).length) : (sets C).getD j [] ∈ C :=
  (mem_sets C).1 (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)

theorem subset_elems {S : List ℕ} (hS : S ∈ C) : ∀ x ∈ S, x ∈ elems C :=
  fun _ hx => (mem_elems C).2 (List.mem_flatten.2 ⟨S, hS, hx⟩)

/-- The number of cells whose element lies in a set of `C` is three. -/
theorem card_cells_in_set (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) {S : List ℕ} (hS : S ∈ C) :
    (Finset.univ.filter (fun c : Fin (build C).numCells => (elems C).getD c.val 0 ∈ S)).card
      = 3 := by
  rw [card_filter_mem (numCells_build C) (nodup_elems C) (ht S hS).2 (subset_elems C hS),
    (ht S hS).1]

theorem mem_gamma {n : ℕ} : n ∈ (build C).gamma ↔ n = 0 ∨ n = 3 := by
  simp [build]

/-- A repair gives an exact cover. -/
theorem cover_of_repair (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (E : Fin (build C).numCells → ℕ) (hE : (build C).IsBoundedRepair E) :
    ∃ D : Finset (List ℕ), IsExactCover C D := by
  obtain ⟨hlt, hsat, hδ⟩ := hE
  set u := (elems C).length with hu
  set k := (sets C).length with hk
  have hcu : ∀ c : Fin (build C).numCells, c.val < u := fun c =>
    lt_of_lt_of_eq c.isLt (numCells_build C)
  have hlt' : ∀ c, E c < u + k := fun c => by have := hlt c; rwa [numPoints_build] at this
  have hτ : (build C).tau = 1 := rfl
  -- a cell that stays among element points stays in place
  have hstay : ∀ c, E c < u → E c = c.val := by
    intro c h
    have := hδ c
    rw [D_build, δ_ee C (hcu c) h, hτ] at this
    by_contra hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne))] at this
    norm_num at this
  have hge : ∀ c, u ≤ E c := by
    intro c
    by_contra hlt0
    push Not at hlt0
    have hs := hstay c hlt0
    have hprof := (mem_gamma C).1 (hsat (E c) (hlt c))
    unfold Instance.profile at hprof
    have hsub : Finset.univ.filter (fun c' => E c' = E c) ⊆ {c} := by
      intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      have := hstay c' (hc' ▸ hlt0)
      simp only [Finset.mem_singleton]
      exact Fin.ext (by omega)
    have hmem : c ∈ Finset.univ.filter (fun c' => E c' = E c) := by simp
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_pos.2 ⟨c, hmem⟩
    simp at h1
    omega
  set j : Fin (build C).numCells → ℕ := fun c => E c - u with hjdef
  have hEj : ∀ c, E c = u + j c := fun c => by have := hge c; simp only [hjdef]; omega
  have hjk : ∀ c, j c < k := fun c => by have := hlt' c; have := hge c; simp only [hjdef]; omega
  have hin : ∀ c, (elems C).getD c.val 0 ∈ (sets C).getD (j c) [] := by
    intro c
    have := hδ c
    rw [D_build, hEj c, δ_es C (hcu c) (hjk c), hτ] at this
    by_contra hn
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at this
    norm_num at this
  -- the cells at the point of a used set are exactly the cells of its elements
  have hfill : ∀ c, Finset.univ.filter (fun c' => E c' = E c) =
      Finset.univ.filter (fun c' : Fin (build C).numCells =>
        (elems C).getD c'.val 0 ∈ (sets C).getD (j c) []) := by
    intro c
    have hsub : Finset.univ.filter (fun c' => E c' = E c) ⊆
        Finset.univ.filter (fun c' : Fin (build C).numCells =>
          (elems C).getD c'.val 0 ∈ (sets C).getD (j c) []) := by
      intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      have : j c' = j c := by rw [hEj, hEj] at hc'; omega
      rw [← this]; exact hin c'
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_cells_in_set C ht (getD_sets_mem C (hjk c))]
    have hprof := (mem_gamma C).1 (hsat (E c) (hlt c))
    unfold Instance.profile at hprof
    have h2 := Finset.card_pos.2 ⟨c, (by simp : c ∈ Finset.univ.filter (fun c' => E c' = E c))⟩
    omega
  refine ⟨Finset.univ.image (fun c => (sets C).getD (j c) []), ?_, ?_⟩
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨c, rfl⟩ := hS
    exact getD_sets_mem C (hjk c)
  · intro x hx
    have hxU : x ∈ elems C := (mem_elems C).2 hx
    have hidx : (elems C).idxOf x < (build C).numCells := by
      rw [numCells_build]; exact List.idxOf_lt_length_of_mem hxU
    set c0 : Fin (build C).numCells := ⟨(elems C).idxOf x, hidx⟩
    have hc0 : (elems C).getD c0.val 0 = x := by
      show (elems C).getD ((elems C).idxOf x) 0 = x
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hxU), List.getElem_idxOf]
    rw [Finset.card_eq_one]
    refine ⟨(sets C).getD (j c0) [], ?_⟩
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨c, rfl⟩, hxS⟩
      have : c0 ∈ Finset.univ.filter (fun c' => E c' = E c) := by
        rw [hfill c]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hc0]; exact hxS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      have : j c0 = j c := by rw [hEj, hEj] at this; omega
      rw [this]
    · rintro rfl
      exact ⟨⟨c0, rfl⟩, hc0 ▸ hin c0⟩


/-- An exact cover gives a repair. -/
theorem repair_of_cover (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) (D : Finset (List ℕ))
    (hD : IsExactCover C D) : ∃ E : Fin (build C).numCells → ℕ, (build C).IsBoundedRepair E := by
  obtain ⟨hDC, hDu⟩ := hD
  set u := (elems C).length with hu
  set k := (sets C).length with hk
  have hcu : ∀ c : Fin (build C).numCells, c.val < u := fun c =>
    lt_of_lt_of_eq c.isLt (numCells_build C)
  have hex : ∀ c : Fin (build C).numCells, ∃ S ∈ D, (elems C).getD c.val 0 ∈ S := by
    intro c
    have h := hDu _ (getD_elems_mem C (hcu c))
    have h0 : 0 < (D.filter (fun S => (elems C).getD c.val 0 ∈ S)).card := by
      rw [h]; exact Nat.one_pos
    obtain ⟨S, hS⟩ := Finset.card_pos.1 h0
    rw [Finset.mem_filter] at hS
    exact ⟨S, hS⟩
  choose sel hselD hselx using hex
  have hselV : ∀ c, sel c ∈ sets C := fun c => (mem_sets C).2 (hDC _ (hselD c))
  -- uniqueness of the covering set
  have huniq : ∀ c, ∀ S ∈ D, (elems C).getD c.val 0 ∈ S → S = sel c := by
    intro c S hS hxS
    have h := hDu _ (getD_elems_mem C (hcu c))
    exact Finset.card_le_one.1 h.le S (Finset.mem_filter.2 ⟨hS, hxS⟩) (sel c)
      (Finset.mem_filter.2 ⟨hselD c, hselx c⟩)
  have hgetsel : ∀ c, (sets C).getD ((sets C).idxOf (sel c)) [] = sel c := fun c => by
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (hselV c)), List.getElem_idxOf]
  refine ⟨fun c => u + (sets C).idxOf (sel c), ?_, ?_, ?_⟩
  · intro c
    rw [numPoints_build]
    have := List.idxOf_lt_length_of_mem (hselV c)
    dsimp only
    omega
  · intro v hv
    rw [numPoints_build] at hv
    rw [mem_gamma]
    unfold Instance.profile
    rcases cases_pt hv with hv | ⟨j, hj, rfl⟩
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; dsimp only; omega
    · by_cases hjD : (sets C).getD j [] ∈ D
      · right
        rw [← card_cells_in_set C ht (getD_sets_mem C hj)]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hc
          have : (sets C).idxOf (sel c) = j := by omega
          rw [← this, hgetsel]; exact hselx c
        · intro hc
          have := huniq c _ hjD hc
          rw [← this, List.getD_eq_getElem _ _ hj, (nodup_sets C).idxOf_getElem]
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ hc
        dsimp only at hc
        have : (sets C).idxOf (sel c) = j := by omega
        apply hjD
        rw [← this, hgetsel]; exact hselD c
  · intro c
    rw [D_build, δ_es C (hcu c) (List.idxOf_lt_length_of_mem (hselV c)), hgetsel,
      ite_eq_left_of_eq_true _ _ (eq_true (hselx c))]
    rfl

/-- Correctness of the construction on instances of sets of three elements. -/
theorem build_mem_iff (hne : C ≠ []) (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) :
    Problem.IsYes (build C) ↔ ∃ D : Finset (List ℕ), IsExactCover C D := by
  constructor
  · rintro ⟨-, -, -, -, -, E, hE⟩
    exact cover_of_repair C ht E hE
  · rintro ⟨D, hD⟩
    exact ⟨distIsSquare_build C, isMetric_build C, databaseOverM_build C, by norm_num [build],
      inconsistent_build C hne ht, repair_of_cover C ht D hD⟩

end X3CRed
