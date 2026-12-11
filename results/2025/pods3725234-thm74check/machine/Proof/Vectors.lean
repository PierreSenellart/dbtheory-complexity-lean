import Proof.Knn

open Finset

namespace ProofCore

/-- The canonical vector `α_{i+1}` of length `h`. -/
def unitVec (h i : ℕ) : List Bool := vecOf h fun j => decide (j = i)

/-- All vectors of length `n`. -/
def allVecs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).flatMap fun v => [false :: v, true :: v]

theorem mem_allVecs : ∀ {n : ℕ} {v : List Bool}, v ∈ allVecs n ↔ v.length = n
  | 0, v => by cases v <;> simp [allVecs]
  | n + 1, v => by
    cases v with
    | nil => simp [allVecs]
    | cons b v =>
      simp only [allVecs, List.mem_flatMap, List.mem_cons, List.cons.injEq, List.not_mem_nil,
        or_false, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a, ha, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ <;> exact mem_allVecs.1 ha
      · intro hv
        refine ⟨v, mem_allVecs.2 hv, ?_⟩
        cases b <;> simp

/-- The nonzero vectors of length `h`. -/
def betas (h : ℕ) : List (List Bool) := (allVecs h).filter fun b => decide (true ∈ b)

theorem mem_betas {h : ℕ} {b : List Bool} : b ∈ betas h ↔ b.length = h ∧ true ∈ b := by
  simp [betas, mem_allVecs]

theorem getD_unitVec {h i j : ℕ} (hj : j < h) : (unitVec h i).getD j false = decide (j = i) :=
  getD_vecOf hj

theorem unitVec_inj {h i j : ℕ} (hi : i < h) (heq : unitVec h i = unitVec h j) : i = j := by
  have := congrArg (fun l => l.getD i false) heq
  simp only [getD_unitVec hi, decide_true] at this
  exact decide_eq_true_iff.1 this.symm

theorem eq_of_getD {a b : List Bool} (hl : a.length = b.length)
    (h : ∀ i < a.length, a.getD i false = b.getD i false) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem eq_replicate_false {b : List Bool} (h : true ∉ b) : b = List.replicate b.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx => ?_⟩
  cases x
  · rfl
  · exact absurd hx h

theorem hamming_le_one {a b : List Bool} (hl : a.length = b.length) (i : ℕ)
    (h : ∀ j, j ≠ i → a.getD j false = b.getD j false) : Problem.hamming a b ≤ 1 := by
  rw [hamming_eq_sum _ _ hl]
  calc (∑ j ∈ range a.length, if a.getD j false = b.getD j false then 0 else 1)
      ≤ ∑ j ∈ range a.length, if j = i then 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · simp only [hj, ite_true]; split_ifs <;> omega
        · rw [ite_eq_left (h j hj), ite_eq_right hj]
    _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega

theorem hamming_self (a : List Bool) : Problem.hamming a a = 0 := by
  rw [hamming_eq_sum _ _ rfl]; simp

theorem one_le_onesN {b : List Bool} {n j : ℕ} (hj : j < n) (hb : b.getD j false = true) :
    1 ≤ onesN n b := by
  unfold onesN
  calc 1 = (if b.getD j false = true then 1 else 0) := by rw [ite_eq_left hb]
    _ ≤ _ := Finset.single_le_sum (f := fun i => if b.getD i false = true then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)

theorem exists_getD_true {b : List Bool} (h : true ∈ b) : ∃ j < b.length, b.getD j false = true := by
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem h
  exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj, hjb]⟩

theorem one_le_hamming_zeros {b : List Bool} (h : true ∈ b) :
    1 ≤ Problem.hamming (List.replicate b.length false) b := by
  rw [hamming_comm, hamming_zeros rfl]
  obtain ⟨j, hj, hb⟩ := exists_getD_true h
  exact one_le_onesN hj hb

theorem hamming_zeros_unitVec {h i : ℕ} (hi : i < h) :
    Problem.hamming (List.replicate h false) (unitVec h i) = 1 := by
  rw [hamming_comm, hamming_zeros (w := unitVec h i) (by simp [unitVec]), onesN]
  rw [Finset.sum_congr rfl (g := fun j => if i = j then 1 else 0) (fun j hj => by
    rw [getD_unitVec (Finset.mem_range.1 hj)]
    by_cases h' : j = i
    · subst h'; simp
    · simp [h', Ne.symm h'])]
  rw [Finset.sum_ite_eq]; simp [hi]

/-- For every `γ ∈ {0,1}^h` there are `h` nonzero vectors at distance at most one from `γ`. -/
theorem exists_near {h : ℕ} (γ : List Bool) (hγ : γ.length = h) :
    ∃ B : Finset (List Bool), B.card = h ∧ ∀ b ∈ B, b ∈ betas h ∧ Problem.hamming γ b ≤ 1 := by
  by_cases hz : true ∈ γ
  · let fl : ℕ → List Bool := fun i =>
      vecOf h fun j => if j = i then !γ.getD j false else γ.getD j false
    have hfl_get : ∀ i j, j < h → (fl i).getD j false =
        if j = i then !γ.getD j false else γ.getD j false := fun i j hj => getD_vecOf hj
    have hinj : Set.InjOn fl (range h : Set ℕ) := by
      intro i hi i' _ heq
      by_contra hne
      have := congrArg (fun l => l.getD i false) heq
      rw [hfl_get i i (Finset.mem_range.1 hi), hfl_get i' i (Finset.mem_range.1 hi),
        ite_eq_left rfl, ite_eq_right hne] at this
      cases hg : γ.getD i false <;> simp at this
    set Fl := (range h).image fl with hFl
    have hFlc : Fl.card = h := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hZ : (Fl.filter fun b => ¬ true ∈ b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, hFl, Finset.mem_image] at ha hb
      obtain ⟨⟨i, _, rfl⟩, ha⟩ := ha
      obtain ⟨⟨i', _, rfl⟩, hb⟩ := hb
      rw [eq_replicate_false ha, eq_replicate_false hb]
      simp [fl]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Fl) (fun b => true ∈ b)
    have hγFl : γ ∉ Fl.filter (fun b => true ∈ b) := by
      intro hm
      simp only [Finset.mem_filter, hFl, Finset.mem_image] at hm
      obtain ⟨⟨i, hi, heq⟩, _⟩ := hm
      have hi' := Finset.mem_range.1 hi
      have := congrArg (fun l => l.getD i false) heq
      rw [hfl_get i i hi', ite_eq_left rfl] at this
      cases hg : γ.getD i false <;> simp at this
    set B0 := insert γ (Fl.filter fun b => true ∈ b)
    have hB0 : h ≤ B0.card := by
      rw [Finset.card_insert_of_notMem hγFl]; omega
    obtain ⟨B, hBB0, hBc⟩ := Finset.exists_subset_card_eq hB0
    refine ⟨B, hBc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 (hBB0 hb) with rfl | hb'
    · exact ⟨mem_betas.2 ⟨hγ, hz⟩, by rw [hamming_self]; omega⟩
    · simp only [Finset.mem_filter, hFl, Finset.mem_image] at hb'
      obtain ⟨⟨i, _, rfl⟩, hbt⟩ := hb'
      refine ⟨mem_betas.2 ⟨length_vecOf _ _, hbt⟩, ?_⟩
      apply hamming_le_one (by simp [fl, hγ]) i
      intro j hj
      by_cases hjh : j < h
      · rw [hfl_get i j hjh, ite_eq_right hj]
      · simp [List.getD_eq_getElem?_getD, fl, vecOf, hγ, hjh]
  · have hγ0 : γ = List.replicate h false := by rw [eq_replicate_false hz, hγ]
    have hinj : Set.InjOn (unitVec h) (range h : Set ℕ) := by
      intro i hi j _ heq
      exact unitVec_inj (Finset.mem_range.1 hi) heq
    refine ⟨(range h).image (unitVec h), by rw [Finset.card_image_of_injOn hinj,
      Finset.card_range], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    have hi' := Finset.mem_range.1 hi
    refine ⟨mem_betas.2 ⟨length_vecOf _ _, ?_⟩, ?_⟩
    · simp only [unitVec, vecOf, List.mem_map, List.mem_range]
      exact ⟨i, hi', by simp⟩
    · rw [hγ0, hamming_zeros_unitVec hi']

end ProofCore
