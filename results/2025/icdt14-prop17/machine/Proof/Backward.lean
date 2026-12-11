import Proof.ReductionBasic

/-! # From a bounded repair to an exact cover

No occurrence point can hold three cells within distance 1, so every cell moves to a set
containing its element; the sets holding three cells form an exact cover.
-/

open Cslib.Complexity

namespace Proof.Red

variable {C : List (List ℕ)}

/-- A database related cell by cell to a duplicate-free list of positions, with label `0`, is the
image of a function on these positions. -/
theorem exists_fun_of_forall₂ {P : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ} {E : List (ℕ × ℕ)}, l.Nodup →
      List.Forall₂ (fun t e => e.1 = 0 ∧ P t e.2) l E →
      ∃ φ : ℕ → ℕ, E = l.map (fun t => (0, φ t)) ∧ ∀ t ∈ l, P t (φ t)
  | _, _, _, .nil => ⟨fun _ => 0, rfl, by simp⟩
  | t :: l, e :: E, hnd, .cons h hrest => by
    obtain ⟨φ, hφ, hP⟩ := exists_fun_of_forall₂ (List.nodup_cons.mp hnd).2 hrest
    have ht : t ∉ l := (List.nodup_cons.mp hnd).1
    refine ⟨fun x => if x = t then e.2 else φ x, ?_, ?_⟩
    · dsimp only
      rw [List.map_cons, ite_eq_left rfl, hφ]
      congr 1
      · obtain ⟨a, b⟩ := e; simp only at h; rw [h.1]
      · refine List.map_congr_left fun x hx => ?_
        rw [ite_eq_right (fun h' : x = t => ht (h' ▸ hx))]
    · intro x hx
      dsimp only
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ite_eq_left rfl]; exact h.2
      · rw [ite_eq_right (fun h' : x = t => ht (h' ▸ hx))]; exact hP x hx

theorem eq_of_distQ_le_one {t y : ℕ} (ht : t < C.flatten.length) (hy : y < C.flatten.length)
    (h : distQ C t y ≤ 1) : y = t := by
  by_contra hne
  unfold distQ at h
  rw [ite_eq_right (Ne.symm hne)] at h
  have h1 : adj C t y = false := by
    unfold adj; simp only [show ¬ (C.flatten.length ≤ y) by omega, decide_false, Bool.and_false,
      Bool.false_and]
  have h2 : adj C y t = false := by
    unfold adj; simp only [show ¬ (C.flatten.length ≤ t) by omega, decide_false, Bool.and_false,
      Bool.false_and]
  rw [h1, h2] at h
  norm_num at h

theorem mem_of_distQ_le_one {t y : ℕ} (ht : t < C.flatten.length) (hy : C.flatten.length ≤ y)
    (h : distQ C t y ≤ 1) : el C t ∈ C.getD (y - C.flatten.length) [] := by
  unfold distQ at h
  rw [ite_eq_right (by omega)] at h
  have h2 : adj C y t = false := by
    unfold adj; simp only [show ¬ (y < C.flatten.length) by omega, decide_false, Bool.false_and]
  rw [h2, Bool.or_false] at h
  by_cases h1 : adj C t y = true
  · simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2
  · rw [ite_eq_right h1] at h; norm_num at h

theorem cover_of_repair (htr : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) {E : Problem.Database}
    (hE : Problem.IsBoundedRepair (main C) E) : ∃ Dc, IsExactCover C Dc := by
  classical
  obtain ⟨hF, hS⟩ := hE
  rw [cells_main, List.forall₂_map_left_iff] at hF
  obtain ⟨φ, rfl, hφ⟩ := exists_fun_of_forall₂
    (P := fun t y => y < (main C).numPoints ∧ Problem.δ (main C) t y ≤ (main C).threshold)
    (nodup_firsts C) hF
  rw [satisfies_main_iff, ] at hS
  simp only [count_map_firsts] at hS
  set L := C.flatten.length with hL
  set m := C.length with hm
  -- the conditions on each cell
  have hφ' : ∀ t ∈ firsts C, t < L ∧ φ t < L + m ∧ distQ C t (φ t) ≤ 1 := by
    intro t ht
    have htL := ((mem_firsts C).mp ht).1
    obtain ⟨h1, h2⟩ := hφ t ht
    rw [main_numPoints] at h1
    rw [δ_main C (by omega) h1] at h2
    exact ⟨htL, h1, h2⟩
  -- every cell moves to a set point
  have hge : ∀ t ∈ firsts C, L ≤ φ t := by
    intro t ht
    obtain ⟨htL, -, hd⟩ := hφ' t ht
    by_contra hlt
    have hφt : φ t = t := eq_of_distQ_le_one htL (by omega) hd
    have hc : (firsts C).countP (fun t' => decide (φ t' = t)) = 1 := by
      have : (firsts C).countP (fun t' => decide (φ t' = t)) =
          (firsts C).countP (fun t' => t' == t) := by
        refine List.countP_congr fun t' ht' => ?_
        simp only [decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h
          obtain ⟨ht'L, -, hd'⟩ := hφ' t' ht'
          have := eq_of_distQ_le_one ht'L (by omega) hd'
          omega
        · rintro rfl; exact hφt
      rw [this, ← List.count_eq_countP]
      exact List.count_eq_one_of_mem (nodup_firsts C) ht
    rcases hS t (by omega) with h | h <;> omega
  have hmem : ∀ t ∈ firsts C, el C t ∈ C.getD (φ t - L) [] := fun t ht =>
    mem_of_distQ_le_one (hφ' t ht).1 (hge t ht) (hφ' t ht).2.2
  let Dc : Finset (List ℕ) :=
    (((List.range m).filter fun j =>
      decide ((firsts C).countP (fun t => decide (φ t = L + j)) = 3)).map
        fun j => C.getD j []).toFinset
  have hDc : ∀ S, S ∈ Dc ↔ ∃ j < m,
      (firsts C).countP (fun t => decide (φ t = L + j)) = 3 ∧ S = C.getD j [] := by
    intro S
    simp only [Dc, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨hj, hc⟩, rfl⟩; exact ⟨j, hj, hc, rfl⟩
    · rintro ⟨j, hj, hc, rfl⟩; exact ⟨j, ⟨hj, hc⟩, rfl⟩
  refine ⟨Dc, fun S hS' => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, -, rfl⟩ := (hDc S).mp hS'
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · obtain ⟨t, ht, rfl⟩ := exists_firsts C hu
    have hgt := hge t ht
    have hlt := (hφ' t ht).2.1
    set j := φ t - L with hj
    have hcj : (firsts C).countP (fun t' => decide (φ t' = L + j)) = 3 := by
      rcases hS (L + j) (by omega) with h | h
      · exfalso
        rw [List.countP_eq_zero] at h
        exact h t ht (by simp; omega)
      · exact h
    have hjD : C.getD j [] ∈ Dc := (hDc _).mpr ⟨j, by omega, hcj, rfl⟩
    refine Finset.card_eq_one.mpr ⟨C.getD j [], Finset.ext fun S => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hSD, huS⟩
      obtain ⟨j', hj', hc', rfl⟩ := (hDc S).mp hSD
      -- pigeonhole: the three cells at the set `j'` carry all its elements
      let A := (firsts C).filter fun t' => decide (φ t' = L + j')
      have hA : A.length = 3 := by rw [← hc', List.countP_eq_length_filter]
      have hAsub : ∀ t' ∈ A, t' ∈ firsts C ∧ φ t' = L + j' := fun t' h' => by
        simpa [A] using h'
      have hAnd : (A.map (el C)).Nodup :=
        List.Nodup.map_on (fun a ha b hb h => el_inj C (hAsub a ha).1 (hAsub b hb).1 h)
          ((nodup_firsts C).filter _)
      have hsub : (A.map (el C)).toFinset ⊆ (C.getD j' []).toFinset := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx ⊢
        obtain ⟨t', ht', rfl⟩ := hx
        have := hmem t' (hAsub t' ht').1
        rwa [(hAsub t' ht').2, show L + j' - L = j' by omega] at this
      have hcard : (C.getD j' []).toFinset.card ≤ (A.map (el C)).toFinset.card := by
        rw [List.toFinset_card_of_nodup hAnd, List.length_map, hA]
        have hSC : C.getD j' [] ∈ C := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        exact (List.toFinset_card_le _).trans (htr _ hSC).1.le
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hu' : el C t ∈ (A.map (el C)).toFinset := by
        rw [heq]; simpa using huS
      simp only [List.mem_toFinset, List.mem_map] at hu'
      obtain ⟨t', ht', he⟩ := hu'
      have htt : t' = t := el_inj C (hAsub t' ht').1 ht he
      have : φ t = L + j' := htt ▸ (hAsub t' ht').2
      rw [show j' = j by omega]
    · rintro rfl
      exact ⟨hjD, hmem t ht⟩

end Proof.Red
