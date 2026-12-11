import Proof.Correct

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Problem

theorem adjD_clause_left (φ : CNF ℕ) (j : ℕ) (q : ℕ × ℕ) :
    adjD φ (0, j) q = true ↔ (q.1 = 2 ∨ q.1 = 3) ∧
      (φ.distinctVars.getD q.2 0, decide (q.1 = 2)) ∈ φ.getD j [] := by
  simp [adjD]

theorem adjD_clause_right (φ : CNF ℕ) (j : ℕ) (q : ℕ × ℕ) : adjD φ q (0, j) = false := by
  simp [adjD]

theorem adjD_var_left (φ : CNF ℕ) (k : ℕ) (q : ℕ × ℕ) :
    adjD φ (1, k) q = true ↔ (q.1 = 2 ∨ q.1 = 3) ∧ k = q.2 := by
  simp [adjD]

theorem adjD_var_right (φ : CNF ℕ) (k : ℕ) (q : ℕ × ℕ) : adjD φ q (1, k) = false := by
  simp [adjD]

theorem sat_of_repair (φ : CNF ℕ) {E : List (Attr × ℕ)} (hE : (mainInst φ).IsBoundedRepair E) :
    φ.Satisfiable := by
  obtain ⟨hF, hS⟩ := hE
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.1 hF
  simp only [List.get_eq_getElem] at hR
  rw [numPoints_eq] at hS
  have htau : (mainInst φ).tau = 1 := rfl
  rw [htau] at hR
  refine ⟨fun v => decide ((E[φ.length + φ.distinctVars.idxOf v]?).map Prod.snd =
    some (φ.length + 3 * φ.distinctVars.idxOf v + 1)), ?_⟩
  unfold CNF.eval
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjC : j < (mainInst φ).cells.length := by rw [length_cells]; omega
  have hjE : j < E.length := hlen ▸ hjC
  obtain ⟨hl, hlt, hd⟩ := hR j hjC hjE
  have hcj : (mainInst φ).cells[j] = (Attr.A1, j) := by
    rcases cells_getElem φ j hjC with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  rw [hcj] at hl hd
  rw [numPoints_eq] at hlt
  have hpos1 : 0 < countAt E .A1 E[j].2 :=
    (countAt_pos_iff _ _ _).2 ⟨E[j], List.getElem_mem _, hl.symm, rfl⟩
  rcases hS E[j].2 hlt with h0 | hpos2
  · omega
  obtain ⟨c', hc'E, hc'1, hc'2⟩ := (countAt_pos_iff _ _ _).1 hpos2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'E
  have hiC : i < (mainInst φ).cells.length := hlen ▸ hi
  obtain ⟨hl', -, hd'⟩ := hR i hiC hi
  rcases cells_getElem φ i hiC with ⟨_, h⟩ | ⟨hmi, hci⟩
  · rw [h] at hl'; rw [← hl'] at hc'1; cases hc'1
  rw [hci] at hd'
  rw [length_cells] at hiC
  rw [hc'2] at hd'
  have hkn : i - φ.length < φ.distinctVars.length := by omega
  rw [delta_eq φ (by omega) hlt] at hd'
  rw [delta_eq φ (by omega) hlt, pt_lt hj] at hd
  rw [show φ.length + 3 * (i - φ.length) = φ.length + 3 * (i - φ.length) + 0 by rfl,
    pt_gad (by norm_num)] at hd'
  rw [entry_le_one_iff, adjD_clause_right, adjD_clause_left] at hd
  rw [entry_le_one_iff, Nat.zero_add, adjD_var_right, adjD_var_left] at hd'
  have hq := (rfl : pt φ.length E[j].2 = pt φ.length E[j].2)
  generalize hqd : pt φ.length E[j].2 = q at hd hd' hq
  -- the point `q` is `x_k^T` or `x_k^F` with `k = i - m`, and its literal is in clause `j`
  obtain ⟨hq1, hlit⟩ : (q.1 = 2 ∨ q.1 = 3) ∧
      (φ.distinctVars.getD q.2 0, decide (q.1 = 2)) ∈ φ.getD j [] := by
    rcases hd with h | h | h
    · subst h
      rcases hd' with h' | h' | h'
      · simp at h'
      · simp at h'
      · cases h'
    · exact h
    · cases h
  have hq2 : q.2 = i - φ.length := by
    rcases hd' with h' | h' | h'
    · rw [← h'] at hq1; simp at hq1
    · exact h'.2.symm
    · cases h'
  have he : E[j].2 = φ.length + 3 * (i - φ.length) + (q.1 - 1) := by
    unfold pt at hqd
    split_ifs at hqd with hlt'
    · rw [← hqd] at hq1; simp at hq1
    · rw [← hqd] at hq1 hq2 ⊢; dsimp only at hq1 hq2 ⊢; omega
  refine List.any_eq_true.2 ⟨_, by rwa [List.getD_eq_getElem _ _ hj] at hlit, ?_⟩
  simp only [Literal.eval]
  rw [hq2, List.getD_eq_getElem _ _ hkn,
    List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) _ hkn,
    show φ.length + (i - φ.length) = i by omega, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.some.injEq, hc'2, he]
  rcases hq1 with h | h <;> simp [h]

theorem repair_of_sat (φ : CNF ℕ) (σ : ℕ → Bool) (hσ : φ.eval σ = true) :
    ∃ E, (mainInst φ).IsBoundedRepair E := by
  have hcl : ∀ j < φ.length, ∃ l ∈ φ.getD j [], Literal.eval σ l = true := by
    intro j hj
    unfold CNF.eval at hσ
    rw [List.all_eq_true] at hσ
    have := hσ φ[j] (List.getElem_mem _)
    unfold Clause.eval at this
    rw [List.any_eq_true] at this
    rw [List.getD_eq_getElem _ _ hj]
    exact this
  choose! lit hlit hlitσ using hcl
  have hvar : ∀ j < φ.length, (lit j).1 ∈ φ.distinctVars := by
    intro j hj
    rw [CNF.mem_distinctVars]
    have := hlit j hj
    rw [List.getD_eq_getElem _ _ hj] at this
    exact List.mem_map.2 ⟨lit j, List.mem_flatten.2 ⟨φ[j], List.getElem_mem _, this⟩, rfl⟩
  have hkk : ∀ j < φ.length, φ.distinctVars.idxOf (lit j).1 < φ.distinctVars.length :=
    fun j hj => List.idxOf_lt_length_iff.2 (hvar j hj)
  have hσj : ∀ j < φ.length,
      σ (φ.distinctVars.getD (φ.distinctVars.idxOf (lit j).1) 0) = (lit j).2 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (hkk j hj), List.getElem_idxOf]
    have := hlitσ j hj
    simpa [Literal.eval] using this
  refine ⟨(List.range φ.length).map (fun j => (Attr.A1, φ.length +
      3 * φ.distinctVars.idxOf (lit j).1 + (if (lit j).2 then 1 else 2))) ++
    (List.range φ.distinctVars.length).map (fun k => (Attr.A2, φ.length + 3 * k +
      (if σ (φ.distinctVars.getD k 0) then 1 else 2))), ?_, ?_⟩
  · rw [cells_eq, numPoints_eq]
    have htau : (mainInst φ).tau = 1 := rfl
    rw [htau]
    apply List.rel_append
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj
      rw [List.mem_range] at hj
      have hk := hkk j hj
      refine ⟨rfl, by split_ifs <;> omega, ?_⟩
      dsimp only
      rw [delta_eq φ (by omega) (by split_ifs <;> omega), pt_lt hj, pt_gad (by split_ifs <;> omega),
        entry_le_one_iff, adjD_clause_left]
      right; left
      refine ⟨by split_ifs <;> simp, ?_⟩
      have := hlit j hj
      convert this using 1
      ext
      · dsimp only
        rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf]
      · dsimp only
        split_ifs with h <;> simp [h]
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro k hk
      rw [List.mem_range] at hk
      refine ⟨rfl, by split_ifs <;> omega, ?_⟩
      have e1 : pt φ.length (φ.length + 3 * k) = (1, k) := by
        simpa using pt_gad (m := φ.length) (k := k) (t := 0) (by norm_num)
      dsimp only
      rw [delta_eq φ (by omega) (by split_ifs <;> omega), e1,
        pt_gad (by split_ifs <;> omega), entry_le_one_iff, adjD_var_left]
      right; left
      exact ⟨by split_ifs <;> simp, rfl⟩
  · intro v hv
    unfold InclusionConstraint
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨c, hc, hc1, hc2⟩ := (countAt_pos_iff _ _ _).1 (Nat.pos_of_ne_zero h0)
    rw [List.mem_append, List.mem_map, List.mem_map] at hc
    rcases hc with ⟨j, hj, rfl⟩ | ⟨k, -, rfl⟩
    · rw [List.mem_range] at hj
      refine (countAt_pos_iff _ _ _).2 ⟨_, List.mem_append_right _
        (List.mem_map.2 ⟨_, List.mem_range.2 (hkk j hj), rfl⟩), rfl, ?_⟩
      rw [← hc2, hσj j hj]
    · cases hc1

end Proof
