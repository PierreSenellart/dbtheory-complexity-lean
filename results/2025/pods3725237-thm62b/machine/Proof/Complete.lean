import Proof.Sound

/-!
# Completeness: a run gives a candidate word without error factor
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- Row `t` of a run. -/
def runRow (N : ℕ) (R : ℕ → ℕ → Γ) (t : ℕ) : List (List Ltr × Γ) :=
  (List.range (2 ^ N)).map fun c => (ctr N c, R t c)

/-- The word of a run. -/
noncomputable def runWord (N : ℕ) (R : ℕ → ℕ → Γ) (T : ℕ) : List Ltr :=
  rowsW (runRow N R 0) ((List.range T).map fun t => runRow N R (t + 1))

theorem runRows_eq (N : ℕ) (R : ℕ → ℕ → Γ) (T : ℕ) :
    runRow N R 0 :: (List.range T).map (fun t => runRow N R (t + 1)) =
      (List.range (T + 1)).map (runRow N R) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem length_runRow (N : ℕ) (R : ℕ → ℕ → Γ) (t : ℕ) : (runRow N R t).length = 2 ^ N := by
  simp [runRow]

theorem getElem_runRow {N : ℕ} {R : ℕ → ℕ → Γ} {t c : ℕ} (h : c < (runRow N R t).length) :
    (runRow N R t)[c] = (ctr N c, R t c) := by
  simp [runRow]

theorem rowBits_runRow (N : ℕ) (R : ℕ → ℕ → Γ) (t : ℕ) : RowBits N (runRow N R t) := by
  intro x hx
  simp only [runRow, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact isBits_ctr N c

theorem map_range_add {α : Type} (f : ℕ → α) (a b : ℕ) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem runWord_mem_K0N {rl : Rules Γ} {N : ℕ} (hN : 1 ≤ N) {ex : List Γ}
    (hex2 : ex.length ≤ 2 ^ (N - 1)) {γb γh : Γ} {T : ℕ} {R : ℕ → ℕ → Γ}
    (hrun : IsRun rl N ex γb γh T R) :
    runWord N R T ∈ (K0N N ex γb γh (finL rl)).lang 8 := by
  have hT := hrun.hT
  have hpow : 2 ^ (N - 1) < 2 ^ N := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow' : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [mem_K0N hN]
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  refine ⟨runRow N R 0, (List.range T').map (fun t => runRow N R (t + 1)),
    (List.range (2 ^ N - 1)).map (fun c => (ctr N c, R (T' + 1) c)), R (T' + 1) (2 ^ N - 1),
    ?_, ?_, ?_, mem_finL.2 hrun.Fn, ?_⟩
  · -- initial row
    set e := ex.length
    refine ⟨(List.range e).map (fun c => (ctr N c, R 0 c)),
      (List.range (2 ^ (N - 1) - e)).map (fun i => (ctr N (e + i), R 0 (e + i))),
      (List.range (2 ^ (N - 1) - 1)).map (fun i => (ctr N (2 ^ (N - 1) + 1 + i),
        R 0 (2 ^ (N - 1) + 1 + i))), ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 : 2 ^ N = e + (2 ^ (N - 1) - e) + (1 + (2 ^ (N - 1) - 1)) := by omega
      rw [runRow, h1, map_range_add, map_range_add, map_range_add]
      have : R 0 (e + (2 ^ (N - 1) - e)) = γh := by
        rw [hrun.init _ (by omega), initCell, dif_neg (by omega), if_pos (by omega)]
      simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.singleton_append,
        List.append_assoc]
      congr 2
      rw [show e + (2 ^ (N - 1) - e) = 2 ^ (N - 1) by omega] at this ⊢
      rw [this]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [show 2 ^ (N - 1) + (1 + i) = 2 ^ (N - 1) + 1 + i by omega]
    · apply List.ext_getElem (by simp [e])
      intro c h1 h2
      simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [hrun.init c (by simp at h1; omega), initCell, dif_pos (by simpa using h1)]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact isBits_ctr N c
    · intro x hx
      rcases e.eq_zero_or_pos with he | he
      · simp [he] at hx
      · obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        rw [hk, List.range_succ_eq_map] at hx
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ctr_zero N
    · intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · refine ⟨isBits_ctr N _, ?_⟩
        rw [hrun.init _ (by omega), initCell, dif_neg (by omega), if_neg (by omega)]
      · refine ⟨isBits_ctr N _, ?_⟩
        rw [hrun.init _ (by omega), initCell, dif_neg (by omega), if_neg (by omega)]
  · intro R' hR'
    simp only [List.mem_map, List.mem_range] at hR'
    obtain ⟨t, -, rfl⟩ := hR'
    refine ⟨?_, rowBits_runRow N R _⟩
    rw [← List.length_pos_iff_ne_nil, length_runRow]
    exact Nat.one_le_two_pow
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact isBits_ctr N c
  · rw [runWord, List.range_succ, List.map_append]
    congr 2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [← ctr_max, runRow]
    have h1 : 2 ^ N = (2 ^ N - 1) + 1 := by have := Nat.one_le_two_pow (n := N); omega
    conv_lhs => rw [h1, List.range_succ, List.map_append]
    simp

end Red
