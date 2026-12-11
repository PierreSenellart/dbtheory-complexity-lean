import Problem

/-!
# The position of a zero row

In a matrix with nonnegative entries, a zero row `b` is preceded, for `r^asc_Max`, `r_Sum` and
`r_Lex`, exactly by the zero rows of smaller index, and for `r^dsc_Max` exactly by the nonzero
rows and the rows of smaller index.
-/

namespace Thm12

open Problem

variable {n m : ℕ}

theorem rowMax_zero_le (v : Fin m → ℚ) (hv : ∀ j, 0 ≤ v j) :
    rowMax (fun _ : Fin m => (0 : ℚ)) ≤ rowMax v := by
  unfold rowMax
  exact Finset.sup_mono_fun fun j _ => WithBot.coe_le_coe.2 (hv j)

theorem rowMax_zero_lt (v : Fin m → ℚ) (hv : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    rowMax (fun _ : Fin m => (0 : ℚ)) < rowMax v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hpos : 0 < v j := lt_of_le_of_ne (hv j) (Ne.symm hj)
  have h1 : rowMax (fun _ : Fin m => (0 : ℚ)) ≤ ((0 : ℚ) : WithBot ℚ) :=
    Finset.sup_le fun _ _ => le_rfl
  have h2 : ((v j : ℚ) : WithBot ℚ) ≤ rowMax v :=
    Finset.le_sup (f := fun j => ((v j : ℚ) : WithBot ℚ)) (Finset.mem_univ j)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (WithBot.coe_lt_coe.2 hpos) h2)

theorem rowMax_eq_zero_iff (v : Fin m → ℚ) (hv : ∀ j, 0 ≤ v j) :
    rowMax v = rowMax (fun _ : Fin m => (0 : ℚ)) ↔ v = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (rowMax_zero_lt v hv hne).ne' h
  · rintro rfl
    rfl

theorem rowSum_nonneg (v : Fin m → ℚ) (hv : ∀ j, 0 ≤ v j) : 0 ≤ rowSum v :=
  Finset.sum_nonneg fun j _ => hv j

theorem rowSum_eq_zero_iff (v : Fin m → ℚ) (hv : ∀ j, 0 ≤ v j) : rowSum v = 0 ↔ v = 0 := by
  unfold rowSum
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hv j]
  constructor
  · intro h
    funext j
    exact h j (Finset.mem_univ j)
  · rintro rfl j _
    rfl

/-- For the ascending rankings, a zero row is preceded exactly by the zero rows of smaller index. -/
theorem precedes_zero_asc (r : Param) (hr : r ≠ .maxDsc) (M : Fin n → Fin m → ℚ)
    (hM : ∀ a j, 0 ≤ M a j) (b : Fin n) (hb : M b = 0) (a : Fin n) :
    precedes r M a b ↔ M a = 0 ∧ a < b := by
  have hb' : M b = fun _ => 0 := hb
  cases r with
  | maxAsc =>
    simp only [precedes, hb']
    rw [rowMax_eq_zero_iff _ (hM a)]
    have := rowMax_zero_le (M a) (hM a)
    constructor
    · rintro (h | h)
      · exact absurd h (not_lt.2 this)
      · exact h
    · exact Or.inr
  | maxDsc => exact absurd rfl hr
  | sum =>
    simp only [precedes, hb']
    have h0 : rowSum (fun _ : Fin m => (0 : ℚ)) = 0 := by simp [rowSum]
    rw [h0, rowSum_eq_zero_iff _ (hM a)]
    have := rowSum_nonneg (M a) (hM a)
    constructor
    · rintro (h | h)
      · exact absurd h (not_lt.2 this)
      · exact h
    · exact Or.inr
  | lex =>
    simp only [precedes, hb']
    constructor
    · rintro (⟨j, -, hj⟩ | h)
      · exact absurd hj (not_lt.2 (hM a j))
      · exact h
    · exact Or.inr

/-- For `r^dsc_Max`, a zero row is preceded exactly by the nonzero rows and the rows of smaller
index. -/
theorem precedes_zero_dsc (M : Fin n → Fin m → ℚ) (hM : ∀ a j, 0 ≤ M a j) (b : Fin n)
    (hb : M b = 0) (a : Fin n) :
    precedes .maxDsc M a b ↔ M a ≠ 0 ∨ a < b := by
  have hb' : M b = fun _ => 0 := hb
  simp only [precedes, hb', gt_iff_lt]
  rw [rowMax_eq_zero_iff _ (hM a)]
  by_cases h : M a = 0
  · have h' : M a = fun _ => 0 := h
    have h0 : (fun _ : Fin m => (0 : ℚ)) = 0 := rfl
    simp [h', h0]
  · simp [h, rowMax_zero_lt (M a) (hM a) h]

/-- For the ascending rankings, a zero row is first exactly when every row of smaller index is
nonzero. -/
theorem rankPos_zero_asc (r : Param) (hr : r ≠ .maxDsc) (M : Fin n → Fin m → ℚ)
    (hM : ∀ a j, 0 ≤ M a j) (b : Fin n) (hb : M b = 0) :
    rankPos r M b ≤ 1 ↔ ∀ a, a < b → M a ≠ 0 := by
  unfold rankPos
  rw [show ∀ x : ℕ, x + 1 ≤ 1 ↔ x = 0 from fun x => by omega, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, precedes_zero_asc r hr M hM b hb, not_and]
  exact ⟨fun h a hab ha => h ha hab, fun h a ha hab => h a hab ha⟩

/-- For `r^dsc_Max`, the zero row `b` has position at most `n - 1` exactly when some other row is
zero. -/
theorem rankPos_zero_dsc (M : Fin (n + 1) → Fin m → ℚ) (hM : ∀ a j, 0 ≤ M a j)
    (hb : M 0 = 0) :
    rankPos .maxDsc M 0 ≤ n ↔ ∃ a, a ≠ 0 ∧ M a = 0 := by
  unfold rankPos
  have hfilt : Finset.univ.filter (fun a => precedes .maxDsc M a 0) =
      Finset.univ.filter (fun a => M a ≠ 0) := by
    ext a
    simp [precedes_zero_dsc M hM 0 hb a]
  rw [hfilt]
  have hsub : Finset.univ.filter (fun a => M a ≠ 0) ⊆ Finset.univ.erase 0 := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_erase.2 ⟨fun h => ha (h ▸ hb), Finset.mem_univ a⟩
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
    simp [Finset.card_erase_of_mem]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have heq : Finset.univ.filter (fun a => M a ≠ 0) = Finset.univ.erase 0 := by
      apply Finset.Subset.antisymm hsub
      intro a ha
      have ha0 := Finset.ne_of_mem_erase ha
      simp [hall a ha0]
    rw [heq, hcard] at h
    omega
  · rintro ⟨a, ha0, ha⟩
    have hlt : Finset.univ.filter (fun a => M a ≠ 0) ⊂ Finset.univ.erase 0 := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => ?_⟩
      have : a ∈ Finset.univ.filter (fun a => M a ≠ 0) := h ▸ Finset.mem_erase.2 ⟨ha0, Finset.mem_univ a⟩
      simp [ha] at this
    have := Finset.card_lt_card hlt
    omega

end Thm12
