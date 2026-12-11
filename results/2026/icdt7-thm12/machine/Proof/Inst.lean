import Proof.Defs
import Proof.Rank

/-!
# The counts of the constructed instances

`count r (inst r φ)` is the number of weight vectors that hit every support of `supps φ`
(ascending rankings), or `2 ^ m` minus that number (`r^dsc_Max`).
-/

namespace Thm12

open Problem Cslib.Logic.PL

/-- `u` hits the support `S`: some column of `S` has weight one. -/
def Hits (m : ℕ) (u : Fin m → Bool) (S : List ℕ) : Prop := ∃ j : Fin m, j.val ∈ S ∧ u j = true

/-- `u` hits every support: it satisfies the positive formula. -/
def Pu (φ : CNF ℕ) (u : Fin (mcols φ) → Bool) : Prop := ∀ S ∈ supps φ, Hits (mcols φ) u S

instance (φ : CNF ℕ) : DecidablePred (Pu φ) := by
  intro u; unfold Pu Hits; infer_instance

theorem weighted_nonneg (I : Instance) (u : Fin I.numCols → Bool) (a j) :
    0 ≤ weighted (matrix I) (weightVec u) a j := by
  unfold weighted matrix weightVec
  split_ifs <;> norm_num

theorem weighted_eq_zero_iff (I : Instance) (u : Fin I.numCols → Bool) (a) :
    weighted (matrix I) (weightVec u) a = 0 ↔
      ¬∃ j : Fin I.numCols, (I.rows.get a).getD j.val false = true ∧ u j = true := by
  rw [funext_iff]
  simp only [weighted, matrix, weightVec, Pi.zero_apply, mul_eq_zero, ite_eq_right_iff,
    one_ne_zero, imp_false, not_exists, not_and]
  constructor
  · intro h j h1 h2
    rcases h j with h | h <;> simp_all
  · intro h j
    by_cases h1 : (I.rows.get a).getD j.val false = true
    · exact Or.inr (by simpa using h j h1)
    · exact Or.inl (by simpa using h1)

theorem length_rowOf (m : ℕ) (S : List ℕ) : (rowOf m S).length = m := by simp [rowOf]

theorem getD_rowOf (m : ℕ) (S : List ℕ) {j : ℕ} (hj : j < m) :
    (rowOf m S).getD j false = S.contains j := by
  simp [rowOf, List.getD_eq_getElem?_getD, hj]

theorem length_posRows (φ : CNF ℕ) : (posRows φ).length = (supps φ).length := by
  simp [posRows]

/-- `u` hits the row `t`. -/
def HitsRow (m : ℕ) (u : Fin m → Bool) (t : List Bool) : Prop :=
  ∃ j : Fin m, t.getD j.val false = true ∧ u j = true

instance (m : ℕ) (R : List (List Bool)) : DecidablePred fun u : Fin m → Bool =>
    ∀ t ∈ R, HitsRow m u t := by
  intro u; unfold HitsRow; infer_instance

/-- The instance with rows `R` followed by a zero row, which is the row of interest; `k = 1`. -/
abbrev instA (m : ℕ) (R : List (List Bool)) : Instance :=
  ⟨m, R ++ [List.replicate m false], R.length + 1, 1⟩

/-- The instance with a zero row, the row of interest, followed by the rows `R`;
`k = |R|`. -/
abbrev instD (m : ℕ) (R : List (List Bool)) : Instance :=
  ⟨m, List.replicate m false :: R, 1, R.length⟩

theorem count_instA (r : Param) (hr : r ≠ .maxDsc) (m : ℕ) (R : List (List Bool))
    (hR : ∀ t ∈ R, t.length = m) :
    count r (instA m R) = (Finset.univ.filter fun u : Fin m → Bool => ∀ t ∈ R, HitsRow m u t).card := by
  have hwf : WellFormed (instA m R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [instA, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hR t ht
      · simp [instA]
    · simp [instA]
    · simp [instA]
  unfold count
  rw [dite_cond_eq_true (eq_true hwf)]
  congr 1
  apply Finset.filter_congr
  intro u _
  set M := weighted (matrix (instA m R)) (weightVec u)
  have hM : ∀ a j, 0 ≤ M a j := fun a j => weighted_nonneg _ u a j
  have hb : M (rowIdx (instA m R) hwf) = 0 := by
    rw [weighted_eq_zero_iff]
    rintro ⟨j, hj, -⟩
    simp [instA, rowIdx, List.getElem_append_right] at hj
  have hk : (instA m R).k = 1 := rfl
  rw [hk, rankPos_zero_asc r hr M hM _ hb]
  constructor
  · intro h t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    have hi' : i < (instA m R).rows.length := by simp [instA]; omega
    have := h ⟨i, hi'⟩ (by
      show i < (instA m R).row - 1
      simp [instA, hi])
    rw [Ne, weighted_eq_zero_iff, not_not] at this
    have hrow : (instA m R).rows.get ⟨i, hi'⟩ = R[i] := by
      simp [instA, List.getElem_append_left, hi]
    rw [hrow] at this
    exact this
  · intro h a ha
    have ha' : a.val < R.length := by
      have : a.val < (instA m R).row - 1 := ha
      simpa [instA] using this
    rw [Ne, weighted_eq_zero_iff, not_not]
    have hrow : (instA m R).rows.get a = R[a.val] := by
      simp [instA, List.getElem_append_left, ha']
    rw [hrow]
    exact h _ (List.getElem_mem ha')

theorem count_instD (m : ℕ) (R : List (List Bool)) (hR : ∀ t ∈ R, t.length = m) :
    count .maxDsc (instD m R) =
      2 ^ m - (Finset.univ.filter fun u : Fin m → Bool => ∀ t ∈ R, HitsRow m u t).card := by
  have hwf : WellFormed (instD m R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [instD, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp [instD]
      · exact hR t ht
    · simp [instD]
    · simp [instD]
  unfold count
  rw [dite_cond_eq_true (eq_true hwf)]
  have key : ∀ u : Fin m → Bool,
      rankPos .maxDsc (weighted (matrix (instD m R)) (weightVec u)) (rowIdx (instD m R) hwf) ≤
        (instD m R).k ↔ ¬ ∀ t ∈ R, HitsRow m u t := by
    intro u
    have hMdef : ∃ M : Fin (R.length + 1) → Fin m → ℚ, M = weighted (matrix (instD m R)) (weightVec u) :=
      ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ := hMdef
    rw [← hMd]
    have hM : ∀ a j, 0 ≤ M a j := by
      intro a j; rw [hMd]; exact weighted_nonneg (instD m R) u a j
    have hb : M 0 = 0 := by
      rw [hMd]
      rw [weighted_eq_zero_iff]
      rintro ⟨j, hj, -⟩
      simp [instD] at hj
    have h := rankPos_zero_dsc (n := R.length) M hM hb
    have hk : (instD m R).k = R.length := rfl
    have hidx : rowIdx (instD m R) hwf = (0 : Fin (R.length + 1)) := rfl
    rw [hk, hidx, h]
    constructor
    · rintro ⟨a, ha0, ha⟩ hP
      obtain ⟨a, ha2⟩ := a
      obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 :=
        ⟨a - 1, by have : a ≠ 0 := fun h => ha0 (Fin.ext h); omega⟩
      have ha' : a < R.length := by
        have : a + 1 < R.length + 1 := ha2
        omega
      rw [hMd, weighted_eq_zero_iff] at ha
      apply ha
      have hrow : (instD m R).rows.get ⟨a + 1, ha2⟩ = R[a] := by
        simp [instD]
      rw [hrow]
      exact hP _ (List.getElem_mem ha')
    · intro hP
      by_contra hall
      push Not at hall
      apply hP
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
      have hi' : i + 1 < R.length + 1 := by omega
      have := hall ⟨i + 1, hi'⟩ (by simp [Fin.ext_iff])
      rw [hMd, Ne, weighted_eq_zero_iff, not_not] at this
      have hrow : (instD m R).rows.get ⟨i + 1, hi'⟩ = R[i] := by
        simp [instD]
      rw [hrow] at this
      exact this
  rw [Finset.filter_congr fun u _ => key u, Finset.filter_not, Finset.card_sdiff_of_subset
    (Finset.filter_subset _ _)]
  simp

end Thm12
