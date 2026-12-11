import Mathlib
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-! Perfect matchings as covering edge sets, and the extraction of their number from the
polynomial of the independent sets. -/

namespace Proof

open Finset Polynomial

variable (A : List (List Bool))

/-- The entry `(i, j)` of a table. -/
def entry (i j : ℕ) : Bool := (A.getD i []).getD j false

/-- The edges `(i, j)` (row `i`, column `j`) of the bipartite graph of the table. -/
def edges : Finset (ℕ × ℕ) :=
  (range A.length ×ˢ range A.length).filter fun e => entry A e.1 e.2

/-- The vertices covered by a set of edges: row `i` is vertex `i`, column `j` is `n + j`. -/
def cover (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  F.biUnion fun e => {e.1, A.length + e.2}

lemma mem_edges {e : ℕ × ℕ} :
    e ∈ edges A ↔ e.1 < A.length ∧ e.2 < A.length ∧ entry A e.1 e.2 = true := by
  simp [edges, and_assoc]

lemma cover_subset {F : Finset (ℕ × ℕ)} (hF : F ⊆ edges A) : cover A F ⊆ range (2 * A.length) := by
  intro v hv
  simp only [cover, mem_biUnion, mem_insert, mem_singleton] at hv
  obtain ⟨e, he, rfl | rfl⟩ := hv
  · have := (mem_edges A).1 (hF he); simp only [mem_range]; omega
  · have := (mem_edges A).1 (hF he); simp only [mem_range]; omega

lemma card_cover_le {F : Finset (ℕ × ℕ)} (hF : F ⊆ edges A) : (cover A F).card ≤ 2 * A.length := by
  simpa using card_le_card (cover_subset A hF)

lemma card_cover_le_two_mul (F : Finset (ℕ × ℕ)) : (cover A F).card ≤ 2 * F.card := by
  unfold cover
  refine (card_biUnion_le).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun e _ => card_insert_le _ _ |>.trans (by simp)

/-- The covering edge sets with `n` edges. -/
noncomputable def pmSets : Finset (Finset (ℕ × ℕ)) :=
  (edges A).powerset.filter fun F => (cover A F).card = 2 * A.length ∧ F.card = A.length

lemma getD_fin (i : Fin A.length) : A.getD i [] = A[i] := by
  simp

theorem card_pmSets : (pmSets A).card = Cslib.Complexity.ZeroOnePermanent A := by
  classical
  rw [Cslib.Complexity.zeroOnePermanent_eq_card]
  let Fσ : Equiv.Perm (Fin A.length) → Finset (ℕ × ℕ) := fun σ =>
    univ.image fun i : Fin A.length => ((i : ℕ), (σ i : ℕ))
  symm
  refine card_bij (fun σ _ => Fσ σ) ?_ ?_ ?_
  · -- maps into
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hsub : Fσ σ ⊆ edges A := by
      intro e he
      simp only [Fσ, mem_image, mem_univ, true_and] at he
      obtain ⟨i, rfl⟩ := he
      rw [mem_edges]
      refine ⟨i.2, (σ i).2, ?_⟩
      simp only [entry]
      rw [getD_fin A i]
      exact hσ i
    have hcardF : (Fσ σ).card = A.length := by
      simp only [Fσ]
      rw [card_image_of_injective _ (fun i j h => Fin.ext (Prod.mk.inj h).1)]
      simp
    have hcov : cover A (Fσ σ) = range (2 * A.length) := by
      refine Finset.eq_of_subset_of_card_le (cover_subset A hsub) ?_
      refine card_le_card fun v hv => ?_
      simp only [mem_range] at hv
      simp only [cover, Fσ, mem_biUnion, mem_image, mem_univ, true_and, mem_insert,
        mem_singleton]
      by_cases hv' : v < A.length
      · exact ⟨_, ⟨⟨v, hv'⟩, rfl⟩, Or.inl rfl⟩
      · refine ⟨_, ⟨σ.symm ⟨v - A.length, by omega⟩, rfl⟩, Or.inr ?_⟩
        simp only [Equiv.apply_symm_apply]
        omega
    simp only [pmSets, mem_filter, mem_powerset]
    exact ⟨hsub, by rw [hcov]; simp, hcardF⟩
  · -- injective
    intro σ _ τ _ h
    ext i
    have : ((i : ℕ), (σ i : ℕ)) ∈ Fσ τ := by
      rw [← h]; simp only [Fσ, mem_image, mem_univ, true_and]; exact ⟨i, rfl⟩
    simp only [Fσ, mem_image, mem_univ, true_and] at this
    obtain ⟨i', hi'⟩ := this
    have h1 : i' = i := Fin.ext (Prod.mk.inj hi').1
    subst h1
    exact (Prod.mk.inj hi').2.symm
  · -- surjective
    intro F hF
    simp only [pmSets, mem_filter, mem_powerset] at hF
    obtain ⟨hFE, hcov, hcard⟩ := hF
    have hcov' : cover A F = range (2 * A.length) :=
      Finset.eq_of_subset_of_card_le (cover_subset A hFE) (by simp [hcov])
    have hrow : ∀ i < A.length, ∃ j, (i, j) ∈ F := by
      intro i hi
      have : i ∈ cover A F := by rw [hcov']; simp; omega
      simp only [cover, mem_biUnion, mem_insert, mem_singleton] at this
      obtain ⟨e, he, h | h⟩ := this
      · exact ⟨e.2, by rw [h]; exact he⟩
      · omega
    have hcol : ∀ j < A.length, ∃ i, (i, j) ∈ F := by
      intro j hj
      have : A.length + j ∈ cover A F := by rw [hcov']; simp; omega
      simp only [cover, mem_biUnion, mem_insert, mem_singleton] at this
      obtain ⟨e, he, h | h⟩ := this
      · have := (mem_edges A).1 (hFE he); omega
      · exact ⟨e.1, by have : j = e.2 := by omega
                       rw [this]; exact he⟩
    have hinj2 : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
      refine injOn_of_surjOn_of_card_le (t := range A.length) Prod.snd ?_ ?_ (by simp [hcard])
      · intro e he
        have := (mem_edges A).1 (hFE he)
        simp only [coe_range, Set.mem_Iio]; exact this.2.1
      · intro j hj
        simp only [coe_range, Set.mem_Iio] at hj
        obtain ⟨i, hi⟩ := hcol j hj
        exact ⟨(i, j), hi, rfl⟩
    choose g hg using hrow
    let g' : Fin A.length → Fin A.length := fun i =>
      ⟨g i i.2, ((mem_edges A).1 (hFE (hg i i.2))).2.1⟩
    have hg'inj : Function.Injective g' := by
      intro i i' h
      have h' : g i i.2 = g i' i'.2 := congrArg Fin.val h
      have := hinj2 (hg i i.2) (hg i' i'.2) (by simpa using h')
      exact Fin.ext (Prod.mk.inj this).1
    let σ : Equiv.Perm (Fin A.length) := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg'inj)
    have hFσ : Fσ σ = F := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        simp only [Fσ, mem_image, mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he
        exact hg i i.2
      · rw [hcard]
        simp only [Fσ]
        rw [card_image_of_injective _ (fun i j h => Fin.ext (Prod.mk.inj h).1)]
        simp
    refine ⟨σ, ?_, hFσ⟩
    simp only [mem_filter, mem_univ, true_and]
    intro i
    have := (mem_edges A).1 (hFE (hg i i.2))
    simp only [entry] at this
    rw [getD_fin A i] at this
    exact this.2.2


/-- The polynomial of the independent sets of the graph whose vertices are replicated `r`
times. -/
noncomputable def Ppoly (r : ℕ) : ℚ[X] :=
  ∑ F ∈ (edges A).powerset, (1 - X : ℚ[X]) ^ F.card * X ^ ((edges A).card - F.card) *
    X ^ (r * (cover A F).card)

/-- Its part coming from the covering edge sets. -/
noncomputable def Kpoly : ℚ[X] :=
  ∑ F ∈ (edges A).powerset.filter (fun F => (cover A F).card = 2 * A.length),
    (1 - X : ℚ[X]) ^ F.card * X ^ ((edges A).card - F.card)

lemma natDegree_term_le (a b : ℕ) : ((1 - X : ℚ[X]) ^ a * X ^ b).natDegree ≤ a + b := by
  refine (natDegree_mul_le).trans (add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have : (1 - X : ℚ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    nlinarith
  · simp

lemma coeff_Ppoly (r : ℕ) (hr : (edges A).card < r) (i : ℕ) :
    (Ppoly A r).coeff (i + r * (2 * A.length)) = (Kpoly A).coeff i := by
  simp only [Ppoly, Kpoly, finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun F hF => ?_
  rw [mem_powerset] at hF
  have hle := card_cover_le A hF
  have hFE : F.card ≤ (edges A).card := card_le_card hF
  split_ifs with hc
  · rw [hc, coeff_mul_X_pow]
  · apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_mul_le) ?_
    have h1 := natDegree_term_le F.card ((edges A).card - F.card)
    have h2 : (X ^ (r * (cover A F).card) : ℚ[X]).natDegree = r * (cover A F).card := by simp
    rw [h2]
    have hlt : (cover A F).card + 1 ≤ 2 * A.length := by omega
    have : r * ((cover A F).card + 1) ≤ r * (2 * A.length) := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_succ] at this
    omega

lemma coeff_one_sub_X_pow_zero (m : ℕ) : ((1 - X : ℚ[X]) ^ m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; simp

lemma comp_Kpoly :
    (Kpoly A).comp (1 - X) = ∑ F ∈ (edges A).powerset.filter
      (fun F => (cover A F).card = 2 * A.length),
      (X : ℚ[X]) ^ F.card * (1 - X) ^ ((edges A).card - F.card) := by
  simp only [Kpoly, Polynomial.sum_comp, mul_comp, pow_comp, sub_comp, one_comp, X_comp]
  refine sum_congr rfl fun F _ => ?_
  ring

lemma coeff_comp_Kpoly :
    ((Kpoly A).comp (1 - X)).coeff A.length = ((pmSets A).card : ℚ) := by
  rw [comp_Kpoly, finsetSum_coeff, pmSets, card_filter, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun F hF => ?_
  rw [mem_powerset] at hF
  by_cases hc : (cover A F).card = 2 * A.length
  · have h2 := card_cover_le_two_mul A F
    rw [coeff_X_pow_mul']
    by_cases hn : F.card = A.length
    · simp [hc, hn, coeff_one_sub_X_pow_zero]
    · have : ¬ F.card ≤ A.length := by omega
      simp [hc, hn, this]
  · simp [hc]

lemma Kpoly_natDegree : (Kpoly A).natDegree ≤ (edges A).card := by
  unfold Kpoly
  refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
  rw [mem_filter, mem_powerset] at hF
  have := natDegree_term_le F.card ((edges A).card - F.card)
  have := card_le_card hF.1
  omega

/-- **Extraction of the number of perfect matchings.** -/
theorem extract (r : ℕ) (hr : (edges A).card < r) :
    ∑ i ∈ range ((edges A).card + 1),
        (Ppoly A r).coeff (i + r * (2 * A.length)) * ((1 - X : ℚ[X]) ^ i).coeff A.length =
      (Cslib.Complexity.ZeroOnePermanent A : ℚ) := by
  rw [← card_pmSets, ← coeff_comp_Kpoly]
  simp only [coeff_Ppoly A r hr]
  conv_rhs => rw [(Kpoly A).as_sum_range' ((edges A).card + 1) (by
    have := Kpoly_natDegree A; omega)]
  rw [Polynomial.sum_comp, finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]

end Proof
