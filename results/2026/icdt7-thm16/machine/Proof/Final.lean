import Proof.Value
import Proof.Count
import Proof.Reverse

/-! The count of the query matrix determines the permanent. -/

namespace Thm16

open Problem Cslib.Complexity

/-- Splitting the columns into the main columns and the `Y` columns. -/
def joinEquiv (m p : ℕ) : (Fin m → Bool) × (Fin p → Bool) ≃ (Fin (m + p) → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

theorem joinEquiv_apply (m p : ℕ) (u : Fin m → Bool) (y : Fin p → Bool) (c : Fin (m + p)) :
    joinEquiv m p (u, y) c =
      if h : (c : ℕ) < m then u ⟨c, h⟩ else y ⟨c - m, by omega⟩ := by
  rcases c with ⟨c, hc⟩
  simp only [joinEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id]
  split_ifs with h
  · have : (⟨c, hc⟩ : Fin (m + p)) = Fin.castAdd p ⟨c, h⟩ := rfl
    have h2 : finSumFinEquiv.symm (⟨c, hc⟩ : Fin (m + p)) = Sum.inl ⟨c, h⟩ := by
      rw [this, finSumFinEquiv_symm_apply_castAdd]
    rw [h2, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  · have : (⟨c, hc⟩ : Fin (m + p)) = Fin.natAdd m ⟨c - m, by omega⟩ := by ext; simp; omega
    have h2 : finSumFinEquiv.symm (⟨c, hc⟩ : Fin (m + p)) = Sum.inr ⟨c - m, by omega⟩ := by
      rw [this, finSumFinEquiv_symm_apply_natAdd]
    rw [h2, Equiv.sumArrowEquivProdArrow_symm_apply_inr]

section

variable (A : List (List Bool))

/-- The weight vector on all columns. -/
def wOf (u : Fin (mm A.length) → Bool) (y : Fin (pp A.length) → Bool) : Fin (WW A.length) → Bool :=
  joinEquiv (mm A.length) (pp A.length) (u, y)

theorem isZ_C_iff (u : Fin (mm A.length) → Bool) (y : Fin (pp A.length) → Bool) {a : ℕ}
    (ha : a < 2 * A.length) :
    IsZ (Gw A (wOf A u y) (2 * a)) ↔
      ¬∃ c : Fin (mm A.length), inC A a (c / kk A.length) = true ∧ u c = true := by
  constructor
  · rintro h ⟨c, hc, hu⟩
    have := h ⟨c, by unfold WW; omega⟩
    simp only [Gw, wOf, entry_C A ha] at this
    rw [joinEquiv_apply] at this
    simp [c.2, hc, hu] at this
  · intro h c
    simp only [Gw, wOf]
    rw [entry_C A ha]
    by_cases hcm : (c : ℕ) < mm A.length
    · rw [joinEquiv_apply, dif_pos hcm]
      by_cases hin : inC A a (c / kk A.length) = true
      · have : u ⟨c, hcm⟩ = false := by
          by_contra hne
          exact h ⟨⟨c, hcm⟩, hin, by simpa using hne⟩
        simp [this]
      · simp [hin]
    · simp [hcm]

theorem isZ_Y_iff (u : Fin (mm A.length) → Bool) (y : Fin (pp A.length) → Bool) {t : ℕ}
    (ht : t < pp A.length) :
    IsZ (Gw A (wOf A u y) (4 * A.length + 1 + 2 * t)) ↔
      y ⟨pp A.length - 1 - t, by omega⟩ = false := by
  have hw := joinEquiv_apply _ _ u y ⟨mm A.length + pp A.length - 1 - t, by omega⟩
  rw [dif_neg (by simp; omega)] at hw
  have hidx : mm A.length + pp A.length - 1 - t - mm A.length = pp A.length - 1 - t := by omega
  constructor
  · intro h
    have := h ⟨mm A.length + pp A.length - 1 - t, by unfold WW; omega⟩
    simp only [Gw, wOf, entry_Y A ht, beq_self_eq_true, Bool.true_and] at this
    rw [hw] at this
    simpa [hidx] using this
  · intro h c
    simp only [Gw, wOf, entry_Y A ht]
    by_cases hc : (c : ℕ) = mm A.length + pp A.length - 1 - t
    · rw [joinEquiv_apply, dif_neg (by omega)]
      have hy : ∀ k : Fin (pp A.length), (k : ℕ) = pp A.length - 1 - t → y k = false := by
        intro k hk
        rw [show k = ⟨pp A.length - 1 - t, by omega⟩ from Fin.ext hk]; exact h
      rw [hy _ (by simp; omega)]
      simp
    · simp [hc]

/-- The satisfaction of all clauses by the main columns. -/
def satU (u : Fin (mm A.length) → Bool) : Prop :=
  ∀ v < 2 * A.length, ∃ c : Fin (mm A.length), inC A v (c / kk A.length) = true ∧ u c = true

instance (u : Fin (mm A.length) → Bool) : Decidable (satU A u) := by unfold satU; infer_instance

theorem effect_wOf (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex)
    (u : Fin (mm A.length) → Bool) (y : Fin (pp A.length) → Bool) (hy : y ≠ fun _ => true) :
    effect r (query A) (wOf A u y) = if satU A u then K2 r A.length else K1 r A.length := by
  have hY : ∃ t < pp A.length, IsZ (Gw A (wOf A u y) (4 * A.length + 1 + 2 * t)) := by
    obtain ⟨s, hs⟩ : ∃ s, y s = false := by
      by_contra h; push Not at h; exact hy (funext fun s => by simpa using h s)
    refine ⟨pp A.length - 1 - s, by omega, (isZ_Y_iff A u y (by omega)).2 ?_⟩
    have : (⟨pp A.length - 1 - (pp A.length - 1 - s), by omega⟩ : Fin (pp A.length)) = s := by
      ext; simp; omega
    rw [this, hs]
  rw [effect_value A r hr _ hY]
  have : (∃ a < 2 * A.length, IsZ (Gw A (wOf A u y) (2 * a))) ↔ ¬satU A u := by
    unfold satU
    constructor
    · rintro ⟨a, ha, hz⟩ hs; exact (isZ_C_iff A u y ha).1 hz (hs a ha)
    · intro h
      by_contra h'
      apply h
      intro v hv
      by_contra hc
      exact h' ⟨v, hv, (isZ_C_iff A u y hv).2 hc⟩
  by_cases hs : satU A u
  · rw [if_neg (by rw [this]; exact not_not.2 hs), if_pos hs]
  · rw [if_pos (this.2 hs), if_neg hs]

theorem effect_le (r : Param) (w : Fin (WW A.length) → Bool) :
    effect r (query A) w ≤ (query A).length := by
  unfold effect
  apply maxDisplacement_le
  · intro i; exact ⟨by unfold rank; omega, rank_le _ _ _⟩
  · intro i; exact ⟨by unfold rank; omega, rank_le _ _ _⟩

theorem S_eq_card : S A = (Finset.univ.filter fun u => satU A u).card := rfl

theorem two_pow_bound (n : ℕ) :
    2 ^ mm n * (6 * n + 3 * pp n + 1) < 2 ^ pp n - 1 := by
  have hp : pp n = mm n + (mm n + 2 * n + 10) := by unfold pp; ring
  have hx : mm n + 2 * n < 2 ^ (mm n + 2 * n) := Nat.lt_two_pow_self
  have h1 : 6 * n + 3 * pp n + 2 < 2 ^ (mm n + 2 * n + 10) := by
    rw [pow_add]; unfold pp; norm_num; nlinarith
  have h2 : 2 ^ pp n = 2 ^ mm n * 2 ^ (mm n + 2 * n + 10) := by rw [hp, pow_add]
  have h3 : 1 ≤ 2 ^ mm n := Nat.one_le_two_pow
  set E := 2 ^ mm n
  set X := 2 ^ (mm n + 2 * n + 10)
  set N' := 6 * n + 3 * pp n + 1
  have h4 : E * (N' + 1) ≤ E * (X - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub_one, mul_add_one] at h4
  rw [h2]
  omega

/-- The count of the query matrix. -/
theorem count_query (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex) :
    ∃ J, J < 2 ^ pp A.length - 1 ∧
      count r (query A) = (2 ^ pp A.length - 1) *
        (K2 r A.length * S A + K1 r A.length * (2 ^ mm A.length - S A)) + J := by
  classical
  rw [count_eq_sum r (query_ne_nil A) (query_rows A)]
  have hW : WW A.length = mm A.length + pp A.length := rfl
  rw [← Fintype.sum_equiv (joinEquiv (mm A.length) (pp A.length)) (fun x => effect r (query A)
    (joinEquiv _ _ x)) _ (fun _ => rfl), Fintype.sum_prod_type]
  -- split off the `Y` vector of all ones
  have hsplit : ∀ u : Fin (mm A.length) → Bool,
      ∑ y : Fin (pp A.length) → Bool, effect r (query A) (joinEquiv _ _ (u, y)) =
        effect r (query A) (joinEquiv _ _ (u, fun _ : Fin (pp A.length) => true)) +
          (2 ^ pp A.length - 1) * (if satU A u then K2 r A.length else K1 r A.length) := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin (pp A.length) => true))]
    congr 1
    change ∑ x ∈ _, effect r (query A) (wOf A u x) = _
    rw [Finset.sum_congr rfl (g := fun _ => if satU A u then K2 r A.length else K1 r A.length)
      (fun y hy => effect_wOf A r hr u y (Finset.ne_of_mem_erase hy)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), smul_eq_mul]
    simp
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨_, ?_, add_comm _ _ |>.trans (by
    congr 2
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      ← S_eq_card]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset
      (Fin (mm A.length) → Bool))) (p := fun u => satU A u)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← S_eq_card] at this
    rw [show (Finset.univ.filter fun u => ¬satU A u).card = 2 ^ mm A.length - S A by omega]
    ring)⟩
  calc ∑ u : Fin (mm A.length) → Bool, effect r (query A) (joinEquiv _ _ (u, fun _ : Fin (pp A.length) => true))
      ≤ ∑ _u : Fin (mm A.length) → Bool, (6 * A.length + 3 * pp A.length + 1) :=
        Finset.sum_le_sum fun u _ => by
          have := effect_le A r (joinEquiv _ _ (u, fun _ : Fin (pp A.length) => true)); rw [len_eq] at this; exact this
    _ = 2 ^ mm A.length * (6 * A.length + 3 * pp A.length + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul]
    _ < _ := two_pow_bound _

theorem S_le : S A ≤ 2 ^ mm A.length := by
  unfold S
  calc _ ≤ (Finset.univ : Finset (Fin (mm A.length) → Bool)).card := Finset.card_le_univ _
    _ = _ := by simp

/-- **Correctness of the reduction** for `r^asc_Max`, `r_Sum` and `r_Lex`. -/
theorem post_count (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex) :
    post r (A, count r (query A)) = ZeroOnePermanent A := by
  obtain ⟨J, hJ, hc⟩ := count_query A r hr
  have hK : K2 r A.length < K1 r A.length := by
    unfold K1 K2; split_ifs <;> omega
  have hS := S_le A
  unfold post
  simp only
  rw [hc, mul_comm (2 ^ pp A.length - 1), Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hJ, zero_add]
  have hQ : K1 r A.length * 2 ^ mm A.length -
      (K2 r A.length * S A + K1 r A.length * (2 ^ mm A.length - S A)) =
      (K1 r A.length - K2 r A.length) * S A := by
    have e1 : K1 r A.length * 2 ^ mm A.length =
        K1 r A.length * (2 ^ mm A.length - S A) + K1 r A.length * S A := by
      rw [← mul_add]; congr 1; omega
    rw [e1, Nat.sub_mul]
    have : K2 r A.length * S A ≤ K1 r A.length * S A := Nat.mul_le_mul_right _ hK.le
    omega
  rw [hQ, Nat.mul_div_cancel_left _ (by omega)]
  exact S_digit A

/-- **Correctness of the reduction** for `r^dsc_Max`. -/
theorem post_count_dsc :
    post .maxDsc (A, count .maxDsc (query A).reverse) = ZeroOnePermanent A := by
  rw [count_maxDsc_reverse (query_ne_nil A) (query_rows A)]
  have : post .maxDsc = post .maxAsc := by
    funext x; simp [post, K1, K2, isMax]
  rw [this]
  exact post_count A .maxAsc (Or.inl rfl)

end

end Thm16
