import Proof.CaseIExtract
import Proof.CaseIIA

/-!
# The recovery of the permanent from the Shapley values, in each case
-/

open Finset Polynomial

namespace Problem

theorem Pd_eq_shap (K : ℕ) (x : ℕ → ℚ) (d : ℕ) :
    Pd K x d = (∑ k ∈ range (K + 1), shapCoeff k (K + d + 1) * x k) *
      ((K + d + 1).factorial / d.factorial) := by
  unfold Pd
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [shapCoeff_eq k K d (by omega)]
  have : ((K + d + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem recover_of_shap (K : ℕ) (x : ℕ → ℚ) (Y : ℕ → ℚ)
    (hY : ∀ d, Y d = ∑ k ∈ range (K + 1), shapCoeff k (K + d + 1) * x k) {k : ℕ} (hk : k ≤ K) :
    recoverD K (fun d => Y d * ((K + d + 1).factorial / d.factorial)) k = x k := by
  have : (fun d => Y d * ((K + d + 1).factorial / d.factorial : ℚ)) = Pd K x := by
    funext d; rw [Pd_eq_shap, hY]
  rw [this, recoverD_Pd K x hk]

theorem coverCount_eq_zero {A : List (List Bool)} (h : (edges A).card < A.length) :
    coverCount A A.length = 0 := by
  unfold coverCount
  rw [powersetCard_eq_empty.2 h]
  rfl

/-! ### Case II, quantile -/

theorem recover_IIQ (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D) {q : ℚ}
    (hα : p.case.val.2 = Agg.qnt q) (hq : 0 < q ∧ q < 1) (A : List (List Bool))
    (hn : A.length ≤ (edges A).card) :
    recoverD (edges A).card (fun d => shapley p (instIIQ D q A d) *
      (((edges A).card + d + 1).factorial / d.factorial)) A.length =
      Cslib.Complexity.ZeroOnePermanent A := by
  rw [recover_of_shap _ (fun k => (coverCount A k : ℚ)) _
    (fun d => shapley_instIIQ p D hτ hα hq A d) hn, coverCount_eq_perm]

/-! ### Case II, average -/

theorem recover_IIA (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D)
    (hα : p.case.val.2 = Agg.avg) (A : List (List Bool)) (hn : A.length ≤ (edges A).card) :
    recoverD (edges A).card (fun d => recoverP (2 * A.length) (fun pp => shapley p (instIIA D A d pp) *
        ∏ c ∈ range (2 * A.length + 1), ((c : ℚ) + 1 + pp)) *
      (((edges A).card + d + 1).factorial / d.factorial)) A.length =
      Cslib.Complexity.ZeroOnePermanent A := by
  rw [recover_of_shap _ (fun k => (coverCount A k : ℚ)) _
    (fun d => recoverP_instIIA p D hτ hα A d) hn, coverCount_eq_perm]

/-! ### Case I -/

/-- The number of copies of each vertex in case I. -/
def rI (A : List (List Bool)) : ℕ := (edges A).card + 1

/-- The instance of case I. -/
def instI {Q : CQ} (D : IData Q) (A : List (List Bool)) (d : ℕ) : Instance :=
  instI' D (MI A.length (edges A) (rI A) d) (PpI A.length (edges A) (rI A) d) (Sum.inl 0)

/-- The number of base players of case I. -/
def KI (A : List (List Bool)) : ℕ := 2 * A.length * rI A + (edges A).card

theorem valid_instI (p : Param) (D : IData p.case.val.1) (A : List (List Bool)) (d : ℕ) :
    Valid p (instI D A d) :=
  valid_instI' p D _ _ _ (by unfold PpI; exact mem_insert_self _ _)

theorem shapley_instI (p : Param) (D : IData p.case.val.1) (hτ : p.tau = fun _ => 1)
    (A : List (List Bool)) (d : ℕ) :
    shapley p (instI D A d) = ∑ k ∈ range (KI A + 1),
      shapCoeff k (KI A + d + 1) * (genI A.length (edges A) (rI A)).coeff k := by
  unfold instI
  rw [shapley_instI' p D hτ _ (PpI A.length (edges A) (rI A) d) _
    (by unfold PpI; exact mem_insert_self _ _), shap_I (fun e he => (edges_lt e he).2)]
  unfold KI
  apply sum_congr rfl
  intro k _
  congr 1
  rw [coeff_genI]
  apply sum_congr rfl
  intro C hC
  exact margI_indep d (mem_powersetCard.1 hC).1

theorem recover_I (p : Param) (D : IData p.case.val.1) (hτ : p.tau = fun _ => 1)
    (A : List (List Bool)) (hn : 1 ≤ A.length) :
    ∑ i ∈ range ((edges A).card + 1), (i.choose A.length : ℚ) *
      ∑ k ∈ range (KI A + 1), recoverD (KI A) (fun d => shapley p (instI D A d) *
        ((KI A + d + 1).factorial / d.factorial)) k * ((-1) ^ (k + i) * (k.choose i : ℚ)) =
      Cslib.Complexity.ZeroOnePermanent A := by
  have hdeg : (genI A.length (edges A) (rI A)).natDegree ≤ KI A := by
    have := natDegree_genI_le (n := A.length) (E := edges A) edges_lt (rI A)
    unfold KI; omega
  rw [← coverCount_eq_perm, ← extractI A (rI A) (by unfold rI; omega) hn (KI A) hdeg]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [recover_of_shap (KI A) (fun k => (genI A.length (edges A) (rI A)).coeff k) _
    (fun d => shapley_instI p D hτ A d) (Nat.lt_succ_iff.1 (mem_range.1 hk))]

end Problem
