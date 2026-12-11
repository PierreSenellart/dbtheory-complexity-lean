import Proof.PolyInst
import Proof.Oracle
import CslibFrontier.Computability.Complexity.CookLevin.Counting

/-! # Assembling the reduction -/

set_option linter.deprecated false

namespace Proof

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity Problem Finset

theorem pivCount_le (Q : CQ) (Dn Dx : Finset Fact) (f : Fact) :
    pivCount Q Dn Dx f ≤ 2 ^ Dn.card * Dn.card.factorial := by
  classical
  unfold pivCount
  calc _ ≤ ∑ C ∈ (Dn.erase f).powerset, Dn.card.factorial := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCc : C.card ≤ Dn.card :=
          (Finset.card_le_card (Finset.mem_powerset.1 hC)).trans (Finset.card_erase_le)
        split_ifs
        · calc C.card.factorial * (Dn.card - C.card - 1).factorial
              ≤ C.card.factorial * (Dn.card - C.card).factorial :=
                Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
            _ ≤ Dn.card.factorial :=
                Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hCc)
        · exact Nat.zero_le _
    _ = 2 ^ (Dn.erase f).card * Dn.card.factorial := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
    _ ≤ 2 ^ Dn.card * Dn.card.factorial :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) Finset.card_erase_le)

theorem two_pow_mul_factorial_lt (n : ℕ) : 2 ^ n * n.factorial < 2 ^ (n + n * n + 1) := by
  have h1 : n.factorial ≤ 2 ^ (n * n) :=
    (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n).trans
      (by rw [← pow_mul]))
  calc 2 ^ n * n.factorial ≤ 2 ^ n * 2 ^ (n * n) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (n + n * n) := by rw [pow_add]
    _ < 2 ^ (n + n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The bit bound for the answers to the queries of `φ`. -/
def bdf (φ : CNF ℕ) : ℕ :=
  (2 * Lp φ + 2) + (2 * Lp φ + 2) * (2 * Lp φ + 2) + 1

theorem bdf_pt : ComputableInPolyTime bdf encCNF encUnary := by
  have := Lp_pt
  unfold bdf
  fun_prop

theorem count_lt (p : Param) (w : Wit p.Q) (φ : CNF ℕ) (M : ℕ) (hM : M < Lp φ + 1) :
    count p (w.inst (gdata φ M)) < 2 ^ bdf φ := by
  rw [count_eq p _ (w.valid p (gdata φ M) (gdata_wf φ M))]
  refine (pivCount_le _ _ _ _).trans_lt ((two_pow_mul_factorial_lt _).trans_le ?_)
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hn : (w.inst (gdata φ M)).endo.toFinset.card = Lp φ + M + 2 := by
    rw [w.card_endo _ (gdata_wf φ M)]
    simp only [gdata]
    rw [card_litsL, card_twinsL]
    unfold Lp
    ring
  rw [hn]
  unfold bdf
  have : Lp φ + M + 2 ≤ 2 * Lp φ + 2 := by omega
  have := Nat.mul_le_mul this this
  omega

end Proof

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL Problem

theorem r_pt (q : Param) (w : Wit q.Q) {α : Type} {enc : α ↪ List Bool} {red : α → CNF ℕ}
    (hred : ComputableInPolyTime red enc encCNF) :
    ComputableInPolyTime (fun pr : α × ℕ => w.inst (gdata (red pr.1) pr.2))
      (encPair enc encUnary) Spec.enc := by
  have h1 : ComputableInPolyTime (fun pr : α × ℕ => (red pr.1, pr.2)) (encPair enc encUnary)
      (encPair encCNF encUnary) :=
    (hred.comp (ComputableInPolyTime.fst enc encUnary)).prod (ComputableInPolyTime.snd enc encUnary)
  have h2 := (inst_pt w).comp h1
  exact h2

theorem post'_pt {α : Type} {enc : α ↪ List Bool} {red : α → CNF ℕ}
    (hred : ComputableInPolyTime red enc encCNF) :
    ComputableInPolyTime (fun pr : α × List ℕ => post (red pr.1, pr.2))
      (encPair enc (encList encNat)) encNat := by
  have h1 : ComputableInPolyTime (fun pr : α × List ℕ => (red pr.1, pr.2))
      (encPair enc (encList encNat)) (encPair encCNF (encList encNat)) :=
    (hred.comp (ComputableInPolyTime.fst enc (encList encNat))).prod
      (ComputableInPolyTime.snd enc (encList encNat))
  have h2 := post_pt.comp h1
  exact h2

theorem reduction (q : Param) (w : Wit q.Q) {α : Type} {enc : α ↪ List Bool} {red : α → CNF ℕ}
    (hred : ComputableInPolyTime red enc encCNF) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (Problem.count q))
      (fun a => SharpSAT (red a)) enc encNat := by
  have hcnt : ComputableInPolyTime (fun a => Lp (red a) + 1) enc encUnary := by
    have := Lp_pt.comp hred
    fun_prop
  exact multiQuery (g := Problem.count q) (r := fun pr => w.inst (gdata (red pr.1) pr.2))
    (fun a => Lp (red a) + 1) (fun a => bdf (red a)) (fun pr => post (red pr.1, pr.2))
    (r_pt q w hred) hcnt (bdf_pt.comp hred) (post'_pt hred)
    (fun a j hj => count_lt q w (red a) j hj)
    (fun a => (post_correct q w (red a)).symm)

end Proof

open Proof Cslib.Complexity in
theorem Proof.main' : MainStatement := by
  intro q α enc F hF
  obtain ⟨w⟩ := exists_wit q.Q_noSelfJoins q.Q_not_allHierarchical
  obtain ⟨red, hred, hFeq⟩ := CookLevin.SharpSAT_sharpPHard enc F hF
  have h := reduction q w hred
  have hF' : F = fun a => SharpSAT (red a) := funext hFeq
  rw [hF']
  exact h
