import Proof.Count

/-!
# The one-call reduction from counting vertex covers
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- Boolean vertex covers are vertex covers. -/
theorem nVC_eq : nVC A = SharpAllVertexCovers A := by
  classical
  change _ = Nat.card {C : A → Prop // GVertexCover A C}
  unfold nVC
  refine Nat.card_congr
    { toFun := fun x => ⟨fun a => x.1 a = true, fun a b hne hadj => ?_⟩
      invFun := fun C => ⟨fun a => decide (C.1 a), fun e => ?_⟩
      left_inv := fun x => Subtype.ext (funext fun a => by simp)
      right_inv := fun C => Subtype.ext (funext fun a => by simp) }
  · rcases lt_or_gt_of_ne hne with h | h
    · have := x.2 ⟨toLex (b, a), h, Or.inr hadj⟩
      exact this.symm
    · exact x.2 ⟨toLex (a, b), h, Or.inl hadj⟩
  · have hne : e.hi ≠ e.lo := e.lo_lt_hi.ne'
    rcases e.2.2 with h | h
    · simpa using C.2 _ _ hne h
    · simpa using (C.2 _ _ hne.symm h).symm

theorem nE_le [Finite A] : nE A ≤ Nat.card A * Nat.card A := by
  unfold nE
  have : Finite (A ×ₗ A) := Finite.of_equiv (A × A) toLex
  calc Nat.card (Edge A) ≤ Nat.card (A ×ₗ A) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = Nat.card (A × A) := Nat.card_congr toLex.symm
    _ = _ := Nat.card_prod _ _

theorem two_pow_ge (m : ℕ) (hm : 2 ≤ m) : m + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem E0_lt [Finite A] [Nonempty A] (q : Problem.Param) :
    E0 q A < 2 ^ (3 * Nat.card A * Nat.card A) - 1 := by
  set n := Nat.card A with hn
  have hn1 : 1 ≤ n := Nat.card_pos
  have hV := nVC_le (A := A)
  have hE := nE_le (A := A)
  rw [← hn] at hV hE
  have h1 : E0 q A ≤ (2 * nE A + 1) * 2 ^ n := by
    unfold E0
    have : (if tFull q = true then nE A else 0) ≤ 2 * nE A + 1 := by split_ifs <;> omega
    calc _ ≤ (2 * nE A + 1) * nVC A + (2 * nE A + 1) * (2 ^ n - nVC A) := by gcongr
      _ = (2 * nE A + 1) * 2 ^ n := by rw [← mul_add]; congr 1; omega
  have h2 : (2 * nE A + 1) * 2 ^ n ≤ (2 * (n * n) + 1) * 2 ^ n := by gcongr
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn1
  have h3 : 2 * (n * n) + 2 ≤ 2 ^ (2 * (n * n)) := two_pow_ge _ (by nlinarith)
  have h4 : 2 ^ (2 * (n * n)) * 2 ^ n ≤ 2 ^ (3 * n * n) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h5 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have h6 : (2 * (n * n) + 2) * 2 ^ n ≤ 2 ^ (3 * n * n) :=
    (Nat.mul_le_mul_right _ h3).trans h4
  have h7 : (2 * (n * n) + 2) * 2 ^ n = (2 * (n * n) + 1) * 2 ^ n + 2 ^ n := by ring
  omega

/-- Recovering the number of vertex covers from the answer of the oracle. -/
theorem recover [Finite A] [Nonempty A] (q : Problem.Param) (N E1 : ℕ)
    (hN : N = E0 q A + (2 ^ (3 * Nat.card A * Nat.card A) - 1) * E1) :
    nVC A = 2 ^ Nat.card A - (N % (2 ^ (3 * Nat.card A * Nat.card A) - 1) -
      (if tFull q = true then nE A else 0) * 2 ^ Nat.card A) /
        (if tFull q = true then nE A + 1 else 2 * nE A + 1) := by
  have hmod : N % (2 ^ (3 * Nat.card A * Nat.card A) - 1) = E0 q A := by
    rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (E0_lt q)]
  rw [hmod]
  have hV := nVC_le (A := A)
  unfold E0
  set V := nVC A
  set U := 2 ^ Nat.card A - V with hU
  have hVU : 2 ^ Nat.card A = V + U := by omega
  split_ifs with hT
  · have : nE A * V + (2 * nE A + 1) * U - nE A * 2 ^ Nat.card A = (nE A + 1) * U := by
      rw [hVU]; rw [show (2 * nE A + 1) * U = nE A * U + (nE A + 1) * U by ring, mul_add]; omega
    rw [this, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    omega
  · simp only [zero_mul, zero_add, Nat.sub_zero]
    rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    omega

end Thm16
