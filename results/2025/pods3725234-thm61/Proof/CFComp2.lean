import Proof.CFComp1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Completeness, part 2: the numbers of a certificate satisfy the system

`Cert.sol`: the numbers `Cert.val` and bits `Cert.bt` of a certificate are below `2^W` and
satisfy every row.
-/

namespace CF.Cmp

open FirstOrder Language Structure DescriptiveComplexity Spec Sys IPGen Snd Snd.Sol
open Classical

attribute [local instance] ftA

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

namespace Cert

variable {k mN : ℕ} (C : Cert k mN A) (hmN : 2 ≤ mN)

theorem le_Bd {j : ℕ} (hj : j ≤ 3) : 2 ^ (C.W.P + j) * C.Δ ≤ C.Bd := by
  unfold Bd
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem rk_lt {q : A} (hq : CFBitpos q) : rk q < C.W.P := by
  obtain ⟨i, rfl⟩ := (C.W.hen.posn_iff q).mp hq
  rw [C.rk_eq]; exact i.2

theorem val_le_Bd (f : NF) (idx : Fin 3 → A) (hf : f ≠ .SP ∧ f ≠ .SQ ∧ f ≠ .H2 ∧ f ≠ .SC) :
    C.val hmN f idx ≤ C.Bd := by
  have h0 := C.le_Bd (j := 0) (by omega)
  have h1 := C.le_Bd (j := 1) (by omega)
  have h2 := C.le_Bd (j := 2) (by omega)
  have h3 := C.le_Bd (j := 3) (by omega)
  simp only [add_zero] at h0
  cases f with
  | DEL => simp only [val]; unfold Bd; exact Nat.le_mul_of_pos_right _ (by positivity)
  | V | V2 =>
    simp only [val]
    split_ifs with h
    · refine le_trans ?_ h0
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (C.rk_lt h.2).le) (C.G_le _ _)
    · exact Nat.zero_le _
  | E => exact (C.Eval_le _ _).trans h0
  | YP =>
    simp only [val]
    have := C.Zc_abs_le (idx 0)
    have : ((C.Zc (idx 0)).toNat : ℤ) ≤ 2 ^ (C.W.P + 1) * C.Δ := by
      rw [Int.toNat_eq_max]; exact max_le (le_trans (le_abs_self _) this) (by positivity)
    have : (C.Zc (idx 0)).toNat ≤ 2 ^ (C.W.P + 1) * C.Δ := by exact_mod_cast this
    omega
  | YM =>
    simp only [val]
    have := C.Zc_abs_le (idx 0)
    have : ((-C.Zc (idx 0)).toNat : ℤ) ≤ 2 ^ (C.W.P + 1) * C.Δ := by
      rw [Int.toNat_eq_max]; exact max_le (le_trans (neg_le_abs _) this) (by positivity)
    have : (-C.Zc (idx 0)).toNat ≤ 2 ^ (C.W.P + 1) * C.Δ := by exact_mod_cast this
    omega
  | PP => exact (C.PP_le idx).trans h2
  | QQ => exact (C.QQ_le idx).trans h2
  | H =>
    simp only [val]
    have e1 := C.Eval_le (idx 0) (idx 2)
    have e2 := C.Eval_le (idx 1) (idx 2)
    have e3 := C.Zc_abs_le (idx 2)
    have e3' : (-C.Zc (idx 2)).toNat ≤ 2 ^ (C.W.P + 1) * C.Δ := by
      have : ((-C.Zc (idx 2)).toNat : ℤ) ≤ 2 ^ (C.W.P + 1) * C.Δ := by
        rw [Int.toNat_eq_max]; exact max_le (le_trans (neg_le_abs _) e3) (by positivity)
      exact_mod_cast this
    have e4 := C.PP_le idx
    have q1 : 2 ^ (C.W.P + 1) * C.Δ = 2 * (2 ^ C.W.P * C.Δ) := by ring
    have q2 : 2 ^ (C.W.P + 2) * C.Δ = 4 * (2 ^ C.W.P * C.Δ) := by ring
    have q3 : 2 ^ (C.W.P + 3) * C.Δ = 8 * (2 ^ C.W.P * C.Δ) := by ring
    split_ifs <;> omega
  | SP => exact absurd rfl hf.1
  | SQ => exact absurd rfl hf.2.1
  | TOT => exact C.TOT_le idx
  | CS => simp only [val]; exact le_trans (Nat.sub_le _ _) ((C.Eval_le _ _).trans h0)
  | DSS => simp only [val]; exact le_trans (Nat.sub_le _ _) (C.TOT_le _)
  | SC => exact absurd rfl hf.2.2.2
  | H2 => exact absurd rfl hf.2.2.1

theorem slotTOT_le (a w : A) : C.slotTOT a w ≤ C.Bd := by
  unfold slotTOT; split_ifs <;> exact C.TOT_le _

theorem val_lt (f : NF) (idx : Fin 3 → A) :
    C.val hmN f idx < 2 ^ IPGen.W (sys (wfcF k) mN hmN) A := by
  have hB := C.Bd_le hmN
  have hM := C.M_lt hmN
  have hBpos : 0 < C.Bd := by unfold Bd; exact Nat.mul_pos C.hΔ (by positivity)
  by_cases hf : f ≠ .SP ∧ f ≠ .SQ ∧ f ≠ .H2 ∧ f ≠ .SC
  · have := C.val_le_Bd hmN f idx hf
    omega
  · simp only [not_and_or, not_not] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · simp only [val]; split_ifs <;> omega
    · simp only [val]; split_ifs <;> omega
    · simp only [val]
      have := C.slotTOT_le (idx 0) (idx 2)
      split_ifs <;> omega
    · simp only [val]
      have := C.slotTOT_le (idx 0) (idx 2)
      split_ifs <;> omega

/-! ### The rows -/

/-- Shorthand. -/
noncomputable abbrev Tw (k mN : ℕ) (hmN : 2 ≤ mN) (A : Type) [Spec.cfLang.Structure A]
    [LinearOrder A] [Finite A] [Nonempty A] : ℕ := 2 ^ IPGen.W (sys (wfcF k) mN hmN) A - 1

theorem val_le_T (f : NF) (idx : Fin 3 → A) : C.val hmN f idx ≤ Tw k mN hmN A := by
  have := C.val_lt hmN f idx; simp only [Tw]; omega

theorem rhs_W (ρ : RF) (ι : Fin 3 → A) (h : rWS ρ = true) (h1 : ¬ (r1S (wfcF k) ρ).Realize ι) :
    rhs (sys (wfcF k) mN hmN) A ρ ι = Tw k mN hmN A := by
  simp [rhs, R1, h, h1, Tw]

theorem idx_tr (ι : Fin 3 → A) : ι = tr (ι 0) (ι 1) (ι 2) := by
  funext k; fin_cases k <;> rfl

theorem row_wf (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .wf ι = rhs (sys (wfcF k) mN hmN) A .wf ι := by
  rw [lhs_wf]
  have hw : (wfcF k).Realize ι := (realize_wfcF k ι).mpr
    ⟨⟨C.W.core, C.W.shape⟩, C.hp, C.hn, C.hsg, C.hnum⟩
  simp [rhs, R1, r1S, rWS, rMS, hw]

theorem row_dup (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .dup ι = rhs (sys (wfcF k) mN hmN) A .dup ι := by
  rw [lhs_dup, rhs_W hmN _ _ rfl (by simp [r1S])]
  have := C.val_le_T hmN .V ι
  have h : C.val hmN .V2 ι = C.val hmN .V ι := rfl
  rw [h]
  simp only [Tw] at this ⊢
  omega

theorem row_chain (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .chain ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .chain ι = rhs (sys (wfcF k) mN hmN) A .chain ι := by
  have hd' : En (ι 0) (ι 1) ∧ CFBitpos (ι 2) ∧ ∃ q, SuccP (ι 2) q := by
    have := hd
    simp only [Dom, sys, domS, Formula.realize_inf, realize_entF, realize_bpF,
      Formula.realize_iExs, realize_succPF] at this
    obtain ⟨h1, h2, q, h3⟩ := this
    exact ⟨h1, h2, q 0, h3⟩
  obtain ⟨he, hb, q, hq⟩ := hd'
  obtain ⟨i, hi⟩ := (C.W.hen.posn_iff (ι 2)).mp hb
  rw [hi] at hq
  obtain ⟨hi1, rfl⟩ := (C.W.succP_iff i q).mp hq
  rw [lhs_chain, rhs_W hmN _ _ rfl (by simp [r1S])]
  have hsum : (∑ q', if SuccP (ι 2) q' then Tw k mN hmN A - C.val hmN .V (tr (ι 0) (ι 1) q') else 0)
      = Tw k mN hmN A - C.val hmN .V (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩)) := by
    rw [Finset.sum_eq_single (C.W.eq ⟨i + 1, hi1⟩)]
    · rw [if_pos (by rw [hi]; exact (C.W.succP_iff i _).mpr ⟨hi1, rfl⟩)]
    · intro q' _ hq'
      rw [if_neg]
      intro h
      rw [hi] at h
      obtain ⟨_, rfl⟩ := (C.W.succP_iff i q').mp h
      exact hq' rfl
    · simp
  rw [hsum]
  have hV : C.val hmN .V ι = 2 ^ (i : ℕ) * C.G (ι 0) (ι 1) := by
    show (if En (ι 0) (ι 1) ∧ CFBitpos (ι 2) then 2 ^ rk (ι 2) * C.G (ι 0) (ι 1) else 0) = _
    rw [if_pos ⟨he, hb⟩, hi, C.rk_eq]
  have hV2 : C.val hmN .V2 ι = 2 ^ (i : ℕ) * C.G (ι 0) (ι 1) := hV
  have hV' : C.val hmN .V (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩)) =
      2 ^ ((i : ℕ) + 1) * C.G (ι 0) (ι 1) := by
    show (if En (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 0) (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 1) ∧
        CFBitpos (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 2) then
        2 ^ rk (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 2) *
          C.G (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 0) (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩) 1)
        else 0) = _
    rw [if_pos ⟨he, (C.W.hen.posn_iff _).mpr ⟨_, rfl⟩⟩]
    simp only [tr_0, tr_1, tr_2, C.rk_eq]
  have hle := C.val_le_T hmN .V (tr (ι 0) (ι 1) (C.W.eq ⟨i + 1, hi1⟩))
  have h2 : 2 ^ ((i : ℕ) + 1) * C.G (ι 0) (ι 1) = 2 * (2 ^ (i : ℕ) * C.G (ι 0) (ι 1)) := by ring
  rw [hV', h2] at hle
  rw [hV, hV2, hV', h2]
  simp only [Tw] at hle ⊢
  omega

theorem row_dprod (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .dprod ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .dprod ι = rhs (sys (wfcF k) mN hmN) A .dprod ι := by
  have he : En (ι 0) (ι 1) := by
    have := hd
    simp only [Dom, sys, domS, Formula.realize_inf, realize_entF, realize_mnF] at this
    exact this.1
  rw [lhs_dprod, rhs_W hmN _ _ rfl (by simp [r1S])]
  have h := C.sum_Db hmN he
  have h' : (∑ q, if (CFCoord (ι 1) ∧ CFDenBit (ι 0) (ι 1) q) ∨
      (CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ CFEllDen q) then C.val hmN .V (tr (ι 0) (ι 1) q) else 0) =
      C.Δ := h
  rw [h']
  have := C.val_le_T hmN .DEL (z3 A)
  simp only [val, Tw] at this ⊢
  omega

theorem row_nprod (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .nprod ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .nprod ι = rhs (sys (wfcF k) mN hmN) A .nprod ι := by
  have he : En (ι 0) (ι 1) := by
    have := hd
    simp only [Dom, sys, domS, Formula.realize_inf, realize_entF, realize_mnF] at this
    exact this.1
  rw [lhs_nprod, rhs_W hmN _ _ rfl (by simp [r1S])]
  have h := C.sum_Nb hmN he
  have h' : (∑ q, if (CFCoord (ι 1) ∧ CFNumBit (ι 0) (ι 1) q) ∨
      (CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ CFEllNum q) then C.val hmN .V (tr (ι 0) (ι 1) q) else 0) =
      C.Eval (ι 0) (ι 1) := h
  rw [h']
  have := C.val_le_T hmN .E (tr (ι 0) (ι 1) (m0 A))
  simp only [val, Tw, tr_0, tr_1] at this ⊢
  omega

@[simp] theorem val_E_tr (a b c : A) : C.val hmN .E (tr a b c) = C.Eval a b := rfl
@[simp] theorem val_YM_tr (a b c : A) : C.val hmN .YM (tr a b c) = (-C.Zc a).toNat := rfl
@[simp] theorem val_YP_tr (a b c : A) : C.val hmN .YP (tr a b c) = (C.Zc a).toNat := rfl

theorem dom_abs (ρ : RF) (hρ : domS ρ = (ptF 1 ⊓ (coF 2 ⊓ (ptF 0 ⊔ eqF 0 2)) : LC.Formula (Fin 3)))
    (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A ρ ι) :
    Pt (ι 1) ∧ CFCoord (ι 2) ∧ (Pt (ι 0) ∨ ι 0 = ι 2) := by
  have := hd
  simp only [Dom, sys, hρ, Formula.realize_inf, Formula.realize_sup, realize_ptF, realize_coF,
    realize_eqF] at this
  exact this

theorem row_abs1 (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .abs1 ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .abs1 ι = rhs (sys (wfcF k) mN hmN) A .abs1 ι := by
  rw [lhs_abs1, rhs_W hmN _ _ rfl (by simp [r1S])]
  simp only [val_E_tr, val_YM_tr]
  have hH : C.val hmN .H ι =
      (if (CFPos (ι 0) ∨ CFNeg (ι 0) ∨ CFQuery (ι 0)) ∧ CFSgn (ι 0) (ι 2)
        then C.Eval (ι 0) (ι 2) else 0) +
      (if ¬ CFSgn (ι 1) (ι 2) then C.Eval (ι 1) (ι 2) else 0) +
      (if ι 0 = ι 2 then (-C.Zc (ι 2)).toNat else 0) + C.PPv ι := rfl
  have hPP : C.val hmN .PP ι = C.PPv ι := rfl
  have hle := C.val_le_T hmN .H ι
  rw [hPP]
  rw [hH] at hle ⊢
  simp only [Tw] at hle ⊢
  omega

theorem row_abs2 (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .abs2 ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .abs2 ι = rhs (sys (wfcF k) mN hmN) A .abs2 ι := by
  obtain ⟨hu, hc, hz⟩ := dom_abs hmN .abs2 rfl ι hd
  rw [lhs_abs2, rhs_W hmN _ _ rfl (by simp [r1S])]
  simp only [val_E_tr, val_YP_tr]
  have hH : C.val hmN .H ι =
      (if (CFPos (ι 0) ∨ CFNeg (ι 0) ∨ CFQuery (ι 0)) ∧ CFSgn (ι 0) (ι 2)
        then C.Eval (ι 0) (ι 2) else 0) +
      (if ¬ CFSgn (ι 1) (ι 2) then C.Eval (ι 1) (ι 2) else 0) +
      (if ι 0 = ι 2 then (-C.Zc (ι 2)).toNat else 0) + C.PPv ι := rfl
  have hQQ : C.val hmN .QQ ι = C.QQv ι := rfl
  have hle := C.val_le_T hmN .H ι
  rw [hQQ]
  rw [hH] at hle ⊢
  simp only [Tw] at hle ⊢
  -- the abs relation
  have hd1 := C.PP_sub_QQ ι
  have hzc : Pt (ι 0) → ι 0 ≠ ι 2 := fun h e => C.W.pt_not_coord h (e ▸ hc)
  have hcp : ¬ Pt (ι 2) := fun h => C.W.pt_not_coord h hc
  rw [dif, Zv, Ev, Ev] at hd1
  have hY := Int.toNat_sub_toNat_neg (C.Zc (ι 2))
  rcases hz with hz | hz
  · have hne := hzc hz
    have hz' : CFPos (ι 0) ∨ CFNeg (ι 0) ∨ CFQuery (ι 0) := hz
    simp only [hz, hz', if_true, hne, if_false, true_and, add_zero] at hd1 hle ⊢
    by_cases h1 : CFSgn (ι 0) (ι 2) <;> by_cases h2 : CFSgn (ι 1) (ι 2) <;>
      simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true, zero_add,
        add_zero] at hd1 hle ⊢ <;> omega
  · have hcp' : ¬ (CFPos (ι 0) ∨ CFNeg (ι 0) ∨ CFQuery (ι 0)) := by rw [hz]; exact hcp
    have hcp'' : ¬ Pt (ι 0) := by rw [hz]; exact hcp
    simp only [hcp', hcp'', if_false, false_and, zero_add, eq_true hz, if_true] at hd1 hle ⊢
    by_cases h2 : CFSgn (ι 1) (ι 2) <;>
      simp only [h2, if_true, if_false, not_true_eq_false, not_false_eq_true, zero_add,
        add_zero] at hd1 hle ⊢ <;> omega

theorem row_bndP (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .bndP ι = rhs (sys (wfcF k) mN hmN) A .bndP ι := by
  rw [lhs_bndP]
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_bot, if_false, if_true, zero_add,
    Bool.false_eq_true]
  have hPP : C.val hmN .PP ι = C.PPv ι := rfl
  have hle := C.PP_le ι
  have hB := C.le_Bd (j := 2) (by omega)
  have hM := C.Bd_le hmN
  rw [hPP]
  by_cases h : 0 ≤ C.dif ι
  · have hb : C.bt .s ι := h
    have hSP : C.val hmN .SP ι = Mc k mN hmN A - C.PPv ι := by
      show (if 0 ≤ C.dif ι then Mc k mN hmN A - C.PPv ι else 0) = _
      rw [if_pos h]
    rw [hSP, if_neg (not_not_intro hb)]
    simp only [Mc] at hM ⊢
    omega
  · have hb : ¬ C.bt .s ι := h
    have hSP : C.val hmN .SP ι = 0 := by
      show (if 0 ≤ C.dif ι then Mc k mN hmN A - C.PPv ι else 0) = _
      rw [if_neg h]
    have : C.PPv ι = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hSP, if_pos hb, this]
    simp

theorem row_bndQ (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .bndQ ι = rhs (sys (wfcF k) mN hmN) A .bndQ ι := by
  rw [lhs_bndQ]
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_bot, if_false, if_true, zero_add,
    Bool.false_eq_true]
  have hQQ : C.val hmN .QQ ι = C.QQv ι := rfl
  have hle := C.QQ_le ι
  have hB := C.le_Bd (j := 2) (by omega)
  have hM := C.Bd_le hmN
  rw [hQQ]
  by_cases h : 0 ≤ C.dif ι
  · have hb : C.bt .s ι := h
    have hSQ : C.val hmN .SQ ι = 0 := by
      show (if 0 ≤ C.dif ι then 0 else Mc k mN hmN A - C.QQv ι) = _
      rw [if_pos h]
    have : C.QQv ι = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hSQ, if_pos hb, this]
    simp
  · have hb : ¬ C.bt .s ι := h
    have hSQ : C.val hmN .SQ ι = Mc k mN hmN A - C.QQv ι := by
      show (if 0 ≤ C.dif ι then 0 else Mc k mN hmN A - C.QQv ι) = _
      rw [if_neg h]
    rw [hSQ, if_neg hb]
    simp only [Mc] at hM ⊢
    omega

theorem row_tot (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .tot ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .tot ι = rhs (sys (wfcF k) mN hmN) A .tot ι := by
  rw [rhs_W hmN _ _ rfl (by simp [r1S])]
  have hle := C.val_le_T hmN .TOT (tr (ι 0) (ι 1) (m0 A))
  by_cases h : ι 0 = ι 1
  · rw [lhs_tot_y _ _ _ h]
    have hT : C.val hmN .TOT (tr (ι 0) (ι 1) (m0 A)) =
        (∑ c, if CFCoord c then C.val hmN .PP (tr c (ι 1) c) else 0) +
        (∑ c, if CFCoord c then C.val hmN .QQ (tr c (ι 1) c) else 0) := by
      show C.TOTv _ = _
      rw [TOTv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [tr_0, tr_1, h, if_true]
      split_ifs <;> rfl
    rw [hT] at hle ⊢
    simp only [Tw] at hle ⊢
    omega
  · rw [lhs_tot_pt _ _ _ h]
    have hT : C.val hmN .TOT (tr (ι 0) (ι 1) (m0 A)) =
        (∑ c, if CFCoord c then C.val hmN .PP (tr (ι 0) (ι 1) c) else 0) +
        (∑ c, if CFCoord c then C.val hmN .QQ (tr (ι 0) (ι 1) c) else 0) := by
      show C.TOTv _ = _
      rw [TOTv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [tr_0, tr_1, h, if_false]
      split_ifs <;> rfl
    rw [hT] at hle ⊢
    simp only [Tw] at hle ⊢
    omega

theorem dist1_pos_of_ne {ι' : Type} [Finite ι'] {u v : ι' → ℝ} (h : u ≠ v) : 0 < dist1 u v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : Fintype ι' := Fintype.ofFinite ι'
  rw [dist1, finsum_eq_sum_of_fintype]
  have h1 : 0 < |u i - v i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => |u i - v i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem nat_le_of_real {X Y : ℕ} {Δ dX dY : ℝ} (hΔ : 0 < Δ) (hX : (X : ℝ) = Δ * dX)
    (hY : (Y : ℝ) = Δ * dY) (h : dX ≤ dY) : X ≤ Y := by
  have : (X : ℝ) ≤ Y := by rw [hX, hY]; exact mul_le_mul_of_nonneg_left h hΔ.le
  exact_mod_cast this

theorem nat_lt_of_real {X Y : ℕ} {Δ dX dY : ℝ} (hΔ : 0 < Δ) (hX : (X : ℝ) = Δ * dX)
    (hY : (Y : ℝ) = Δ * dY) (h : dX < dY) : X < Y := by
  have : (X : ℝ) < Y := by rw [hX, hY]; exact mul_lt_mul_of_pos_left h hΔ
  exact_mod_cast this

theorem hΔr : (0 : ℝ) < C.Δ := by exact_mod_cast C.hΔ

theorem row_cost (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .cost ι = rhs (sys (wfcF k) mN hmN) A .cost ι := by
  rw [lhs_cost _ _ _ C.W.x₀ C.W.hx₀, rhs_W hmN _ _ rfl (by simp [r1S])]
  have hxpt : Pt C.W.x₀ := Or.inr (Or.inr C.hq)
  have hle : C.TOTv (tr C.W.x₀ C.W.x₀ (m0 A)) ≤ C.Eval C.W.x₀ C.W.x₀ := by
    refine nat_le_of_real C.hΔr (C.TOT_y hxpt) C.Eval_ell ?_
    rw [Snd.Sol.dist1_comm']
    exact C.hcost
  have hE := C.val_le_T hmN .E (tr C.W.x₀ C.W.x₀ (m0 A))
  show C.TOTv (tr C.W.x₀ C.W.x₀ (m0 A)) + (C.Eval C.W.x₀ C.W.x₀ - C.TOTv (tr C.W.x₀ C.W.x₀ (m0 A))) +
    (Tw k mN hmN A - C.Eval C.W.x₀ C.W.x₀) = Tw k mN hmN A
  simp only [val_E_tr] at hE
  omega

theorem row_dist (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .dist ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .dist ι = rhs (sys (wfcF k) mN hmN) A .dist ι := by
  have hd' : (CFPos (ι 0) ∨ CFNeg (ι 0)) ∧ (CFPos (ι 1) ∨ CFNeg (ι 1)) ∧ ι 0 ≠ ι 1 := by
    have := hd
    simp only [Dom, sys, domS, Formula.realize_inf, Formula.realize_not, realize_pnF, realize_eqF,
      realize_mnF] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  obtain ⟨h0, h1, hne⟩ := hd'
  have hp0 : Pt (ι 0) := by rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  have hp1 : Pt (ι 1) := by rcases h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  rw [lhs_dist]
  simp only [rhs, R1, r1S, rWS, Formula.realize_top, if_true]
  have hpos : 0 < C.TOTv (tr (ι 0) (ι 1) (m0 A)) := by
    have h := C.TOT_pt hp0 hp1 hne
    have : (0 : ℝ) < C.TOTv (tr (ι 0) (ι 1) (m0 A)) := by
      rw [h]; exact mul_pos C.hΔr (dist1_pos_of_ne (C.hd _ _ h0 h1 hne))
    exact_mod_cast this
  have hT := C.val_le_T hmN .TOT (tr (ι 0) (ι 1) (m0 A))
  show C.TOTv (tr (ι 0) (ι 1) (m0 A)) - 1 + (Tw k mN hmN A - C.TOTv (tr (ι 0) (ι 1) (m0 A))) =
    2 ^ IPGen.W (sys (wfcF k) mN hmN) A - 1 - 1
  simp only [Tw] at hT ⊢
  change C.TOTv _ ≤ _ at hT
  omega

theorem pn_ne_x {a : A} (ha : CFPos a ∨ CFNeg a) : a ≠ C.W.x₀ := by
  intro e
  rcases ha with ha | ha
  · exact C.W.pos_not_query ha (e ▸ C.hq)
  · exact C.W.neg_not_query ha (e ▸ C.hq)

theorem Zb_x (a : A) (ha : CFPos a ∨ CFNeg a) : C.Zb (tr a C.W.x₀ (m0 A)) ↔ a = C.ax := by
  simp only [Zb, tr_0, tr_1, true_and]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd h.symm (C.pn_ne_x ha)
  · intro h; exact Or.inl h

theorem Zb_y (a : A) (ha : CFPos a ∨ CFNeg a) : C.Zb (tr a a (m0 A)) ↔ a = C.ay := by
  simp only [Zb, tr_0, tr_1, true_and]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact absurd h (C.pn_ne_x ha)
    · exact h
  · intro h; exact Or.inr h

theorem row_selx (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .selx ι = rhs (sys (wfcF k) mN hmN) A .selx ι := by
  rw [lhs_selx _ _ _ C.W.x₀ C.W.hx₀]
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero]
  exact Snd.Sol.sum_one_of_unique _ C.ax fun b => ⟨fun h => (C.Zb_x b h.1).mp h.2,
    fun h => h ▸ ⟨C.hax, (C.Zb_x _ C.hax).mpr rfl⟩⟩

theorem row_sely (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .sely ι = rhs (sys (wfcF k) mN hmN) A .sely ι := by
  rw [lhs_sely]
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero]
  exact Snd.Sol.sum_one_of_unique _ C.ay fun b => ⟨fun h => (C.Zb_y b h.1).mp h.2,
    fun h => h ▸ ⟨C.hay, (C.Zb_y _ C.hay).mpr rfl⟩⟩

theorem row_side (ι : Fin 3 → A) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .side ι = rhs (sys (wfcF k) mN hmN) A .side ι := by
  rw [lhs_side _ _ _ C.W.x₀ C.W.hx₀ (fun a ha => C.pn_ne_x (Or.inl ha))]
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero]
  have e1 : (∑ a, if CFPos a ∧ C.bt .Z (tr a C.W.x₀ (m0 A)) then 1 else 0) =
      if CFPos C.ax then 1 else 0 := by
    by_cases hp : CFPos C.ax
    · rw [if_pos hp]
      exact Snd.Sol.sum_one_of_unique _ C.ax fun b => ⟨fun h => (C.Zb_x b (Or.inl h.1)).mp h.2,
        fun h => h ▸ ⟨hp, (C.Zb_x _ C.hax).mpr rfl⟩⟩
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hp ((C.Zb_x b (Or.inl h1)).mp h2 ▸ h1)
  have e2 : (∑ a, if CFPos a ∧ C.bt .Z (tr a a (m0 A)) then 1 else 0) =
      if CFPos C.ay then 1 else 0 := by
    by_cases hp : CFPos C.ay
    · rw [if_pos hp]
      exact Snd.Sol.sum_one_of_unique _ C.ay fun b => ⟨fun h => (C.Zb_y b (Or.inl h.1)).mp h.2,
        fun h => h ▸ ⟨hp, (C.Zb_y _ C.hay).mpr rfl⟩⟩
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hp ((C.Zb_y b (Or.inl h1)).mp h2 ▸ h1)
  rw [e1, e2]
  have := C.hside
  have hay := C.hay
  have hns : ¬ (CFPos C.ay ∧ CFNeg C.ay) := fun ⟨h1, h2⟩ => (C.W.sorts).pn _ h1 h2
  by_cases h1 : CFPos C.ax <;> by_cases h2 : CFPos C.ay <;> simp_all

theorem dom_cmp' (ρ : RF) (hρ : domS ρ = (pnF 0 ⊓ (pnF 1 ⊓ (oppF 0 1 ⊓ (qF 2 ⊔ eqF 2 0))) :
    LC.Formula (Fin 3))) (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A ρ ι) :
    (CFPos (ι 0) ∨ CFNeg (ι 0)) ∧ (CFPos (ι 1) ∨ CFNeg (ι 1)) ∧ CF.Opp (ι 0) (ι 1) ∧
      (CFQuery (ι 2) ∨ ι 2 = ι 0) := by
  have := hd
  simp only [Dom, sys, hρ, oppF, Formula.realize_inf, Formula.realize_sup, realize_pnF,
    realize_poF, realize_neF, realize_qF, realize_eqF] at this
  exact this

/-- The comparison inequality of a row `(a, b, w)`. -/
theorem cmp_ineq (ι : Fin 3 → A) (h0 : CFPos (ι 0) ∨ CFNeg (ι 0)) (h1 : CFPos (ι 1) ∨ CFNeg (ι 1))
    (hop : CF.Opp (ι 0) (ι 1)) (hw : CFQuery (ι 2) ∨ ι 2 = ι 0) :
    C.slotTOT (ι 1) (ι 2) + (if CFPos (ι 0) then 1 else 0) ≤
      C.slotTOT (ι 0) (ι 2) + (if C.Zb (tr (ι 0) (ι 2) (m0 A)) then 0 else Mc k mN hmN A) := by
  have hB1 := C.slotTOT_le (ι 1) (ι 2)
  have hM := C.Bd_le hmN
  have hBpos : 0 < C.Bd := by unfold Bd; exact Nat.mul_pos C.hΔ (by positivity)
  by_cases hZ : C.Zb (tr (ι 0) (ι 2) (m0 A))
  · rw [if_pos hZ, add_zero]
    have hp0 : Pt (ι 0) := by rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hp1 : Pt (ι 1) := by rcases h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    rcases hw with hq | hy
    · have hx : ι 2 = C.W.x₀ := (C.W.hx₀ _).mp hq
      rw [hx] at hZ
      have hax : ι 0 = C.ax := (C.Zb_x (ι 0) h0).mp hZ
      have hxpt : Pt C.W.x₀ := Or.inr (Or.inr C.hq)
      simp only [slotTOT, if_pos hq]
      rw [hx]
      have hf := C.hfx (ι 1) (hax ▸ hop)
      have e1 := C.TOT_pt hxpt hp1 (C.pn_ne_x h1).symm
      have e0 := C.TOT_pt hxpt hp0 (C.pn_ne_x h0).symm
      rw [← hax] at hf
      split_ifs at hf ⊢ with hpos
      · have := nat_lt_of_real C.hΔr e1 e0 hf; omega
      · have := nat_le_of_real C.hΔr e1 e0 hf; omega
    · have hnq : ¬ CFQuery (ι 2) := by rw [hy]; exact fun h => C.pn_ne_x h0 ((C.W.hx₀ _).mp h)
      rw [hy] at hZ
      have hay : ι 0 = C.ay := (C.Zb_y (ι 0) h0).mp hZ
      simp only [slotTOT, if_neg hnq]
      have hf := C.hfy (ι 1) (hay ▸ hop)
      have e1 := C.TOT_y hp1
      have e0 := C.TOT_y hp0
      rw [← hay] at hf
      split_ifs at hf ⊢ with hpos
      · have := nat_lt_of_real C.hΔr e1 e0 hf; omega
      · have := nat_le_of_real C.hΔr e1 e0 hf; omega
  · rw [if_neg hZ]
    split_ifs <;> omega

theorem row_cmp1 (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .cmp1 ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .cmp1 ι = rhs (sys (wfcF k) mN hmN) A .cmp1 ι := by
  obtain ⟨h0, h1, hop, hw⟩ := dom_cmp' hmN .cmp1 rfl ι hd
  have hineq := C.cmp_ineq hmN ι h0 h1 hop hw
  have hH2 := C.val_le_T hmN .H2 ι
  have hSC : C.val hmN .SC ι = (C.slotTOT (ι 0) (ι 2) +
      (if C.Zb (tr (ι 0) (ι 2) (m0 A)) then 0 else Mc k mN hmN A)) -
      C.slotTOT (ι 1) (ι 2) - (if CFPos (ι 0) then 1 else 0) := rfl
  have hH2' : C.val hmN .H2 ι = C.slotTOT (ι 0) (ι 2) +
      (if C.Zb (tr (ι 0) (ι 2) (m0 A)) then 0 else Mc k mN hmN A) := rfl
  simp only [rhs, R1, r1S, rWS, if_true, realize_poF]
  rcases hw with hq | hy
  · have hne : ι 2 ≠ ι 0 := fun e => C.pn_ne_x h0 (e ▸ (C.W.hx₀ _).mp hq)
    rw [lhs_cmp1_x _ _ _ hq hne]
    have hs : C.slotTOT (ι 1) (ι 2) = C.TOTv (tr (ι 2) (ι 1) (m0 A)) := by
      simp only [slotTOT, if_pos hq]
    have hT : C.val hmN .TOT (tr (ι 2) (ι 1) (m0 A)) = C.TOTv (tr (ι 2) (ι 1) (m0 A)) := rfl
    rw [hSC, hT, ← hs]
    rw [hH2'] at hH2 ⊢
    simp only [Tw] at hH2
    split_ifs at hineq hH2 ⊢ <;> omega
  · have hnq : ¬ CFQuery (ι 2) := by rw [hy]; exact fun h => C.pn_ne_x h0 ((C.W.hx₀ _).mp h)
    rw [lhs_cmp1_y _ _ _ hy hnq]
    have hs : C.slotTOT (ι 1) (ι 2) = C.TOTv (tr (ι 1) (ι 1) (m0 A)) := by
      simp only [slotTOT, if_neg hnq]
    have hT : C.val hmN .TOT (tr (ι 1) (ι 1) (m0 A)) = C.TOTv (tr (ι 1) (ι 1) (m0 A)) := rfl
    rw [hSC, hT, ← hs]
    rw [hH2'] at hH2 ⊢
    simp only [Tw] at hH2
    split_ifs at hineq hH2 ⊢ <;> omega

theorem row_cmp2 (ι : Fin 3 → A) (hd : Dom (sys (wfcF k) mN hmN) A .cmp2 ι) :
    lhs (sys (wfcF k) mN hmN) A (C.val hmN) C.bt .cmp2 ι = rhs (sys (wfcF k) mN hmN) A .cmp2 ι := by
  obtain ⟨h0, h1, hop, hw⟩ := dom_cmp' hmN .cmp2 rfl ι hd
  have hH2 := C.val_le_T hmN .H2 ι
  have hH2' : C.val hmN .H2 ι = C.slotTOT (ι 0) (ι 2) +
      (if C.Zb (tr (ι 0) (ι 2) (m0 A)) then 0 else Mc k mN hmN A) := rfl
  rw [rhs_W hmN _ _ rfl (by simp [r1S])]
  rcases hw with hq | hy
  · have hne : ι 2 ≠ ι 0 := fun e => C.pn_ne_x h0 (e ▸ (C.W.hx₀ _).mp hq)
    rw [lhs_cmp2_x _ _ _ hq hne]
    have hs : C.slotTOT (ι 0) (ι 2) = C.TOTv (tr (ι 2) (ι 0) (m0 A)) := by
      simp only [slotTOT, if_pos hq]
    have hT : C.val hmN .TOT (tr (ι 2) (ι 0) (m0 A)) = C.TOTv (tr (ι 2) (ι 0) (m0 A)) := rfl
    rw [hT, ← hs]
    rw [hH2'] at hH2 ⊢
    simp only [Tw] at hH2 ⊢
    by_cases hZ : C.Zb (tr (ι 0) (ι 2) (m0 A))
    · have hZ' : C.bt .Z (tr (ι 0) (ι 2) (m0 A)) := hZ
      rw [if_pos hZ, if_neg (not_not_intro hZ')] at *
      omega
    · have hZ' : ¬ C.bt .Z (tr (ι 0) (ι 2) (m0 A)) := hZ
      rw [if_neg hZ, if_pos hZ'] at *
      simp only [Mc] at hH2 ⊢
      omega
  · have hnq : ¬ CFQuery (ι 2) := by rw [hy]; exact fun h => C.pn_ne_x h0 ((C.W.hx₀ _).mp h)
    rw [lhs_cmp2_y _ _ _ hy hnq]
    have hs : C.slotTOT (ι 0) (ι 2) = C.TOTv (tr (ι 0) (ι 0) (m0 A)) := by
      simp only [slotTOT, if_neg hnq]
    have hT : C.val hmN .TOT (tr (ι 0) (ι 0) (m0 A)) = C.TOTv (tr (ι 0) (ι 0) (m0 A)) := rfl
    rw [hT, ← hs]
    rw [hH2'] at hH2 ⊢
    simp only [Tw] at hH2 ⊢
    by_cases hZ : C.Zb (tr (ι 0) (ι 2) (m0 A))
    · have hZ' : C.bt .Z (tr (ι 0) (ι 2) (m0 A)) := hZ
      rw [if_pos hZ, if_neg (not_not_intro hZ')] at *
      omega
    · have hZ' : ¬ C.bt .Z (tr (ι 0) (ι 2) (m0 A)) := hZ
      rw [if_neg hZ, if_pos hZ'] at *
      simp only [Mc] at hH2 ⊢
      omega

/-- **The solution of a certificate.** -/
noncomputable def sol : Sol k mN hmN A where
  val := C.val hmN
  bt := C.bt
  hval := C.val_lt hmN
  hrows := by
    intro ρ ι hd
    cases ρ with
    | wf => exact C.row_wf hmN ι
    | dup => exact C.row_dup hmN ι
    | chain => exact C.row_chain hmN ι hd
    | dprod => exact C.row_dprod hmN ι hd
    | nprod => exact C.row_nprod hmN ι hd
    | abs1 => exact C.row_abs1 hmN ι hd
    | abs2 => exact C.row_abs2 hmN ι hd
    | bndP => exact C.row_bndP hmN ι
    | bndQ => exact C.row_bndQ hmN ι
    | tot => exact C.row_tot hmN ι hd
    | cost => exact C.row_cost hmN ι
    | dist => exact C.row_dist hmN ι hd
    | selx => exact C.row_selx hmN ι
    | sely => exact C.row_sely hmN ι
    | side => exact C.row_side hmN ι
    | cmp1 => exact C.row_cmp1 hmN ι hd
    | cmp2 => exact C.row_cmp2 hmN ι hd

end Cert

end CF.Cmp
