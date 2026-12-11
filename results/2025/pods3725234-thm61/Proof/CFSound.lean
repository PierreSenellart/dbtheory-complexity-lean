import Proof.CFBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Soundness: a solution of the system gives a counterfactual

From numbers and bits satisfying all rows of `sys (wfcF k) mN hmN`: the first-order check
holds (`wfc_of`); the shifted copies are `2^i · G` (`V_eq`); `den · G = Δ` and
`num · G = E` (`dprod_eq`, `nprod_eq`); ...
-/

namespace CF.Snd

open FirstOrder Language Structure DescriptiveComplexity Spec Sys IPGen
open Classical

attribute [local instance] ftA

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable {k mN : ℕ} {hmN : 2 ≤ mN}

/-- A solution of the system. -/
structure Sol (k mN : ℕ) (hmN : 2 ≤ mN) (A : Type) [Spec.cfLang.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] where
  val : NF → (Fin 3 → A) → ℕ
  bt : BF → (Fin 3 → A) → Prop
  hval : ∀ f idx, val f idx < 2 ^ W (sys (wfcF k) mN hmN) A
  hrows : ∀ ρ ι, Dom (sys (wfcF k) mN hmN) A ρ ι →
    lhs (sys (wfcF k) mN hmN) A val bt ρ ι = rhs (sys (wfcF k) mN hmN) A ρ ι

namespace Sol

variable (X : Sol k mN hmN A)

/-- Shorthand for `2^W - 1`. -/
noncomputable abbrev T1 (X : Sol k mN hmN A) : ℕ := 2 ^ W (sys (wfcF k) mN hmN) A - 1

theorem lt_T (f : NF) (idx : Fin 3 → A) : X.val f idx ≤ X.T1 := by
  have := X.hval f idx; simp only [T1]; omega

theorem rhs_rW (ρ : RF) (ι : Fin 3 → A) (h : rWS ρ = true) (h1 : ¬ (r1S (wfcF k) ρ).Realize ι) :
    rhs (sys (wfcF k) mN hmN) A ρ ι = X.T1 := by
  simp [rhs, R1, h, h1, T1]

theorem dom_can (ρ : RF) (h : domS ρ = canRF) : Dom (sys (wfcF k) mN hmN) A ρ (z3 A) := by
  show (domS ρ).Realize (z3 A)
  rw [h]
  simp [canRF, z3, m0_le]

include X in
/-- **The first-order check holds.** -/
theorem wfc_of : (wfcF k).Realize (z3 A) := by
  have := X.hrows .wf (z3 A) (dom_can .wf rfl)
  rw [lhs_wf] at this
  by_contra h
  simp [rhs, R1, r1S, rWS, rMS, h] at this

/-! ### The shifted copies and the products -/

/-- An entry of the structure: a point and a coordinate, or `(x, x)` for `ℓ`. -/
def En (u c : A) : Prop := ((CFPos u ∨ CFNeg u ∨ CFQuery u) ∧ CFCoord c) ∨ (CFQuery u ∧ c = u)

/-- The denominator bits of an entry. -/
def Db (u c q : A) : Prop := (CFCoord c ∧ CFDenBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllDen q)
/-- The numerator bits of an entry. -/
def Nb (u c q : A) : Prop := (CFCoord c ∧ CFNumBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllNum q)

variable (W : WF A)

theorem P_pos : 0 < W.P := by
  obtain ⟨b, hb⟩ := W.exists_ellDen
  obtain ⟨i, -⟩ := (W.hen.posn_iff b).mp (W.bitpos_of_ellDen hb)
  exact lt_of_le_of_lt (Nat.zero_le _) i.2

/-- The lowest bit position. -/
noncomputable def q0 : A := W.eq ⟨0, P_pos W⟩

theorem sum_bitpos (f : A → ℕ) (hf : ∀ q, ¬ CFBitpos q → f q = 0) :
    ∑ q, f q = ∑ i : Fin W.P, f (W.eq i) := by
  rw [← Finset.sum_image (fun i _ j _ h => W.hen.injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hf q fun hb => hq ?_).symm
  obtain ⟨i, rfl⟩ := (W.hen.posn_iff q).mp hb
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

include X in
theorem V_eq (u c : A) (he : En u c) (i : Fin W.P) :
    X.val .V (tr u c (W.eq i)) = 2 ^ (i : ℕ) * X.val .V (tr u c (q0 W)) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp [q0]
  | succ i ih =>
    have hi' : i < W.P := by omega
    have IH := ih hi'
    set ι := tr u c (W.eq ⟨i, hi'⟩)
    have hdup := X.hrows .dup ι (by
      show (domS RF.dup).Realize ι
      simp only [domS, Formula.realize_inf, realize_entF, realize_bpF]
      exact ⟨he, (W.hen.posn_iff _).mpr ⟨_, rfl⟩⟩)
    rw [lhs_dup, X.rhs_rW _ _ rfl (by simp [r1S])] at hdup
    have hchain := X.hrows .chain ι (by
      show (domS RF.chain).Realize ι
      simp only [domS, Formula.realize_inf, realize_entF, realize_bpF, Formula.realize_iExs,
        realize_succPF]
      refine ⟨he, (W.hen.posn_iff _).mpr ⟨_, rfl⟩, fun _ => W.eq ⟨i + 1, hi⟩, ?_⟩
      exact (W.succP_iff _ _).mpr ⟨hi, rfl⟩)
    rw [lhs_chain, X.rhs_rW _ _ rfl (by simp [r1S])] at hchain
    have hsum : (∑ q, if SuccP (ι 2) q then X.T1 - X.val .V (tr (ι 0) (ι 1) q) else 0) =
        X.T1 - X.val .V (tr u c (W.eq ⟨i + 1, hi⟩)) := by
      rw [Finset.sum_eq_single (W.eq ⟨i + 1, hi⟩)]
      · rw [if_pos (show SuccP (ι 2) _ from (W.succP_iff ⟨i, hi'⟩ _).mpr ⟨hi, rfl⟩)]; rfl
      · intro q _ hq
        rw [if_neg]
        intro h
        obtain ⟨_, rfl⟩ := (W.succP_iff ⟨i, hi'⟩ _).mp h
        exact hq rfl
      · simp
    rw [hsum] at hchain
    have h1 := X.lt_T .V2 ι
    have h2 := X.lt_T .V (tr u c (W.eq ⟨i + 1, hi⟩))
    have h3 := X.lt_T .V ι
    simp only [T1] at hdup hchain h1 h2 h3
    have : X.val .V (tr u c (W.eq ⟨i + 1, hi⟩)) = 2 * X.val .V ι := by omega
    rw [this, IH, pow_succ]
    ring

include X in
theorem dprod_eq (u c : A) (he : En u c) :
    Spec.natVal (Db u c) * X.val .V (tr u c (q0 W)) = X.val .DEL (z3 A) := by
  have h := X.hrows .dprod (tr u c (m0 A)) (by
    show (domS RF.dprod).Realize _
    simp only [domS, Formula.realize_inf, realize_entF, realize_mnF]
    exact ⟨he, m0_le⟩)
  rw [lhs_dprod, X.rhs_rW _ _ rfl (by simp [r1S])] at h
  have h' : (∑ q, if (CFCoord c ∧ CFDenBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllDen q) then
      X.val .V (tr u c q) else 0) + (X.T1 - X.val .DEL (z3 A)) = X.T1 := h
  have hs : (∑ q, if (CFCoord c ∧ CFDenBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllDen q) then
      X.val .V (tr u c q) else 0) = Spec.natVal (Db u c) * X.val .V (tr u c (q0 W)) := by
    rw [sum_bitpos W]
    · rw [W.natVal_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [X.V_eq W u c he i]
      simp only [Db]
      by_cases hd : (CFCoord c ∧ CFDenBit u c (W.eq i)) ∨ (CFQuery u ∧ c = u ∧ CFEllDen (W.eq i))
      · simp only [hd, if_true]
      · simp only [hd, if_false, zero_mul]
    · intro q hq
      rw [if_neg]
      rintro (⟨-, h⟩ | ⟨-, -, h⟩)
      · exact hq (W.bitpos_of_denBit h)
      · exact hq (W.bitpos_of_ellDen h)
  rw [hs] at h'
  have := X.lt_T .DEL (z3 A)
  simp only [T1] at h' this
  omega

include X in
theorem nprod_eq (u c : A) (he : En u c) :
    Spec.natVal (Nb u c) * X.val .V (tr u c (q0 W)) = X.val .E (tr u c (m0 A)) := by
  have h := X.hrows .nprod (tr u c (m0 A)) (by
    show (domS RF.nprod).Realize _
    simp only [domS, Formula.realize_inf, realize_entF, realize_mnF]
    exact ⟨he, m0_le⟩)
  rw [lhs_nprod, X.rhs_rW _ _ rfl (by simp [r1S])] at h
  have h' : (∑ q, if (CFCoord c ∧ CFNumBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllNum q) then
      X.val .V (tr u c q) else 0) + (X.T1 - X.val .E (tr u c (m0 A))) = X.T1 := h
  have hs : (∑ q, if (CFCoord c ∧ CFNumBit u c q) ∨ (CFQuery u ∧ c = u ∧ CFEllNum q) then
      X.val .V (tr u c q) else 0) = Spec.natVal (Nb u c) * X.val .V (tr u c (q0 W)) := by
    rw [sum_bitpos W]
    · rw [W.natVal_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [X.V_eq W u c he i]
      simp only [Nb]
      by_cases hd : (CFCoord c ∧ CFNumBit u c (W.eq i)) ∨ (CFQuery u ∧ c = u ∧ CFEllNum (W.eq i))
      · simp only [hd, if_true]
      · simp only [hd, if_false, zero_mul]
    · intro q hq
      rw [if_neg]
      rintro (⟨-, h⟩ | ⟨-, -, h⟩)
      · exact hq (W.bitpos_of_numBit h)
      · exact hq (W.bitpos_of_ellNum h)
  rw [hs] at h'
  have := X.lt_T .E (tr u c (m0 A))
  simp only [T1] at h' this
  omega

/-! ### The absolute values and the totals -/

/-- A point. -/
def Pt (u : A) : Prop := CFPos u ∨ CFNeg u ∨ CFQuery u

/-- The signed scaled entry. -/
noncomputable def Ev (u c : A) : ℤ :=
  if CFSgn u c then -(X.val .E (tr u c (m0 A)) : ℤ) else (X.val .E (tr u c (m0 A)) : ℤ)

/-- The scaled coordinate of `y`. -/
noncomputable def Yv (c : A) : ℤ :=
  (X.val .YP (tr c (m0 A) (m0 A)) : ℤ) - (X.val .YM (tr c (m0 A) (m0 A)) : ℤ)

/-- The scaled coordinate of a slot: a point, or `y` (the slot `c`). -/
noncomputable def Zv (z c : A) : ℤ := if Pt z then X.Ev z c else X.Yv c

include X W in
theorem abs_eq (z u c : A) (hu : Pt u) (hc : CFCoord c) (hz : Pt z ∨ z = c) :
    ((X.val .PP (tr z u c) : ℤ) + X.val .QQ (tr z u c) = |X.Zv z c - X.Ev u c|) := by
  have hdom : ∀ ρ, domS ρ = (ptF 1 ⊓ (coF 2 ⊓ (ptF 0 ⊔ eqF 0 2)) : LC.Formula (Fin 3)) →
      Dom (sys (wfcF k) mN hmN) A ρ (tr z u c) := by
    intro ρ h
    show (domS ρ).Realize _
    rw [h]
    simp only [Formula.realize_inf, Formula.realize_sup, realize_ptF, realize_coF, realize_eqF,
      tr_0, tr_1, tr_2]
    exact ⟨hu, hc, hz⟩
  have h1 := X.hrows .abs1 _ (hdom .abs1 rfl)
  have h2 := X.hrows .abs2 _ (hdom .abs2 rfl)
  have h3 := X.hrows .bndP _ (hdom .bndP rfl)
  have h4 := X.hrows .bndQ _ (hdom .bndQ rfl)
  rw [lhs_abs1, X.rhs_rW _ _ rfl (by simp [r1S])] at h1
  rw [lhs_abs2, X.rhs_rW _ _ rfl (by simp [r1S])] at h2
  rw [lhs_bndP] at h3
  rw [lhs_bndQ] at h4
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_bot, if_false, if_true, zero_add,
    Bool.false_eq_true] at h3 h4
  have hH := X.lt_T .H (tr z u c)
  simp only [T1] at h1 h2 hH
  simp only [tr_0, tr_1, tr_2] at h1 h2
  have hzc : Pt z → z ≠ c := fun h e => W.pt_not_coord h (e ▸ hc)
  have hcp : ¬ Pt c := fun h => W.pt_not_coord h hc
  -- the two abs rows: `PP − QQ = Zv − Ev`
  have hdiff : (X.val .PP (tr z u c) : ℤ) - X.val .QQ (tr z u c) = X.Zv z c - X.Ev u c := by
    rcases hz with hz | rfl
    · have hne := hzc hz
      have hz' : CFPos z ∨ CFNeg z ∨ CFQuery z := hz
      simp only [Zv, Ev, hz, hz', if_true, hne, if_false, add_zero, true_and] at h1 h2 ⊢
      by_cases hs1 : CFSgn z c <;> by_cases hs2 : CFSgn u c <;>
        simp only [hs1, hs2, if_true, if_false, true_and, and_true, and_false, not_true_eq_false,
          not_false_eq_true, zero_add, add_zero] at h1 h2 ⊢ <;> omega
    · have hcp' : ¬ (CFPos z ∨ CFNeg z ∨ CFQuery z) := hcp
      simp only [Zv, Ev, Yv, hcp, hcp', if_false, if_true, false_and, zero_add] at h1 h2 ⊢
      by_cases hs2 : CFSgn u z <;>
        simp only [hs2, if_true, if_false, not_true_eq_false, not_false_eq_true, zero_add,
          add_zero] at h1 h2 ⊢ <;> omega
  -- the bounds: one of them vanishes
  have hor : X.val .PP (tr z u c) = 0 ∨ X.val .QQ (tr z u c) = 0 := by
    by_cases hs : X.bt .s (tr z u c)
    · right; simp only [hs, if_true, not_true_eq_false, if_false] at h3 h4; omega
    · left; simp only [hs, if_false, not_false_eq_true, if_true] at h3 h4; omega
  rw [← hdiff]
  rcases hor with h | h <;> rw [h] <;> simp [abs_of_nonneg, abs_of_nonpos]

include X W in
theorem tot_pt (z u : A) (hz : Pt z) (hu : Pt u) (hne : z ≠ u) :
    (X.val .TOT (tr z u (m0 A)) : ℤ) =
      ∑ c, if CFCoord c then |X.Ev z c - X.Ev u c| else 0 := by
  have h := X.hrows .tot (tr z u (m0 A)) (by
    show (domS RF.tot).Realize _
    simp only [domS, Formula.realize_inf, Formula.realize_sup, realize_ptF, realize_eqF,
      realize_mnF, tr_0, tr_1, tr_2]
    exact ⟨hu, Or.inl hz, m0_le⟩)
  rw [lhs_tot_pt _ _ _ hne, X.rhs_rW _ _ rfl (by simp [r1S])] at h
  have h' : (∑ c, if CFCoord c then X.val .PP (tr z u c) else 0) +
      (∑ c, if CFCoord c then X.val .QQ (tr z u c) else 0) +
      (X.T1 - X.val .TOT (tr z u (m0 A))) = X.T1 := h
  have hT := X.lt_T .TOT (tr z u (m0 A))
  have heq : X.val .TOT (tr z u (m0 A)) = (∑ c, if CFCoord c then X.val .PP (tr z u c) else 0) +
      (∑ c, if CFCoord c then X.val .QQ (tr z u c) else 0) := by
    simp only [T1] at h' hT; omega
  rw [heq, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true]
    rw [X.abs_eq W z u c hu hc (Or.inl hz)]
    simp [Zv, hz]
  · simp [hc]

include X W in
theorem tot_y (u : A) (hu : Pt u) :
    (X.val .TOT (tr u u (m0 A)) : ℤ) =
      ∑ c, if CFCoord c then |X.Yv c - X.Ev u c| else 0 := by
  have h := X.hrows .tot (tr u u (m0 A)) (by
    show (domS RF.tot).Realize _
    simp only [domS, Formula.realize_inf, Formula.realize_sup, realize_ptF, realize_eqF,
      realize_mnF, tr_0, tr_1, tr_2]
    exact ⟨hu, Or.inr trivial, m0_le⟩)
  rw [lhs_tot_y _ _ _ rfl, X.rhs_rW _ _ rfl (by simp [r1S])] at h
  have h' : (∑ c, if CFCoord c then X.val .PP (tr c u c) else 0) +
      (∑ c, if CFCoord c then X.val .QQ (tr c u c) else 0) +
      (X.T1 - X.val .TOT (tr u u (m0 A))) = X.T1 := h
  have hT := X.lt_T .TOT (tr u u (m0 A))
  have heq : X.val .TOT (tr u u (m0 A)) = (∑ c, if CFCoord c then X.val .PP (tr c u c) else 0) +
      (∑ c, if CFCoord c then X.val .QQ (tr c u c) else 0) := by
    simp only [T1] at h' hT; omega
  rw [heq, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true]
    rw [X.abs_eq W c u c hu hc (Or.inr rfl)]
    have : ¬ Pt c := fun h => W.pt_not_coord h hc
    simp [Zv, this]
  · simp [hc]

include X W in
theorem cost_le : X.val .TOT (tr W.x₀ W.x₀ (m0 A)) ≤ X.val .E (tr W.x₀ W.x₀ (m0 A)) := by
  have h := X.hrows .cost (z3 A) (dom_can .cost rfl)
  rw [lhs_cost _ _ _ W.x₀ W.hx₀, X.rhs_rW _ _ rfl (by simp [r1S])] at h
  have hE := X.lt_T .E (tr W.x₀ W.x₀ (m0 A))
  simp only [T1] at h hE
  omega

include X W in
theorem dist_pos (u v : A) (hu : CFPos u ∨ CFNeg u) (hv : CFPos v ∨ CFNeg v) (hne : u ≠ v) :
    1 ≤ X.val .TOT (tr u v (m0 A)) := by
  have h := X.hrows .dist (tr u v (m0 A)) (by
    show (domS RF.dist).Realize _
    simp only [domS, Formula.realize_inf, Formula.realize_not, realize_pnF, realize_eqF,
      realize_mnF, tr_0, tr_1, tr_2]
    exact ⟨hu, hv, hne, m0_le⟩)
  rw [lhs_dist] at h
  simp only [rhs, R1, r1S, rWS, Formula.realize_top, if_true, tr_0, tr_1] at h
  have hT := X.lt_T .TOT (tr u v (m0 A))
  have hW := W_ge_two (S := sys (wfcF k) mN hmN) (A := A)
  have : 4 ≤ 2 ^ IPGen.W (sys (wfcF k) mN hmN) A := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW
  simp only [T1] at hT
  omega

/-! ### The selectors and the comparisons -/

theorem exists_unique_of_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (h : (∑ a, if p a then 1 else 0) = 1) : ∃ a, p a ∧ ∀ b, p b → b = a := by
  rw [← Finset.card_filter] at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  refine ⟨a, ?_, fun b hb => ?_⟩
  · have : a ∈ Finset.univ.filter p := by rw [ha]; exact Finset.mem_singleton_self a
    simpa using this
  · have : b ∈ Finset.univ.filter p := by simpa using hb
    rw [ha] at this
    exact Finset.mem_singleton.mp this

theorem sum_one_of_unique {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α)
    (ha : ∀ b, p b ↔ b = a) : (∑ b, if p b then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single a]
  · rw [if_pos ((ha a).mpr rfl)]
  · intro b _ hb; rw [if_neg (fun h => hb ((ha b).mp h))]
  · simp

include X W in
theorem sel_x : ∃ a, ((CFPos a ∨ CFNeg a) ∧ X.bt .Z (tr a W.x₀ (m0 A))) ∧
    ∀ b, ((CFPos b ∨ CFNeg b) ∧ X.bt .Z (tr b W.x₀ (m0 A))) → b = a := by
  have h := X.hrows .selx (z3 A) (dom_can .selx rfl)
  rw [lhs_selx _ _ _ W.x₀ W.hx₀] at h
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero] at h
  exact exists_unique_of_sum _ h

include X W in
theorem sel_y : ∃ a, ((CFPos a ∨ CFNeg a) ∧ X.bt .Z (tr a a (m0 A))) ∧
    ∀ b, ((CFPos b ∨ CFNeg b) ∧ X.bt .Z (tr b b (m0 A))) → b = a := by
  have h := X.hrows .sely (z3 A) (dom_can .sely rfl)
  rw [lhs_sely] at h
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero] at h
  exact exists_unique_of_sum _ h

include X W in
theorem side_eq {ax ay : A}
    (hx : ∀ b, ((CFPos b ∨ CFNeg b) ∧ X.bt .Z (tr b W.x₀ (m0 A))) ↔ b = ax)
    (hy : ∀ b, ((CFPos b ∨ CFNeg b) ∧ X.bt .Z (tr b b (m0 A))) ↔ b = ay) :
    (CFPos ax ↔ ¬ CFPos ay) := by
  have h := X.hrows .side (z3 A) (dom_can .side rfl)
  rw [lhs_side _ _ _ W.x₀ W.hx₀ (fun a ha e => W.pos_not_query ha ((W.hx₀ a).mpr e))] at h
  simp only [rhs, R1, r1S, rWS, rMS, Formula.realize_top, if_true, Bool.false_eq_true,
    if_false, add_zero] at h
  have e1 : (∑ a, if CFPos a ∧ X.bt .Z (tr a W.x₀ (m0 A)) then 1 else 0) =
      if CFPos ax then 1 else 0 := by
    by_cases hp : CFPos ax
    · rw [if_pos hp]
      exact sum_one_of_unique _ ax fun b => ⟨fun hb => (hx b).mp ⟨Or.inl hb.1, hb.2⟩,
        fun hb => hb ▸ ⟨hp, ((hx ax).mpr rfl).2⟩⟩
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [if_neg]
        intro hb
        have := (hx b).mp ⟨Or.inl hb.1, hb.2⟩
        exact hp (this ▸ hb.1)
  have e2 : (∑ a, if CFPos a ∧ X.bt .Z (tr a a (m0 A)) then 1 else 0) =
      if CFPos ay then 1 else 0 := by
    by_cases hp : CFPos ay
    · rw [if_pos hp]
      exact sum_one_of_unique _ ay fun b => ⟨fun hb => (hy b).mp ⟨Or.inl hb.1, hb.2⟩,
        fun hb => hb ▸ ⟨hp, ((hy ay).mpr rfl).2⟩⟩
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [if_neg]
        intro hb
        have := (hy b).mp ⟨Or.inl hb.1, hb.2⟩
        exact hp (this ▸ hb.1)
  rw [e1, e2] at h
  by_cases h1 : CFPos ax <;> by_cases h2 : CFPos ay <;> simp [h1, h2] at h ⊢

theorem dom_cmp (ρ : RF) (hρ : domS ρ = (pnF 0 ⊓ (pnF 1 ⊓ (oppF 0 1 ⊓ (qF 2 ⊔ eqF 2 0))) :
    LC.Formula (Fin 3))) {a b w : A} (ha : CFPos a ∨ CFNeg a) (hb : CFPos b ∨ CFNeg b)
    (hab : CF.Opp a b) (hw : CFQuery w ∨ w = a) :
    Dom (sys (wfcF k) mN hmN) A ρ (tr a b w) := by
  show (domS ρ).Realize _
  rw [hρ]
  simp only [oppF, Formula.realize_inf, Formula.realize_sup, realize_pnF, realize_poF, realize_neF,
    realize_qF, realize_eqF, tr_0, tr_1, tr_2]
  exact ⟨ha, hb, hab, hw⟩

include X W in
theorem cmp_x {a b : A} (ha : CFPos a ∨ CFNeg a) (hb : CFPos b ∨ CFNeg b) (hab : CF.Opp a b)
    (hZ : X.bt .Z (tr a W.x₀ (m0 A))) :
    X.val .TOT (tr W.x₀ b (m0 A)) + (if CFPos a then 1 else 0) ≤ X.val .TOT (tr W.x₀ a (m0 A)) := by
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  have hne : W.x₀ ≠ a := fun e => by
    rcases ha with ha | ha
    · exact W.pos_not_query ha (e ▸ hq)
    · exact W.neg_not_query ha (e ▸ hq)
  have h1 := X.hrows .cmp1 (tr a b W.x₀) (dom_cmp .cmp1 rfl ha hb hab (Or.inl hq))
  have h2 := X.hrows .cmp2 (tr a b W.x₀) (dom_cmp .cmp2 rfl ha hb hab (Or.inl hq))
  rw [lhs_cmp1_x _ _ _ hq hne] at h1
  rw [lhs_cmp2_x _ _ _ hq hne] at h2
  simp only [rhs, R1, r1S, rWS, if_true, realize_poF, tr_0, tr_1, tr_2, Formula.realize_bot,
    if_false, Nat.sub_zero] at h1 h2
  simp only [hZ, not_true_eq_false, if_false, add_zero] at h2
  have hH := X.lt_T .H2 (tr a b W.x₀)
  simp only [T1] at hH
  have hW := W_ge_two (S := sys (wfcF k) mN hmN) (A := A)
  have : 4 ≤ 2 ^ IPGen.W (sys (wfcF k) mN hmN) A := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW
  split_ifs at h1 ⊢ <;> omega

include X W in
theorem cmp_y {a b : A} (ha : CFPos a ∨ CFNeg a) (hb : CFPos b ∨ CFNeg b) (hab : CF.Opp a b)
    (hZ : X.bt .Z (tr a a (m0 A))) :
    X.val .TOT (tr b b (m0 A)) + (if CFPos a then 1 else 0) ≤ X.val .TOT (tr a a (m0 A)) := by
  have hnq : ¬ CFQuery a := by
    rcases ha with ha | ha
    · exact W.pos_not_query ha
    · exact W.neg_not_query ha
  have h1 := X.hrows .cmp1 (tr a b a) (dom_cmp .cmp1 rfl ha hb hab (Or.inr rfl))
  have h2 := X.hrows .cmp2 (tr a b a) (dom_cmp .cmp2 rfl ha hb hab (Or.inr rfl))
  rw [lhs_cmp1_y _ _ _ rfl hnq] at h1
  rw [lhs_cmp2_y _ _ _ rfl hnq] at h2
  simp only [rhs, R1, r1S, rWS, if_true, realize_poF, tr_0, tr_1, tr_2, Formula.realize_bot,
    if_false, Nat.sub_zero] at h1 h2
  simp only [hZ, not_true_eq_false, if_false, add_zero] at h2
  have hH := X.lt_T .H2 (tr a b a)
  simp only [T1] at hH
  have hW := W_ge_two (S := sys (wfcF k) mN hmN) (A := A)
  have : 4 ≤ 2 ^ IPGen.W (sys (wfcF k) mN hmN) A := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW
  split_ifs at h1 ⊢ <;> omega

/-! ### The assembly -/

include W in
theorem Db_pt {z c : A} (hz : Pt z) (hc : CFCoord c) : Db z c = CFDenBit z c := by
  funext q
  apply propext
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h, -⟩)
    · exact h
    · exact absurd (h ▸ hc) (W.pt_not_coord hz)
  · intro h; exact Or.inl ⟨hc, h⟩

include W in
theorem Nb_pt {z c : A} (hz : Pt z) (hc : CFCoord c) : Nb z c = CFNumBit z c := by
  funext q
  apply propext
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h, -⟩)
    · exact h
    · exact absurd (h ▸ hc) (W.pt_not_coord hz)
  · intro h; exact Or.inl ⟨hc, h⟩

include W in
theorem Db_ell : Db W.x₀ W.x₀ = (CFEllDen (A := A)) := by
  funext q
  apply propext
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
    · exact absurd h (W.query_not_coord hq)
    · exact h
  · intro h; exact Or.inr ⟨hq, rfl, h⟩

include W in
theorem Nb_ell : Nb W.x₀ W.x₀ = (CFEllNum (A := A)) := by
  funext q
  apply propext
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
    · exact absurd h (W.query_not_coord hq)
    · exact h
  · intro h; exact Or.inr ⟨hq, rfl, h⟩

include W in
theorem natD_pos {z c : A} (hz : Pt z) (hc : CFCoord c) : 0 < Spec.natVal (Db z c) := by
  rw [Db_pt W hz hc]
  obtain ⟨b, hb⟩ := W.exists_denBit hz hc
  exact W.natVal_pos hb (W.bitpos_of_denBit hb)

include W in
theorem natD_ell_pos : 0 < Spec.natVal (Db W.x₀ W.x₀) := by
  rw [Db_ell W]
  obtain ⟨b, hb⟩ := W.exists_ellDen
  exact W.natVal_pos hb (W.bitpos_of_ellDen hb)

include X W in
theorem del_pos (hr : 1 ≤ (k + 1) / 2) (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2)
    (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2) : 0 < X.val .DEL (z3 A) := by
  by_contra h0
  have h0' : X.val .DEL (z3 A) = 0 := by omega
  obtain ⟨⟨u, hu⟩⟩ : Nonempty {a : A // CFPos a} :=
    (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨v, hv⟩⟩ : Nonempty {a : A // CFNeg a} :=
    (Nat.card_pos_iff.mp (by omega)).1
  have hE : ∀ z c, Pt z → CFCoord c → X.Ev z c = 0 := by
    intro z c hz hc
    have he : En z c := Or.inl ⟨hz, hc⟩
    have h1 := X.dprod_eq W z c he
    rw [h0'] at h1
    have hG : X.val .V (tr z c (q0 W)) = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with h | h
      · exact absurd h (natD_pos W hz hc).ne'
      · exact h
    have h2 := X.nprod_eq W z c he
    rw [hG, mul_zero] at h2
    simp [Ev, ← h2]
  have hne : u ≠ v := fun e => (W.sorts).pn u hu (e ▸ hv)
  have h1 := X.dist_pos W u v (Or.inl hu) (Or.inr hv) hne
  have h2 := X.tot_pt W u v (Or.inl hu) (Or.inr (Or.inl hv)) hne
  have h3 : (∑ c, if CFCoord c then |X.Ev u c - X.Ev v c| else 0 : ℤ) = 0 :=
    Finset.sum_eq_zero fun c _ => by
      split_ifs with hc
      · rw [hE u c (Or.inl hu) hc, hE v c (Or.inr (Or.inl hv)) hc]; simp
      · rfl
  rw [h3] at h2
  omega

/-- The ℓ₁ distance along the coordinates. -/
theorem dist1_coords (f g : A → ℝ) :
    dist1 (fun c : Coords A => f c.1) (fun c => g c.1) =
      ∑ c : A, if CFCoord c then |f c - g c| else 0 := by
  rw [dist1, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter CFCoord)
    (p := fun c => CFCoord c) (by simp)]

include X W in
theorem entryVal_eq {z c : A} (hz : Pt z) (hc : CFCoord c) (hΔ : 0 < X.val .DEL (z3 A)) :
    (Spec.entryVal z c : ℝ) = (X.Ev z c : ℝ) / X.val .DEL (z3 A) := by
  have he : En z c := Or.inl ⟨hz, hc⟩
  have h1 := X.dprod_eq W z c he
  have h2 := X.nprod_eq W z c he
  rw [Db_pt W hz hc] at h1
  rw [Nb_pt W hz hc] at h2
  have hD := natD_pos W hz hc
  rw [Db_pt W hz hc] at hD
  rw [Spec.entryVal, Spec.ratVal, Ev]
  set D := Spec.natVal (CFDenBit z c)
  set N := Spec.natVal (CFNumBit z c)
  set G := X.val .V (tr z c (q0 W))
  have hΔ' : (X.val .DEL (z3 A) : ℝ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e1 : ((X.val .DEL (z3 A) : ℕ) : ℝ) = D * G := by rw [← h1]; push_cast; ring
  have e2 : ((X.val .E (tr z c (m0 A)) : ℕ) : ℝ) = N * G := by rw [← h2]; push_cast; ring
  have hG : (G : ℝ) ≠ 0 := by
    intro hG; apply hΔ'; rw [e1, hG, mul_zero]
  split_ifs with hs
  · push_cast
    rw [e1, e2]
    field_simp
  · push_cast
    rw [e1, e2]
    field_simp

include X W in
theorem ellVal_eq (hΔ : 0 < X.val .DEL (z3 A)) (hsg : ¬ CFEllSgn A) :
    (Spec.ellVal A : ℝ) = (X.val .E (tr W.x₀ W.x₀ (m0 A)) : ℝ) / X.val .DEL (z3 A) := by
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  have he : En W.x₀ W.x₀ := Or.inr ⟨hq, rfl⟩
  have h1 := X.dprod_eq W _ _ he
  have h2 := X.nprod_eq W _ _ he
  rw [Db_ell W] at h1
  rw [Nb_ell W] at h2
  have hD := natD_ell_pos W
  rw [Db_ell W] at hD
  rw [Spec.ellVal, Spec.ratVal, if_neg hsg]
  set D := Spec.natVal (CFEllDen (A := A))
  set N := Spec.natVal (CFEllNum (A := A))
  set G := X.val .V (tr W.x₀ W.x₀ (q0 W))
  have hΔ' : (X.val .DEL (z3 A) : ℝ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e1 : ((X.val .DEL (z3 A) : ℕ) : ℝ) = D * G := by rw [← h1]; push_cast; ring
  have e2 : ((X.val .E (tr W.x₀ W.x₀ (m0 A)) : ℕ) : ℝ) = N * G := by rw [← h2]; push_cast; ring
  have hG : (G : ℝ) ≠ 0 := by
    intro hG; apply hΔ'; rw [e1, hG, mul_zero]
  push_cast
  rw [e1, e2]
  field_simp

theorem sum_div_coords (F : A → ℝ) (d : ℝ) :
    (∑ c : A, if CFCoord c then F c / d else 0) = (∑ c : A, if CFCoord c then F c else 0) / d := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

include X W in
theorem dist_pt (hΔ : 0 < X.val .DEL (z3 A)) {z u : A} (hz : Pt z) (hu : Pt u) (hne : z ≠ u) :
    dist1 (vecOf z) (vecOf u) = (X.val .TOT (tr z u (m0 A)) : ℝ) / X.val .DEL (z3 A) := by
  have hv : ∀ w, Pt w → vecOf w = fun c : Coords A =>
      (fun a : A => if CFCoord a then (X.Ev w a : ℝ) / X.val .DEL (z3 A) else 0) c.1 := by
    intro w hw
    funext c
    simp only [vecOf, c.2, if_true]
    exact X.entryVal_eq W hw c.2 hΔ
  rw [hv z hz, hv u hu,
    dist1_coords (fun a => if CFCoord a then (X.Ev z a : ℝ) / X.val .DEL (z3 A) else 0)
      (fun a => if CFCoord a then (X.Ev u a : ℝ) / X.val .DEL (z3 A) else 0)]
  have h := X.tot_pt W z u hz hu hne
  have h' : (X.val .TOT (tr z u (m0 A)) : ℝ) =
      ∑ c, if CFCoord c then |(X.Ev z c : ℝ) - X.Ev u c| else 0 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) h
    push_cast at this
    rw [this]
  rw [h', ← sum_div_coords]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true]
    rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hΔ : (0 : ℝ) < X.val .DEL (z3 A))]
  · simp [hc]

/-- The counterfactual point. -/
noncomputable def yv (X : Sol k mN hmN A) : Coords A → ℝ :=
  fun c => (X.Yv c.1 : ℝ) / X.val .DEL (z3 A)

include X W in
theorem dist_y (hΔ : 0 < X.val .DEL (z3 A)) {u : A} (hu : Pt u) :
    dist1 X.yv (vecOf u) = (X.val .TOT (tr u u (m0 A)) : ℝ) / X.val .DEL (z3 A) := by
  have hv : vecOf u = fun c : Coords A =>
      (fun a : A => if CFCoord a then (X.Ev u a : ℝ) / X.val .DEL (z3 A) else 0) c.1 := by
    funext c
    simp only [vecOf, c.2, if_true]
    exact X.entryVal_eq W hu c.2 hΔ
  have hy : X.yv = fun c : Coords A =>
      (fun a : A => if CFCoord a then (X.Yv a : ℝ) / X.val .DEL (z3 A) else 0) c.1 := by
    funext c
    simp [yv, c.2]
  rw [hv, hy,
    dist1_coords (fun a => if CFCoord a then (X.Yv a : ℝ) / X.val .DEL (z3 A) else 0)
      (fun a => if CFCoord a then (X.Ev u a : ℝ) / X.val .DEL (z3 A) else 0)]
  have h := X.tot_y W u hu
  have h' : (X.val .TOT (tr u u (m0 A)) : ℝ) =
      ∑ c, if CFCoord c then |(X.Yv c : ℝ) - X.Ev u c| else 0 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) h
    push_cast at this
    rw [this]
  rw [h', ← sum_div_coords]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true]
    rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hΔ : (0 : ℝ) < X.val .DEL (z3 A))]
  · simp [hc]

theorem dist1_comm' {ι : Type} (u v : ι → ℝ) : dist1 u v = dist1 v u := by
  unfold dist1
  congr 1
  funext i
  exact abs_sub_comm _ _

theorem dist1_self {ι : Type} (u : ι → ℝ) : dist1 u u = 0 := by
  simp [dist1]

include X in
/-- **Soundness.** -/
theorem sound (hk : k + 1 = 2 * ((k + 1) / 2)) :
    (CoreWF A ∧ ShapeWF A) ∧ CFHolds k A := by
  obtain ⟨⟨hc, hs⟩, hp, hn, hsg, ⟨b0, hb0⟩⟩ := (realize_wfcF k (z3 A)).mp X.wfc_of
  obtain ⟨W⟩ := WF.nonempty hc hs
  refine ⟨⟨hc, hs⟩, ?_⟩
  rw [CF.cfHolds_iff_char hk W.sorts hp hn]
  have hr : 1 ≤ (k + 1) / 2 := by omega
  have hΔ := X.del_pos W hr hp hn
  have hΔr : (0 : ℝ) < X.val .DEL (z3 A) := by exact_mod_cast hΔ
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  have hxpt : Pt W.x₀ := Or.inr (Or.inr hq)
  have hpn_ne : ∀ a : A, (CFPos a ∨ CFNeg a) → W.x₀ ≠ a := fun a ha e => by
    rcases ha with ha | ha
    · exact W.pos_not_query ha (e ▸ hq)
    · exact W.neg_not_query ha (e ▸ hq)
  have hpnpt : ∀ a : A, (CFPos a ∨ CFNeg a) → Pt a := fun a ha => by
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
  refine ⟨?_, ?_, W.x₀, hq, ?_⟩
  · -- distinctness
    intro u v hu hv hne heq
    have h1 := X.dist_pos W u v hu hv hne
    have h2 := X.dist_pt W hΔ (hpnpt u hu) (hpnpt v hv) hne
    rw [heq, dist1_self] at h2
    have : (0 : ℝ) < (X.val .TOT (tr u v (m0 A)) : ℝ) / X.val .DEL (z3 A) :=
      div_pos (by exact_mod_cast h1) hΔr
    linarith
  · -- `ℓ > 0`
    rw [Spec.ellVal, Spec.ratVal, if_neg hsg, one_mul]
    have hN := W.natVal_pos hb0 (W.bitpos_of_ellNum hb0)
    have hD := natD_ell_pos W
    rw [Db_ell W] at hD
    positivity
  · obtain ⟨ax, hax, hax'⟩ := X.sel_x W
    obtain ⟨ay, hay, hay'⟩ := X.sel_y W
    have hside := X.side_eq W (fun b => ⟨hax' b, fun e => e ▸ hax⟩)
      (fun b => ⟨hay' b, fun e => e ▸ hay⟩)
    refine ⟨ax, ay, hax.1, hay.1, ?_, X.yv, ?_, ?_, ?_⟩
    · rw [hside]
      rcases hay.1 with h | h
      · exact ⟨fun h' => absurd h h', fun h' => absurd h' ((W.sorts).pn ay h)⟩
      · exact ⟨fun _ => h, fun _ h' => (W.sorts).pn ay h' h⟩
    · -- the radius
      rw [dist1_comm', X.dist_y W hΔ hxpt, X.ellVal_eq W hΔ hsg]
      have := X.cost_le W
      gcongr
    · -- `x` and its farthest point
      intro b hb
      have hbpn : CFPos b ∨ CFNeg b := by
        rcases hb with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl h
      have hle := X.cmp_x W hax.1 hbpn hb hax.2
      rw [X.dist_pt W hΔ hxpt (hpnpt b hbpn) (hpn_ne b hbpn),
        X.dist_pt W hΔ hxpt (hpnpt ax hax.1) (hpn_ne ax hax.1)]
      split_ifs with hpa
      · rw [if_pos hpa] at hle
        have : (X.val .TOT (tr W.x₀ b (m0 A)) : ℝ) < X.val .TOT (tr W.x₀ ax (m0 A)) := by
          exact_mod_cast (show X.val .TOT (tr W.x₀ b (m0 A)) < X.val .TOT (tr W.x₀ ax (m0 A)) by
            omega)
        exact div_lt_div_of_pos_right this hΔr
      · rw [if_neg hpa] at hle
        have : (X.val .TOT (tr W.x₀ b (m0 A)) : ℝ) ≤ X.val .TOT (tr W.x₀ ax (m0 A)) := by
          exact_mod_cast (show X.val .TOT (tr W.x₀ b (m0 A)) ≤ X.val .TOT (tr W.x₀ ax (m0 A)) by
            omega)
        exact div_le_div_of_nonneg_right this hΔr.le
    · -- `y` and its farthest point
      intro b hb
      have hbpn : CFPos b ∨ CFNeg b := by
        rcases hb with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl h
      have hle := X.cmp_y W hay.1 hbpn hb hay.2
      rw [X.dist_y W hΔ (hpnpt b hbpn), X.dist_y W hΔ (hpnpt ay hay.1)]
      split_ifs with hpa
      · rw [if_pos hpa] at hle
        have : (X.val .TOT (tr b b (m0 A)) : ℝ) < X.val .TOT (tr ay ay (m0 A)) := by
          exact_mod_cast (show X.val .TOT (tr b b (m0 A)) < X.val .TOT (tr ay ay (m0 A)) by omega)
        exact div_lt_div_of_pos_right this hΔr
      · rw [if_neg hpa] at hle
        have : (X.val .TOT (tr b b (m0 A)) : ℝ) ≤ X.val .TOT (tr ay ay (m0 A)) := by
          exact_mod_cast (show X.val .TOT (tr b b (m0 A)) ≤ X.val .TOT (tr ay ay (m0 A)) by omega)
        exact div_le_div_of_nonneg_right this hΔr.le

end Sol

end CF.Snd
