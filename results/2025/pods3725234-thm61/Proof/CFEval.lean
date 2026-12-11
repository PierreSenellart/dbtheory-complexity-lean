import Proof.CFSys

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Evaluating the rows of the system

Each row of `sys`, evaluated on numbers `val` and bits `bt`, in closed form.
-/

namespace CF.Sys

open FirstOrder Language Structure DescriptiveComplexity IPGen
open Classical

attribute [local instance] ftA

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A]

/-! ### Realization of the builders -/

section Realize

variable {α : Type} {v : α → A}

theorem realize_u1 (R : LC.Relations 1) (x : α) : (u1 R x).Realize v ↔ RelMap R ![v x] := by
  rw [u1, Formula.realize_rel₁]; rfl
theorem realize_u2 (R : LC.Relations 2) (x y : α) :
    (u2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  rw [u2, Formula.realize_rel₂]; rfl
theorem realize_u3 (R : LC.Relations 3) (x y z : α) :
    (u3 R x y z).Realize v ↔ RelMap R ![v x, v y, v z] := by
  simp only [u3, Formula.realize_rel]
  congr! 1
  funext i
  fin_cases i <;> rfl

@[simp] theorem realize_poF (x : α) : (poF x).Realize v ↔ Spec.CFPos (v x) := realize_u1 _ _
@[simp] theorem realize_neF (x : α) : (neF x).Realize v ↔ Spec.CFNeg (v x) := realize_u1 _ _
@[simp] theorem realize_qF (x : α) : (qF x).Realize v ↔ Spec.CFQuery (v x) := realize_u1 _ _
@[simp] theorem realize_coF (x : α) : (coF x).Realize v ↔ Spec.CFCoord (v x) := realize_u1 _ _
@[simp] theorem realize_bpF (x : α) : (bpF x).Realize v ↔ Spec.CFBitpos (v x) := realize_u1 _ _
@[simp] theorem realize_lecF (x y : α) : (lecF x y).Realize v ↔ Spec.CFLe (v x) (v y) :=
  realize_u2 _ _ _
@[simp] theorem realize_sgF (x y : α) : (sgF x y).Realize v ↔ Spec.CFSgn (v x) (v y) :=
  realize_u2 _ _ _
@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]
@[simp] theorem realize_mnF (x : α) : (mnF x).Realize v ↔ ∀ a, v x ≤ a := by
  simp [mnF]
@[simp] theorem realize_ptF (x : α) : (ptF x).Realize v ↔
    Spec.CFPos (v x) ∨ Spec.CFNeg (v x) ∨ Spec.CFQuery (v x) := by
  simp only [ptF, Formula.realize_sup, realize_u1]; exact Iff.rfl
@[simp] theorem realize_pnF (x : α) : (pnF x).Realize v ↔
    Spec.CFPos (v x) ∨ Spec.CFNeg (v x) := by
  simp only [pnF, Formula.realize_sup, realize_u1]; exact Iff.rfl
@[simp] theorem realize_nbF (u c q : α) : (nbF u c q).Realize v ↔
    (Spec.CFCoord (v c) ∧ Spec.CFNumBit (v u) (v c) (v q)) ∨
      (Spec.CFQuery (v u) ∧ v c = v u ∧ Spec.CFEllNum (v q)) := by
  simp only [nbF, Formula.realize_sup, Formula.realize_inf, realize_u3, realize_u1, realize_eqF]
  exact Iff.rfl
@[simp] theorem realize_dbF (u c q : α) : (dbF u c q).Realize v ↔
    (Spec.CFCoord (v c) ∧ Spec.CFDenBit (v u) (v c) (v q)) ∨
      (Spec.CFQuery (v u) ∧ v c = v u ∧ Spec.CFEllDen (v q)) := by
  simp only [dbF, Formula.realize_sup, Formula.realize_inf, realize_u3, realize_u1, realize_eqF]
  exact Iff.rfl
@[simp] theorem realize_entF (u c : α) : (entF u c).Realize v ↔
    ((Spec.CFPos (v u) ∨ Spec.CFNeg (v u) ∨ Spec.CFQuery (v u)) ∧ Spec.CFCoord (v c)) ∨
      (Spec.CFQuery (v u) ∧ v c = v u) := by
  simp only [entF, Formula.realize_sup, Formula.realize_inf, realize_ptF, realize_u1, realize_eqF]
  exact Iff.rfl

/-- `q'` is the bit position right above `q`. -/
def SuccP (q q' : A) : Prop :=
  Spec.CFBitpos q ∧ Spec.CFBitpos q' ∧ Spec.CFLe q q' ∧ q ≠ q' ∧
    ∀ r, Spec.CFBitpos r → Spec.CFLe q r → Spec.CFLe r q' → r = q ∨ r = q'

@[simp] theorem realize_succPF (q q' : α) : (succPF q q').Realize v ↔ SuccP (v q) (v q') := by
  simp only [succPF, SuccP, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_not, realize_bpF, realize_lecF, realize_eqF,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  exact Iff.rfl

end Realize

/-! ### Sums over indices -/

section Sums

variable [Finite A] [Nonempty A]

theorem idx_ext {idx ι : Fin 3 → A} : idx = ι ↔ idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext k; fin_cases k <;> assumption

/-- The index `(a, b, c)`. -/
def tr (a b c : A) : Fin 3 → A := ![a, b, c]

@[simp] theorem tr_0 (a b c : A) : tr a b c 0 = a := rfl
@[simp] theorem tr_1 (a b c : A) : tr a b c 1 = b := rfl
@[simp] theorem tr_2 (a b c : A) : tr a b c 2 = c := rfl

/-- Sums over indices, as triple sums. -/
theorem sum_idx (F : (Fin 3 → A) → ℕ) : ∑ idx, F idx = ∑ a, ∑ b, ∑ c, F (tr a b c) := by
  let e : (Fin 3 → A) ≃ A × A × A :=
    { toFun := fun idx => (idx 0, idx 1, idx 2)
      invFun := fun p => tr p.1 p.2.1 p.2.2
      left_inv := fun idx => by funext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_same (ι : Fin 3 → A) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] (hC : ∀ idx, C idx ↔ idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2) :
    ∑ idx, (if C idx then F idx else 0) = F ι := by
  have : ∀ idx, C idx ↔ idx = ι := fun idx => (hC idx).trans idx_ext.symm
  rw [Finset.sum_eq_single ι]
  · rw [if_pos ((this ι).mpr rfl)]
  · intro b _ hb; rw [if_neg (fun h => hb ((this b).mp h))]
  · simp

theorem sum_atP (P : Prop) (a b : A) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] [Decidable P]
    (hC : ∀ idx, C idx ↔ P ∧ idx 0 = a ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c)) :
    ∑ idx, (if C idx then F idx else 0) = if P then F (tr a b (m0 A)) else 0 := by
  have h' : ∀ idx, C idx ↔ P ∧ idx = tr a b (m0 A) := by
    intro idx
    rw [hC, idx_ext]
    simp only [tr_0, tr_1, tr_2]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      ⟨eq_m0, fun h c => h ▸ m0_le c⟩))
  by_cases hP : P
  · rw [if_pos hP, Finset.sum_eq_single (tr a b (m0 A))]
    · rw [if_pos ((h' _).mpr ⟨hP, rfl⟩)]
    · intro x _ hx; rw [if_neg (fun h => hx ((h' x).mp h).2)]
    · simp
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun x _ => by rw [if_neg (fun h => hP ((h' x).mp h).1)]

theorem sum_at (a b : A) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] (hC : ∀ idx, C idx ↔ idx 0 = a ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c)) :
    ∑ idx, (if C idx then F idx else 0) = F (tr a b (m0 A)) := by
  rw [sum_atP True a b F (fun idx => (hC idx).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)]
  simp

theorem sum_ab (a b : A) (P : A → Prop) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] [DecidablePred P] (hC : ∀ idx, C idx ↔ idx 0 = a ∧ idx 1 = b ∧ P (idx 2)) :
    ∑ idx, (if C idx then F idx else 0) = ∑ c, if P c then F (tr a b c) else 0 := by
  rw [sum_idx]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : P c
    · rw [if_pos ((hC _).mpr ⟨rfl, rfl, h⟩), if_pos h]
    · rw [if_neg (fun h' => h ((hC _).mp h').2.2), if_neg h]
  · intro b' _ hb
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h' => hb ((hC _).mp h').2.1)]
  · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c _ => by
      rw [if_neg (fun h' => ha ((hC _).mp h').1)]
  · simp

theorem sum_can (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop} [DecidablePred C]
    (hC : ∀ idx, C idx ↔ (∀ a, idx 0 ≤ a) ∧ (∀ a, idx 1 ≤ a) ∧ ∀ a, idx 2 ≤ a) :
    ∑ idx, (if C idx then F idx else 0) = F (z3 A) := by
  have : ∀ idx, C idx ↔ idx = z3 A := by
    intro idx
    rw [hC, idx_ext]
    simp only [z3]
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨eq_m0 h0, eq_m0 h1, eq_m0 h2⟩,
      fun ⟨h0, h1, h2⟩ => ⟨h0 ▸ m0_le, h1 ▸ m0_le, h2 ▸ m0_le⟩⟩
  rw [Finset.sum_eq_single (z3 A)]
  · rw [if_pos ((this _).mpr rfl)]
  · intro x _ hx; rw [if_neg (fun h => hx ((this x).mp h))]
  · simp

theorem sum_a00 (P : Prop) (a : A) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] [Decidable P]
    (hC : ∀ idx, C idx ↔ P ∧ idx 0 = a ∧ (∀ c, idx 1 ≤ c) ∧ (∀ c, idx 2 ≤ c)) :
    ∑ idx, (if C idx then F idx else 0) = if P then F (tr a (m0 A) (m0 A)) else 0 := by
  have h' : ∀ idx, C idx ↔ P ∧ idx = tr a (m0 A) (m0 A) := by
    intro idx
    rw [hC, idx_ext]
    simp only [tr_0, tr_1, tr_2]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ⟨eq_m0, fun h c => h ▸ m0_le c⟩
      ⟨eq_m0, fun h c => h ▸ m0_le c⟩))
  by_cases hP : P
  · rw [if_pos hP, Finset.sum_eq_single (tr a (m0 A) (m0 A))]
    · rw [if_pos ((h' _).mpr ⟨hP, rfl⟩)]
    · intro x _ hx; rw [if_neg (fun h => hx ((h' x).mp h).2)]
    · simp
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun x _ => by rw [if_neg (fun h => hP ((h' x).mp h).1)]

theorem sum_or_at (P Q : Prop) (a a' b : A) (hPQ : ¬ (P ∧ Q ∧ a = a')) (F : (Fin 3 → A) → ℕ)
    {C : (Fin 3 → A) → Prop} [DecidablePred C] [Decidable P] [Decidable Q]
    (hC : ∀ idx, C idx ↔ (P ∧ idx 0 = a ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c)) ∨
        (Q ∧ idx 0 = a' ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c))) :
    ∑ idx, (if C idx then F idx else 0) =
      (if P then F (tr a b (m0 A)) else 0) + (if Q then F (tr a' b (m0 A)) else 0) := by
  rw [← sum_atP P a b F (C := fun idx => P ∧ idx 0 = a ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c))
    (fun _ => Iff.rfl), ← sum_atP Q a' b F (C := fun idx => Q ∧ idx 0 = a' ∧ idx 1 = b ∧
    (∀ c, idx 2 ≤ c)) (fun _ => Iff.rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases h1 : P ∧ idx 0 = a ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c) <;>
    by_cases h2 : Q ∧ idx 0 = a' ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c)
  · exact absurd ⟨h1.1, h2.1, h1.2.1.symm.trans h2.2.1⟩ hPQ
  · rw [if_pos ((hC idx).mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
  · rw [if_pos ((hC idx).mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
  · rw [if_neg (fun h => ((hC idx).mp h).elim h1 h2), if_neg h1, if_neg h2]

theorem sum_sameQ (ι : Fin 3 → A) (F : (Fin 3 → A) → ℕ) (Q : (Fin 3 → A) → Prop)
    {C : (Fin 3 → A) → Prop} [DecidablePred C] [Decidable (Q ι)]
    (hC : ∀ idx, C idx ↔ (idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2) ∧ Q idx) :
    ∑ idx, (if C idx then F idx else 0) = if Q ι then F ι else 0 := by
  have : ∀ idx, C idx ↔ idx = ι ∧ Q idx := fun idx => (hC idx).trans (by rw [idx_ext])
  rw [Finset.sum_eq_single ι]
  · by_cases hq : Q ι
    · rw [if_pos ((this ι).mpr ⟨rfl, hq⟩), if_pos hq]
    · rw [if_neg (fun h => hq ((this ι).mp h).2), if_neg hq]
  · intro b _ hb; rw [if_neg (fun h => hb ((this b).mp h).1)]
  · simp

theorem sum_atQ (a b : A) (F : (Fin 3 → A) → ℕ) (Q : (Fin 3 → A) → Prop)
    {C : (Fin 3 → A) → Prop} [DecidablePred C] [Decidable (Q (tr a b (m0 A)))]
    (hC : ∀ idx, C idx ↔ (idx 0 = a ∧ idx 1 = b ∧ ∀ c, idx 2 ≤ c) ∧ Q idx) :
    ∑ idx, (if C idx then F idx else 0) =
      if Q (tr a b (m0 A)) then F (tr a b (m0 A)) else 0 := by
  have : ∀ idx, C idx ↔ idx = tr a b (m0 A) ∧ Q idx := by
    intro idx
    rw [hC, idx_ext]
    simp only [tr_0, tr_1, tr_2]
    exact and_congr (and_congr Iff.rfl (and_congr Iff.rfl ⟨eq_m0, fun h c => h ▸ m0_le c⟩)) Iff.rfl
  rw [Finset.sum_eq_single (tr a b (m0 A))]
  · by_cases hq : Q (tr a b (m0 A))
    · rw [if_pos ((this _).mpr ⟨rfl, hq⟩), if_pos hq]
    · rw [if_neg (fun h => hq ((this _).mp h).2), if_neg hq]
  · intro x _ hx; rw [if_neg (fun h => hx ((this x).mp h).1)]
  · simp

theorem sum_diag (b : A) (P : A → Prop) (F : (Fin 3 → A) → ℕ) {C : (Fin 3 → A) → Prop}
    [DecidablePred C] [DecidablePred P] (hC : ∀ idx, C idx ↔ idx 0 = idx 2 ∧ idx 1 = b ∧ P (idx 2)) :
    ∑ idx, (if C idx then F idx else 0) = ∑ c, if P c then F (tr c b c) else 0 := by
  rw [sum_idx]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · by_cases h : P a
      · rw [if_pos ((hC _).mpr ⟨rfl, rfl, h⟩), if_pos h]
      · rw [if_neg (fun h' => h ((hC _).mp h').2.2), if_neg h]
    · intro c _ hc; rw [if_neg (fun h' => hc ((hC _).mp h').1.symm)]
    · simp
  · intro b' _ hb
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h' => hb ((hC _).mp h').2.1)]
  · simp

theorem sum_xb (b : A) (P Q : (Fin 3 → A) → Prop) (F : (Fin 3 → A) → ℕ)
    {C : (Fin 3 → A) → Prop} [DecidablePred C] [DecidablePred P]
    (hC : ∀ idx, C idx ↔ P idx ∧ idx 1 = b ∧ (∀ c, idx 2 ≤ c)) :
    ∑ idx, (if C idx then F idx else 0) =
      ∑ a, if P (tr a b (m0 A)) then F (tr a b (m0 A)) else 0 := by
  rw [sum_idx]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b, Finset.sum_eq_single (m0 A)]
  · by_cases h : P (tr a b (m0 A))
    · rw [if_pos ((hC _).mpr ⟨h, rfl, m0_le⟩), if_pos h]
    · rw [if_neg (fun h' => h ((hC _).mp h').1), if_neg h]
  · intro c _ hc; rw [if_neg (fun h' => hc (eq_m0 ((hC _).mp h').2.2))]
  · simp
  · intro b' _ hb
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h' => hb ((hC _).mp h').2.1)]
  · simp

theorem sum_aa (P : (Fin 3 → A) → Prop) (F : (Fin 3 → A) → ℕ)
    {C : (Fin 3 → A) → Prop} [DecidablePred C] [DecidablePred P]
    (hC : ∀ idx, C idx ↔ P idx ∧ idx 1 = idx 0 ∧ (∀ c, idx 2 ≤ c)) :
    ∑ idx, (if C idx then F idx else 0) =
      ∑ a, if P (tr a a (m0 A)) then F (tr a a (m0 A)) else 0 := by
  rw [sum_idx]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single (m0 A)]
  · by_cases h : P (tr a a (m0 A))
    · rw [if_pos ((hC _).mpr ⟨h, rfl, m0_le⟩), if_pos h]
    · rw [if_neg (fun h' => h ((hC _).mp h').1), if_neg h]
  · intro c _ hc; rw [if_neg (fun h' => hc (eq_m0 ((hC _).mp h').2.2))]
  · simp
  · intro b' _ hb
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h' => hb ((hC _).mp h').2.1)]
  · simp

end Sums

end CF.Sys

namespace CF.Sys

open FirstOrder Language Structure DescriptiveComplexity IPGen
open Classical

attribute [local instance] ftA

section Rows

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable {wfc : LC.Formula (Fin 3)} {mN : ℕ} {hmN : 2 ≤ mN}
variable (val : NF → (Fin 3 → A) → ℕ) (bt : BF → (Fin 3 → A) → Prop)

@[simp] theorem pr2_I (ι idx : Fin 3 → A) (k : Fin 3) : pr2 ι idx (I k) = ι k := rfl
@[simp] theorem pr2_J (ι idx : Fin 3 → A) (k : Fin 3) : pr2 ι idx (J k) = idx k := rfl

theorem sum_nf (g : NF → ℕ) : ∑ f, g f = g .DEL + g .V + g .V2 + g .E + g .YP + g .YM + g .PP +
    g .QQ + g .H + g .SP + g .SQ + g .TOT + g .CS + g .DSS + g .SC + g .H2 := by
  simp [Finset.univ, Fintype.elems]; ring

theorem sum_bf (g : BF → ℕ) : ∑ f, g f = g .s + g .Z := by
  simp [Finset.univ, Fintype.elems]

theorem realize_sameF (ι idx : Fin 3 → A) :
    (sameF : LC.Formula (Fin 2 × Fin 3)).Realize (pr2 ι idx) ↔
      idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2 := by
  simp [sameF]

/-- The simp set unfolding a row. -/
theorem lhs_dup (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .dup ι =
      val .V ι + (2 ^ W (sys wfc mN hmN) A - 1 - val .V2 ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS, realize_sameF,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add]
  rw [sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl)]

/-- The common simp set for unfolding a row (as a tactic macro would be overkill). -/
theorem lhs_wf (ι : Fin 3 → A) : lhs (sys wfc mN hmN) A val bt .wf ι = 0 := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add]

theorem lhs_chain (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .chain ι =
      val .V ι + val .V2 ι + ∑ q, if SuccP (ι 2) q then
        2 ^ W (sys wfc mN hmN) A - 1 - val .V (tr (ι 0) (ι 1) q) else 0 := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS, realize_sameF,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_eqF, realize_succPF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl),
    sum_ab (ι 0) (ι 1) (SuccP (ι 2)) _ (fun _ => Iff.rfl)]
  ring

theorem realize_atF (a b : Fin 2 × Fin 3) (v : Fin 2 × Fin 3 → A) :
    (atF a b).Realize v ↔ v (J 0) = v a ∧ v (J 1) = v b ∧ ∀ c, v (J 2) ≤ c := by
  simp [atF]

theorem realize_canF (v : Fin 2 × Fin 3 → A) :
    canF.Realize v ↔ (∀ c, v (J 0) ≤ c) ∧ (∀ c, v (J 1) ≤ c) ∧ ∀ c, v (J 2) ≤ c := by
  simp [canF]

/-- The simp set of the rows. -/
theorem lhs_dprod (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .dprod ι =
      (∑ q, if (Spec.CFCoord (ι 1) ∧ Spec.CFDenBit (ι 0) (ι 1) q) ∨
          (Spec.CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ Spec.CFEllDen q) then val .V (tr (ι 0) (ι 1) q) else 0) +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .DEL (z3 A)) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_eqF, realize_dbF, realize_canF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_ab (ι 0) (ι 1) (fun q => (Spec.CFCoord (ι 1) ∧ Spec.CFDenBit (ι 0) (ι 1) q) ∨
      (Spec.CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ Spec.CFEllDen q)) _ (fun _ => Iff.rfl),
    sum_can _ (fun _ => Iff.rfl)]
  ring

theorem lhs_nprod (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .nprod ι =
      (∑ q, if (Spec.CFCoord (ι 1) ∧ Spec.CFNumBit (ι 0) (ι 1) q) ∨
          (Spec.CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ Spec.CFEllNum q) then val .V (tr (ι 0) (ι 1) q) else 0) +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .E (tr (ι 0) (ι 1) (m0 A))) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_eqF, realize_nbF, realize_atF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_ab (ι 0) (ι 1) (fun q => (Spec.CFCoord (ι 1) ∧ Spec.CFNumBit (ι 0) (ι 1) q) ∨
      (Spec.CFQuery (ι 0) ∧ ι 1 = ι 0 ∧ Spec.CFEllNum q)) _ (fun _ => Iff.rfl),
    sum_at _ _ _ (fun _ => Iff.rfl)]

/-- The simp set unfolding the rows. -/
theorem lhs_abs1 (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .abs1 ι =
      (if (Spec.CFPos (ι 0) ∨ Spec.CFNeg (ι 0) ∨ Spec.CFQuery (ι 0)) ∧ Spec.CFSgn (ι 0) (ι 2)
        then val .E (tr (ι 0) (ι 2) (m0 A)) else 0) +
      (if ¬ Spec.CFSgn (ι 1) (ι 2) then val .E (tr (ι 1) (ι 2) (m0 A)) else 0) +
      (if ι 0 = ι 2 then val .YM (tr (ι 2) (m0 A) (m0 A)) else 0) + val .PP ι +
      (2 ^ W (sys wfc mN hmN) A - 1 - val .H ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, realize_eqF, realize_ptF,
    realize_sgF, realize_atF, realize_mnF, realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  have hPQ : ¬ (((Spec.CFPos (ι 0) ∨ Spec.CFNeg (ι 0) ∨ Spec.CFQuery (ι 0)) ∧
      Spec.CFSgn (ι 0) (ι 2)) ∧ ¬ Spec.CFSgn (ι 1) (ι 2) ∧ ι 0 = ι 1) := by
    rintro ⟨⟨-, h1⟩, h2, h3⟩; rw [h3] at h1; exact h2 h1
  rw [sum_or_at _ _ (ι 0) (ι 1) (ι 2) hPQ _ (fun idx => by tauto),
    sum_a00 (ι 0 = ι 2) (ι 2) _ (fun idx => by tauto), sum_same ι _ (fun _ => Iff.rfl),
    sum_same ι _ (fun _ => Iff.rfl)]

theorem lhs_abs2 (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .abs2 ι =
      (if (Spec.CFPos (ι 0) ∨ Spec.CFNeg (ι 0) ∨ Spec.CFQuery (ι 0)) ∧ ¬ Spec.CFSgn (ι 0) (ι 2)
        then val .E (tr (ι 0) (ι 2) (m0 A)) else 0) +
      (if Spec.CFSgn (ι 1) (ι 2) then val .E (tr (ι 1) (ι 2) (m0 A)) else 0) +
      (if ι 0 = ι 2 then val .YP (tr (ι 2) (m0 A) (m0 A)) else 0) + val .QQ ι +
      (2 ^ W (sys wfc mN hmN) A - 1 - val .H ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, realize_eqF, realize_ptF,
    realize_sgF, realize_atF, realize_mnF, realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  have hPQ : ¬ (((Spec.CFPos (ι 0) ∨ Spec.CFNeg (ι 0) ∨ Spec.CFQuery (ι 0)) ∧
      ¬ Spec.CFSgn (ι 0) (ι 2)) ∧ Spec.CFSgn (ι 1) (ι 2) ∧ ι 0 = ι 1) := by
    rintro ⟨⟨-, h1⟩, h2, h3⟩; rw [h3] at h1; exact h1 h2
  rw [sum_or_at _ _ (ι 0) (ι 1) (ι 2) hPQ _ (fun idx => by tauto),
    sum_a00 (ι 0 = ι 2) (ι 2) _ (fun idx => by tauto), sum_same ι _ (fun _ => Iff.rfl),
    sum_same ι _ (fun _ => Iff.rfl)]

theorem lhs_bndP (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .bndP ι =
      val .PP ι + val .SP ι + (if ¬ bt .s ι then Mv (sys wfc mN hmN) A else 0) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl),
    sum_sameQ ι _ (fun idx => ¬ bt .s idx) (fun _ => Iff.rfl)]

theorem lhs_bndQ (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .bndQ ι =
      val .QQ ι + val .SQ ι + (if bt .s ι then Mv (sys wfc mN hmN) A else 0) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl),
    sum_sameQ ι _ (fun idx => bt .s idx) (fun _ => Iff.rfl)]

theorem realize_totIncF (ι idx : Fin 3 → A) :
    totIncF.Realize (pr2 ι idx) ↔ idx 1 = ι 1 ∧ Spec.CFCoord (idx 2) ∧
      ((¬ ι 0 = ι 1 ∧ idx 0 = ι 0) ∨ (ι 0 = ι 1 ∧ idx 0 = idx 2)) := by
  simp [totIncF]

theorem lhs_tot_pt (ι : Fin 3 → A) (h : ι 0 ≠ ι 1) :
    lhs (sys wfc mN hmN) A val bt .tot ι =
      (∑ c, if Spec.CFCoord c then val .PP (tr (ι 0) (ι 1) c) else 0) +
      (∑ c, if Spec.CFCoord c then val .QQ (tr (ι 0) (ι 1) c) else 0) +
      (2 ^ W (sys wfc mN hmN) A - 1 - val .TOT (tr (ι 0) (ι 1) (m0 A))) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    realize_totIncF, realize_atF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_ab (ι 0) (ι 1) Spec.CFCoord _ (fun idx => by tauto),
    sum_ab (ι 0) (ι 1) Spec.CFCoord _ (fun idx => by tauto), sum_at _ _ _ (fun _ => Iff.rfl)]

theorem lhs_tot_y (ι : Fin 3 → A) (h : ι 0 = ι 1) :
    lhs (sys wfc mN hmN) A val bt .tot ι =
      (∑ c, if Spec.CFCoord c then val .PP (tr c (ι 1) c) else 0) +
      (∑ c, if Spec.CFCoord c then val .QQ (tr c (ι 1) c) else 0) +
      (2 ^ W (sys wfc mN hmN) A - 1 - val .TOT (tr (ι 0) (ι 1) (m0 A))) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    realize_totIncF, realize_atF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_diag (ι 1) Spec.CFCoord _ (fun idx => by tauto),
    sum_diag (ι 1) Spec.CFCoord _ (fun idx => by tauto), sum_at _ _ _ (fun _ => Iff.rfl)]

theorem lhs_cost (ι : Fin 3 → A) (x₀ : A) (hq : ∀ a, Spec.CFQuery a ↔ a = x₀) :
    lhs (sys wfc mN hmN) A val bt .cost ι =
      val .TOT (tr x₀ x₀ (m0 A)) + val .CS (z3 A) +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .E (tr x₀ x₀ (m0 A))) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_qF, realize_eqF, realize_mnF, realize_canF, pr2_I, pr2_J,
    Finset.sum_add_distrib]
  have hC : ∀ idx : Fin 3 → A, (Spec.CFQuery (idx 0) ∧ idx 1 = idx 0 ∧ ∀ a, idx 2 ≤ a) ↔
      idx 0 = x₀ ∧ idx 1 = x₀ ∧ ∀ a, idx 2 ≤ a := by
    intro idx
    rw [hq]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1.trans h0, h2⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1.trans h0.symm, h2⟩
  rw [sum_at x₀ x₀ _ hC, sum_can _ (fun _ => Iff.rfl), sum_at x₀ x₀ _ hC]
  ring

theorem lhs_dist (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .dist ι =
      val .DSS ι + (2 ^ W (sys wfc mN hmN) A - 1 - val .TOT (tr (ι 0) (ι 1) (m0 A))) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    realize_sameF, realize_atF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_same ι _ (fun _ => Iff.rfl), sum_at _ _ _ (fun _ => Iff.rfl)]
  ring

theorem lhs_selx (ι : Fin 3 → A) (x₀ : A) (hq : ∀ a, Spec.CFQuery a ↔ a = x₀) :
    lhs (sys wfc mN hmN) A val bt .selx ι =
      ∑ a, if (Spec.CFPos a ∨ Spec.CFNeg a) ∧ bt .Z (tr a x₀ (m0 A)) then 1 else 0 := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_pnF, realize_qF, realize_mnF, pr2_I, pr2_J,
    Finset.sum_add_distrib]
  rw [sum_xb x₀ (fun idx => (Spec.CFPos (idx 0) ∨ Spec.CFNeg (idx 0)) ∧ bt .Z idx) (fun _ => True)
    (fun _ => 1) (fun idx => by rw [hq]; tauto)]
  rfl

theorem lhs_sely (ι : Fin 3 → A) :
    lhs (sys wfc mN hmN) A val bt .sely ι =
      ∑ a, if (Spec.CFPos a ∨ Spec.CFNeg a) ∧ bt .Z (tr a a (m0 A)) then 1 else 0 := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, realize_pnF, realize_eqF, realize_mnF, pr2_I, pr2_J,
    Finset.sum_add_distrib]
  rw [sum_aa (fun idx => (Spec.CFPos (idx 0) ∨ Spec.CFNeg (idx 0)) ∧ bt .Z idx)
    (fun _ => 1) (fun idx => by tauto)]
  rfl

theorem sum_or_split (F : (Fin 3 → A) → ℕ) {C C1 C2 : (Fin 3 → A) → Prop} [DecidablePred C]
    [DecidablePred C1] [DecidablePred C2] (hC : ∀ idx, C idx ↔ C1 idx ∨ C2 idx)
    (hex : ∀ idx, ¬ (C1 idx ∧ C2 idx)) :
    ∑ idx, (if C idx then F idx else 0) =
      (∑ idx, if C1 idx then F idx else 0) + ∑ idx, if C2 idx then F idx else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases h1 : C1 idx <;> by_cases h2 : C2 idx
  · exact absurd ⟨h1, h2⟩ (hex idx)
  · rw [if_pos ((hC idx).mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
  · rw [if_pos ((hC idx).mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
  · rw [if_neg (fun h => ((hC idx).mp h).elim h1 h2), if_neg h1, if_neg h2]

theorem lhs_side (ι : Fin 3 → A) (x₀ : A) (hq : ∀ a, Spec.CFQuery a ↔ a = x₀)
    (hpx : ∀ a, Spec.CFPos a → a ≠ x₀) :
    lhs (sys wfc mN hmN) A val bt .side ι =
      (∑ a, if Spec.CFPos a ∧ bt .Z (tr a x₀ (m0 A)) then 1 else 0) +
        ∑ a, if Spec.CFPos a ∧ bt .Z (tr a a (m0 A)) then 1 else 0 := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, realize_poF, realize_qF, realize_eqF, realize_mnF,
    pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_or_split (fun _ => 1)
    (C1 := fun idx => (Spec.CFPos (idx 0) ∧ bt .Z idx) ∧ idx 1 = x₀ ∧ ∀ a, idx 2 ≤ a)
    (C2 := fun idx => (Spec.CFPos (idx 0) ∧ bt .Z idx) ∧ idx 1 = idx 0 ∧ ∀ a, idx 2 ≤ a)
    (fun idx => by rw [hq]; tauto) (fun idx h => hpx _ h.1.1.1 (h.2.2.1.symm.trans h.1.2.1)),
    sum_xb x₀ (fun idx => Spec.CFPos (idx 0) ∧ bt .Z idx) (fun _ => True) (fun _ => 1)
      (fun _ => Iff.rfl),
    sum_aa (fun idx => Spec.CFPos (idx 0) ∧ bt .Z idx) (fun _ => 1) (fun _ => Iff.rfl)]
  rfl

theorem lhs_cmp1_x (ι : Fin 3 → A) (hx : Spec.CFQuery (ι 2)) (hne : ι 2 ≠ ι 0) :
    lhs (sys wfc mN hmN) A val bt .cmp1 ι =
      val .TOT (tr (ι 2) (ι 1) (m0 A)) + val .SC ι +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .H2 ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, realize_qF, realize_eqF, realize_mnF,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_at (ι 2) (ι 1) _ (fun idx => by
      constructor
      · rintro ⟨h1, h2, ⟨-, h3⟩ | ⟨h4, -⟩⟩
        · exact ⟨h3, h1, h2⟩
        · exact absurd h4 hne
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, Or.inl ⟨hx, h1⟩⟩),
    sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl)]

theorem lhs_cmp1_y (ι : Fin 3 → A) (hy : ι 2 = ι 0) (hnq : ¬ Spec.CFQuery (ι 2)) :
    lhs (sys wfc mN hmN) A val bt .cmp1 ι =
      val .TOT (tr (ι 1) (ι 1) (m0 A)) + val .SC ι +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .H2 ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, realize_qF, realize_eqF, realize_mnF,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_at (ι 1) (ι 1) _ (fun idx => by
      constructor
      · rintro ⟨h1, h2, ⟨h4, -⟩ | ⟨-, h3⟩⟩
        · exact absurd h4 hnq
        · exact ⟨h3, h1, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, Or.inr ⟨hy, h1⟩⟩),
    sum_same ι _ (fun _ => Iff.rfl), sum_same ι _ (fun _ => Iff.rfl)]

theorem lhs_cmp2_x (ι : Fin 3 → A) (hx : Spec.CFQuery (ι 2)) (hne : ι 2 ≠ ι 0) :
    lhs (sys wfc mN hmN) A val bt .cmp2 ι =
      val .TOT (tr (ι 2) (ι 0) (m0 A)) +
        (if ¬ bt .Z (tr (ι 0) (ι 2) (m0 A)) then Mv (sys wfc mN hmN) A else 0) +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .H2 ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, realize_qF, realize_eqF, realize_mnF,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_at (ι 2) (ι 0) _ (fun idx => by
      constructor
      · rintro ⟨h1, h2, ⟨-, h3⟩ | ⟨h4, -⟩⟩
        · exact ⟨h3, h1, h2⟩
        · exact absurd h4 hne
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, Or.inl ⟨hx, h1⟩⟩),
    sum_atQ (ι 0) (ι 2) _ (fun idx => ¬ bt .Z idx)
      (C := fun idx => (idx 0 = ι 0 ∧ idx 1 = ι 2 ∧ ∀ c, idx 2 ≤ c) ∧ ¬ bt .Z idx)
      (fun _ => Iff.rfl),
    sum_same ι _ (C := fun idx => idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2) (fun _ => Iff.rfl)]
  ring

theorem lhs_cmp2_y (ι : Fin 3 → A) (hy : ι 2 = ι 0) (hnq : ¬ Spec.CFQuery (ι 2)) :
    lhs (sys wfc mN hmN) A val bt .cmp2 ι =
      val .TOT (tr (ι 0) (ι 0) (m0 A)) +
        (if ¬ bt .Z (tr (ι 0) (ι 2) (m0 A)) then Mv (sys wfc mN hmN) A else 0) +
        (2 ^ W (sys wfc mN hmN) A - 1 - val .H2 ι) := by
  simp only [lhs]
  rw [sum_nf, sum_bf]
  simp only [Inc, IncC, B1, BM, BCM, incS, incCS, b1S, bMS, bCMS,
    Formula.realize_bot, if_false, add_zero, false_and, Finset.sum_const_zero, zero_add,
    Formula.realize_inf, Formula.realize_sup, realize_qF, realize_eqF, realize_mnF,
    realize_sameF, pr2_I, pr2_J, Finset.sum_add_distrib]
  rw [sum_at (ι 0) (ι 0) _ (fun idx => by
      constructor
      · rintro ⟨h1, h2, ⟨h4, -⟩ | ⟨-, h3⟩⟩
        · exact absurd h4 hnq
        · exact ⟨h3, h1, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, Or.inr ⟨hy, h1⟩⟩),
    sum_atQ (ι 0) (ι 2) _ (fun idx => ¬ bt .Z idx)
      (C := fun idx => (idx 0 = ι 0 ∧ idx 1 = ι 2 ∧ ∀ c, idx 2 ≤ c) ∧ ¬ bt .Z idx)
      (fun _ => Iff.rfl),
    sum_same ι _ (C := fun idx => idx 0 = ι 0 ∧ idx 1 = ι 1 ∧ idx 2 = ι 2) (fun _ => Iff.rfl)]
  ring

end Rows

end CF.Sys
