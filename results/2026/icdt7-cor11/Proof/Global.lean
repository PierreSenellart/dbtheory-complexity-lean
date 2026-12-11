import Proof.Abstract

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The global effects: Kendall's tau and the Hamming distance

On the rows `P, A, A'` of `Cor11.ktSpec`, with `H` above every other score, the count of
`e_kτ` is `4 · 2^ℓ + N` and the count of `e_Ham` is `6 · 2^ℓ - N`, for `ℓ` items and `N` sets
of items of weight exactly `T`.
-/

open Spec

namespace Cor11

/-- A permutation of `Fin 3`, given with its inverse. -/
def perm3 (f g : Fin 3 → Fin 3) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Fin 3 ≃ Fin 3 := ⟨f, g, h1, h2⟩

/-- The order `A', P, A`. -/
def σY : Fin 3 ≃ Fin 3 := perm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)

/-- The order `P, A, A'`. -/
def σI : Fin 3 ≃ Fin 3 := Equiv.refl _

/-- The order `A, A', P`. -/
def σL : Fin 3 ≃ Fin 3 := perm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)

/-- The order `A, P, A'`. -/
def σE : Fin 3 ≃ Fin 3 := perm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)

section Three

variable {C : Type}

/-- Row `a` is ranked before row `b`. -/
def Bef {n : ℕ} (val : Fin n → C → ℚ) (w : C → ℚ) (a b : Fin n) : Prop :=
  aScore val w a < aScore val w b ∨ (aScore val w a = aScore val w b ∧ a < b)

theorem bef_of_lt {n : ℕ} {val : Fin n → C → ℚ} {w : C → ℚ} {a b : Fin n}
    (h : aScore val w a < aScore val w b) : Bef val w a b := Or.inl h

theorem bef_of_le {n : ℕ} {val : Fin n → C → ℚ} {w : C → ℚ} {a b : Fin n}
    (h : aScore val w a ≤ aScore val w b) (hab : a < b) : Bef val w a b :=
  h.lt_or_eq.imp id fun h => ⟨h, hab⟩

/-- The position in a ranking of three rows, from the order of three rows. -/
theorem aRank3 (val : Fin 3 → C → ℚ) (w : C → ℚ) (σ : Fin 3 ≃ Fin 3)
    (h01 : Bef val w (σ.symm 0) (σ.symm 1)) (h12 : Bef val w (σ.symm 1) (σ.symm 2))
    (h02 : Bef val w (σ.symm 0) (σ.symm 2))
    (r : Fin 3) : aRank (fun a b => a < b) val w r = (σ r : ℕ) + 1 := by
  refine aRank_eq_of_perm val w σ (fun a b hab => ?_) r
  have ha : a = σ.symm (σ a) := (σ.symm_apply_apply a).symm
  have hb : b = σ.symm (σ b) := (σ.symm_apply_apply b).symm
  generalize σ a = i at ha hab
  generalize σ b = j at hb hab
  subst ha hb
  fin_cases i <;> fin_cases j <;> simp_all [Bef]

end Three

section KT

variable {ι : Type} [Fintype ι] {w : ι → ℕ} {T H : ℕ}

theorem selW_le (w : ι → ℕ) (v : ι → Fin 2) : selW w v ≤ ∑ i, w i := by
  refine Finset.sum_le_sum fun i _ => ?_
  have : (v i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (v i).isLt
  calc (v i : ℕ) * w i ≤ 1 * w i := Nat.mul_le_mul_right _ this
    _ = w i := one_mul _

theorem cast_fin2_zero : (((0 : Fin 2) : ℕ) : ℚ) = 0 := by simp
theorem cast_fin2_one : (((1 : Fin 2) : ℕ) : ℚ) = 1 := by simp

theorem ktRank_y1 (hH1 : 2 * (∑ i, w i) < H) (hH2 : 2 * T + 1 < H)
    (u : ι ⊕ Fin 2 → Fin 2) (hb : u (.inr 1) = 1) (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) (bitW u) r = (σY r : ℕ) + 1 := by
  have hs : 2 * (selW w (fun i => u (.inl i)) : ℚ) < H := by
    have := selW_le w (fun i => u (.inl i)); exact_mod_cast (by omega : 2 * selW w _ < H)
  have hT : (2 * T + 1 : ℚ) < H := by exact_mod_cast hH2
  have hP := score_rowZ ktSpec w T H u 0 rfl
  have hA := score_rowA ktSpec w T H u 1 rfl
  have hA' := score_rowA' ktSpec w T H u 2 rfl
  rw [hb, cast_fin2_one] at hA hA'
  have hx : (0 : ℚ) ≤ ((u (.inr 0) : ℕ) : ℚ) := by positivity
  have hx1 : ((u (.inr 0) : ℕ) : ℚ) ≤ 1 := by
    have : (u (.inr 0) : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (u (.inr 0)).isLt
    exact_mod_cast this
  have hsn : (0 : ℚ) ≤ (selW w (fun i => u (.inl i)) : ℚ) := by positivity
  refine aRank3 _ _ σY ?_ ?_ ?_ r
  · show Bef _ _ 2 0
    exact bef_of_lt (by rw [hP, hA']; nlinarith)
  · show Bef _ _ 0 1
    exact bef_of_lt (by rw [hP, hA]; nlinarith)
  · show Bef _ _ 2 1
    exact bef_of_lt (by rw [hA, hA']; nlinarith)

theorem ktRank_x0 (u : ι ⊕ Fin 2 → Fin 2) (hb : u (.inr 1) = 0) (ha : u (.inr 0) = 0)
    (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) (bitW u) r = (σI r : ℕ) + 1 := by
  have hP := score_rowZ ktSpec w T H u 0 rfl
  have hA := score_rowA ktSpec w T H u 1 rfl
  have hA' := score_rowA' ktSpec w T H u 2 rfl
  rw [hb, ha, cast_fin2_zero] at hA hA'
  have hsn : (0 : ℚ) ≤ (selW w (fun i => u (.inl i)) : ℚ) := by positivity
  refine aRank3 _ _ σI ?_ ?_ ?_ r
  · show Bef _ _ 0 1
    exact bef_of_le (by rw [hP, hA]; linarith) (by decide)
  · show Bef _ _ 1 2
    exact bef_of_le (by rw [hA, hA']; linarith) (by decide)
  · show Bef _ _ 0 2
    exact bef_of_le (by rw [hP, hA']; linarith) (by decide)

theorem ktRank_lt (u : ι ⊕ Fin 2 → Fin 2) (hb : u (.inr 1) = 0) (ha : u (.inr 0) = 1)
    (hs : selW w (fun i => u (.inl i)) < T) (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) (bitW u) r = (σL r : ℕ) + 1 := by
  have hP := score_rowZ ktSpec w T H u 0 rfl
  have hA := score_rowA ktSpec w T H u 1 rfl
  have hA' := score_rowA' ktSpec w T H u 2 rfl
  rw [hb, ha, cast_fin2_zero, cast_fin2_one] at hA hA'
  have hs' : (selW w (fun i => u (.inl i)) : ℚ) + 1 ≤ T := by exact_mod_cast hs
  refine aRank3 _ _ σL ?_ ?_ ?_ r
  · show Bef _ _ 1 2
    exact bef_of_lt (by rw [hA, hA']; linarith)
  · show Bef _ _ 2 0
    exact bef_of_lt (by rw [hP, hA']; linarith)
  · show Bef _ _ 1 0
    exact bef_of_lt (by rw [hP, hA]; linarith)

theorem ktRank_eq (u : ι ⊕ Fin 2 → Fin 2) (hb : u (.inr 1) = 0) (ha : u (.inr 0) = 1)
    (hs : selW w (fun i => u (.inl i)) = T) (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) (bitW u) r = (σE r : ℕ) + 1 := by
  have hP := score_rowZ ktSpec w T H u 0 rfl
  have hA := score_rowA ktSpec w T H u 1 rfl
  have hA' := score_rowA' ktSpec w T H u 2 rfl
  rw [hb, ha, cast_fin2_zero, cast_fin2_one] at hA hA'
  have hs' : (selW w (fun i => u (.inl i)) : ℚ) = T := by exact_mod_cast hs
  refine aRank3 _ _ σE ?_ ?_ ?_ r
  · show Bef _ _ 1 0
    exact bef_of_lt (by rw [hP, hA]; linarith)
  · show Bef _ _ 0 2
    exact bef_of_le (by rw [hP, hA']; linarith) (by decide)
  · show Bef _ _ 1 2
    exact bef_of_lt (by rw [hA, hA']; linarith)

theorem ktRank_gt (u : ι ⊕ Fin 2 → Fin 2) (hb : u (.inr 1) = 0) (ha : u (.inr 0) = 1)
    (hs : T < selW w (fun i => u (.inl i))) (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) (bitW u) r = (σI r : ℕ) + 1 := by
  have hP := score_rowZ ktSpec w T H u 0 rfl
  have hA := score_rowA ktSpec w T H u 1 rfl
  have hA' := score_rowA' ktSpec w T H u 2 rfl
  rw [hb, ha, cast_fin2_zero, cast_fin2_one] at hA hA'
  have hs' : (T : ℚ) + 1 ≤ selW w (fun i => u (.inl i)) := by exact_mod_cast hs
  refine aRank3 _ _ σI ?_ ?_ ?_ r
  · show Bef _ _ 0 1
    exact bef_of_lt (by rw [hP, hA]; linarith)
  · show Bef _ _ 1 2
    exact bef_of_lt (by rw [hA, hA']; linarith)
  · show Bef _ _ 0 2
    exact bef_of_lt (by rw [hP, hA']; linarith)

end KT

section Counts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {T H : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem one_eq_bitW : (1 : ι ⊕ Fin 2 → ℚ) = bitW (fun _ => 1) := by
  funext c; simp [bitW]

/-- The number of disagreeing pairs, from the orders. -/
noncomputable def ktNum (σ : Fin 3 ≃ Fin 3) : ℕ :=
  Nat.card {p : Fin 3 × Fin 3 // (σY p.1 : ℕ) + 1 < (σY p.2 : ℕ) + 1 ∧
    (σ p.1 : ℕ) + 1 > (σ p.2 : ℕ) + 1}

/-- The number of moved rows, from the orders. -/
noncomputable def hamNum (σ : Fin 3 ≃ Fin 3) : ℕ :=
  Nat.card {r : Fin 3 // (σ r : ℕ) + 1 ≠ (σY r : ℕ) + 1}

theorem ktNum_σY : ktNum σY = 0 := by rw [ktNum, Nat.card_eq_fintype_card]; decide
theorem ktNum_σI : ktNum σI = 2 := by rw [ktNum, Nat.card_eq_fintype_card]; decide
theorem ktNum_σL : ktNum σL = 2 := by rw [ktNum, Nat.card_eq_fintype_card]; decide
theorem ktNum_σE : ktNum σE = 3 := by rw [ktNum, Nat.card_eq_fintype_card]; decide
theorem hamNum_σY : hamNum σY = 0 := by rw [hamNum, Nat.card_eq_fintype_card]; decide
theorem hamNum_σI : hamNum σI = 3 := by rw [hamNum, Nat.card_eq_fintype_card]; decide
theorem hamNum_σL : hamNum σL = 3 := by rw [hamNum, Nat.card_eq_fintype_card]; decide
theorem hamNum_σE : hamNum σE = 2 := by rw [hamNum, Nat.card_eq_fintype_card]; decide

omit [DecidableEq ι] in
/-- The order of the rows of `ktSpec` under `u`, in all cases. -/
theorem ktRank_cases (hH1 : 2 * (∑ i, w i) < H) (hH2 : 2 * T + 1 < H)
    (v : ι → Fin 2) (a b : Fin 2) :
    ∃ σ : Fin 3 ≃ Fin 3, (∀ r, aRank (fun a b => a < b) (valA ktSpec w T H)
        (bitW (Sum.elim v ![a, b])) r = (σ r : ℕ) + 1) ∧
      (b = 1 → σ = σY) ∧ (b = 0 → a = 0 → σ = σI) ∧
      (b = 0 → a = 1 → selW w v < T → σ = σL) ∧ (b = 0 → a = 1 → selW w v = T → σ = σE) ∧
      (b = 0 → a = 1 → T < selW w v → σ = σI) := by
  have hb2 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases hb2 with rfl | rfl
  · rcases ha2 with rfl | rfl
    · exact ⟨σI, ktRank_x0 _ rfl rfl, by simp, fun _ _ => rfl, by simp, by simp, by simp⟩
    · rcases lt_trichotomy (selW w v) T with h | h | h
      · exact ⟨σL, ktRank_lt _ rfl rfl h, by simp, by simp, fun _ _ _ => rfl,
          fun _ _ h' => absurd h' (ne_of_lt h), fun _ _ h' => absurd h' (not_lt.mpr h.le)⟩
      · exact ⟨σE, ktRank_eq _ rfl rfl h, by simp, by simp,
          fun _ _ h' => absurd h (ne_of_lt h'), fun _ _ _ => rfl,
          fun _ _ h' => absurd h (ne_of_gt h')⟩
      · exact ⟨σI, ktRank_gt _ rfl rfl h, by simp, by simp,
          fun _ _ h' => absurd h' (not_lt.mpr h.le), fun _ _ h' => absurd h' (ne_of_gt h),
          fun _ _ _ => rfl⟩
  · exact ⟨σY, ktRank_y1 hH1 hH2 _ rfl, fun _ => rfl, by simp, by simp, by simp, by simp⟩

omit [DecidableEq ι] in
theorem ktRank_one (hH1 : 2 * (∑ i, w i) < H) (hH2 : 2 * T + 1 < H) (r : Fin 3) :
    aRank (fun a b => a < b) (valA ktSpec w T H) 1 r = (σY r : ℕ) + 1 := by
  rw [one_eq_bitW]
  exact ktRank_y1 hH1 hH2 _ rfl r

/-- **The count of Kendall's tau** on the rows `P, A, A'`. -/
theorem kt_count (hH1 : 2 * (∑ i, w i) < H) (hH2 : 2 * T + 1 < H) (sel : Fin 3 → Prop) :
    aCount .kendallTau (fun a b : Fin 3 => a < b) sel (valA ktSpec w T H) =
      4 * 2 ^ Fintype.card ι + solCount w T := by
  simp only [aCount, finsum_eq_sum_of_fintype, ktRank_one hH1 hH2]
  rw [sum_split, ← one_mul (solCount w T), ← sum_ite_sol]
  refine Finset.sum_congr rfl fun v _ => ?_
  have key : ∀ a b : Fin 2, ∀ σ : Fin 3 ≃ Fin 3, (∀ r, aRank (fun a b => a < b)
      (valA ktSpec w T H) (bitW (Sum.elim v ![a, b])) r = (σ r : ℕ) + 1) →
      Nat.card {p : Fin 3 × Fin 3 // (σY p.1 : ℕ) + 1 < (σY p.2 : ℕ) + 1 ∧
        aRank (fun a b => a < b) (valA ktSpec w T H) (bitW (Sum.elim v ![a, b])) p.1 >
        aRank (fun a b => a < b) (valA ktSpec w T H) (bitW (Sum.elim v ![a, b])) p.2} =
        ktNum σ := by
    intro a b σ h
    simp only [h, ktNum]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  obtain ⟨σ00, h00, -, e00, -⟩ := ktRank_cases (w := w) hH1 hH2 v 0 0
  obtain ⟨σ01, h01, e01, -⟩ := ktRank_cases (w := w) hH1 hH2 v 0 1
  obtain ⟨σ10, h10, -, -, l10, q10, g10⟩ := ktRank_cases (w := w) hH1 hH2 v 1 0
  obtain ⟨σ11, h11, e11, -⟩ := ktRank_cases (w := w) hH1 hH2 v 1 1
  rw [key 0 0 σ00 h00, key 0 1 σ01 h01, key 1 0 σ10 h10, key 1 1 σ11 h11,
    e00 rfl rfl, e01 rfl, e11 rfl, ktNum_σI, ktNum_σY]
  rcases lt_trichotomy (selW w v) T with h | h | h
  · simp [l10 rfl rfl h, ktNum_σL, ne_of_lt h]
  · simp [q10 rfl rfl h, ktNum_σE, h]
  · simp [g10 rfl rfl h, ktNum_σI, ne_of_gt h]

/-- **The count of the Hamming distance** on the rows `P, A, A'`. -/
theorem ham_count (hH1 : 2 * (∑ i, w i) < H) (hH2 : 2 * T + 1 < H) (sel : Fin 3 → Prop) :
    aCount .hamming (fun a b : Fin 3 => a < b) sel (valA ktSpec w T H) + solCount w T =
      6 * 2 ^ Fintype.card ι := by
  simp only [aCount, finsum_eq_sum_of_fintype, ktRank_one hH1 hH2]
  have hsol := sum_ite_sol w T 0 1
  rw [Nat.zero_mul, Nat.zero_add, one_mul] at hsol
  rw [sum_split, ← hsol, ← Finset.sum_add_distrib]
  have h6 : (6 : ℕ) * 2 ^ Fintype.card ι = ∑ _v : ι → Fin 2, 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  rw [h6]
  refine Finset.sum_congr rfl fun v _ => ?_
  have key : ∀ a b : Fin 2, ∀ σ : Fin 3 ≃ Fin 3, (∀ r, aRank (fun a b => a < b)
      (valA ktSpec w T H) (bitW (Sum.elim v ![a, b])) r = (σ r : ℕ) + 1) →
      Nat.card {r : Fin 3 //
        aRank (fun a b => a < b) (valA ktSpec w T H) (bitW (Sum.elim v ![a, b])) r ≠
          (σY r : ℕ) + 1} = hamNum σ := by
    intro a b σ h
    simp only [h, hamNum]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  obtain ⟨σ00, h00, -, e00, -⟩ := ktRank_cases (w := w) hH1 hH2 v 0 0
  obtain ⟨σ01, h01, e01, -⟩ := ktRank_cases (w := w) hH1 hH2 v 0 1
  obtain ⟨σ10, h10, -, -, l10, q10, g10⟩ := ktRank_cases (w := w) hH1 hH2 v 1 0
  obtain ⟨σ11, h11, e11, -⟩ := ktRank_cases (w := w) hH1 hH2 v 1 1
  rw [key 0 0 σ00 h00, key 0 1 σ01 h01, key 1 0 σ10 h10, key 1 1 σ11 h11,
    e00 rfl rfl, e01 rfl, e11 rfl, hamNum_σI, hamNum_σY]
  rcases lt_trichotomy (selW w v) T with h | h | h
  · simp [l10 rfl rfl h, hamNum_σL, ne_of_lt h]
  · simp [q10 rfl rfl h, hamNum_σE, h]
  · simp [g10 rfl rfl h, hamNum_σI, ne_of_gt h]

end Counts

end Cor11
