import Proof.Serial

/-! # The values of the numbers written in the word -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem Tok Cell Dig Pin

theorem digitVal_cons (b : Bool) (l : List Bool) :
    digitVal (b :: l) = b.toNat * 2 ^ l.length + digitVal l := by
  have key : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a b => 2 * a + b.toNat) acc = acc * 2 ^ l.length + digitVal l := by
    intro l
    induction l with
    | nil => intro acc; simp [digitVal]
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, digitVal] at ih ⊢
      rw [ih, ih (2 * 0 + x.toNat)]
      simp only [List.length_cons, pow_succ]
      ring
  simp only [digitVal, List.foldl_cons]
  rw [key]
  simp only [mul_zero, zero_add]
  rfl

theorem digitVal_ofFn {n : ℕ} (f : Fin n → Bool) :
    digitVal (List.ofFn f) = ∑ i : Fin n, (f i).toNat * 2 ^ (n - 1 - i) := by
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    rw [List.ofFn_succ, digitVal_cons, ih, Fin.sum_univ_succ, List.length_ofFn]
    simp only [Fin.val_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A]

theorem tokVal_map_As (P : A → Prop) [DecidablePred P] :
    tokVal ((As A).map fun a => if P a then b1 else b0) =
      ∑ i : Fin (Fintype.card A), (if P (enum A i) then 2 ^ (Fintype.card A - 1 - i) else 0) := by
  unfold tokVal As
  rw [List.map_ofFn, List.map_ofFn, digitVal_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P (enum A i) <;> simp [h]

/-- The value of the number of an element. -/
noncomputable def val (a : A) : ℕ := 2 ^ (Fintype.card A - 1 - ((enum A).symm a : ℕ))

theorem val_pos (a : A) : 0 < val a := by unfold val; positivity

theorem val_injective : Function.Injective (val (A := A)) := by
  intro a b h
  unfold val at h
  have h1 := ((enum A).symm a).2
  have h2 := ((enum A).symm b).2
  have := Nat.pow_right_injective (le_refl 2) h
  have : ((enum A).symm a : ℕ) = (enum A).symm b := by omega
  exact (enum A).symm.injective (Fin.ext this)

open Classical in
theorem tokVal_onehot (u : A) :
    tokVal ((As A).map fun a => if a = u then b1 else b0) = val u := by
  rw [tokVal_map_As]
  rw [Finset.sum_eq_single ((enum A).symm u)]
  · simp [val]
  · intro i _ hi
    have : enum A i ≠ u := fun h => hi (by rw [← h]; simp)
    simp [this]
  · simp

open Classical in
theorem tokVal_dgl (d : Dig) (a0 a1 : A) :
    tokVal (dgl d a0 a1) = ∑ i : Fin (Fintype.card A),
      (if DigHolds d a0 a1 (enum A i) then 2 ^ (Fintype.card A - 1 - i) else 0) := by
  classical
  unfold dgl cellList
  convert tokVal_map_As (fun a => DigHolds d a0 a1 a) using 3

theorem tokVal_eq0 (a0 a1 : A) : tokVal (dgl eq0 a0 a1) = val a0 := by
  classical
  unfold dgl cellList
  convert tokVal_onehot a0 using 4
  split_ifs <;> simp_all [DigHolds]

theorem tokVal_eq1 (a0 a1 : A) : tokVal (dgl eq1 a0 a1) = val a1 := by
  classical
  unfold dgl cellList
  convert tokVal_onehot a1 using 4
  split_ifs <;> simp_all [DigHolds]

theorem tokVal_isMin (a0 a1 : A) : tokVal (dgl isMin a0 a1) = val (bot A) := by
  classical
  unfold dgl cellList
  convert tokVal_onehot (bot A) using 4
  split_ifs <;> simp_all [DigHolds]

theorem tokVal_false (a0 a1 : A) : tokVal (dgl (const false) a0 a1) = 0 := by
  rw [tokVal_dgl]
  simp [DigHolds]

theorem tokVal_true (a0 a1 : A) :
    tokVal (dgl (const true) a0 a1) = ∑ a : A, val a := by
  rw [tokVal_dgl]
  simp only [DigHolds, ↓reduceIte]
  rw [← (enum A).symm.toEquiv.sum_comp]
  simp [val]

/-- The value of the successor number of an element. -/
noncomputable def valS (v : A) : ℕ := tokVal (dgl succ0 v (bot A))

theorem isSucc_unique {v w w' : A} (h : IsSucc v w) (h' : IsSucc v w') : w = w' := by
  rcases lt_trichotomy w w' with hl | he | hl
  · exact absurd ⟨h.1, hl⟩ (h'.2 w)
  · exact he
  · exact absurd ⟨h'.1, hl⟩ (h.2 w')

theorem valS_of_succ {v w : A} (h : IsSucc v w) : valS v = val w := by
  classical
  unfold valS dgl cellList
  convert tokVal_onehot w using 4
  rename_i x
  have : IsSucc v x ↔ x = w := ⟨fun ha => isSucc_unique ha h, fun e => e ▸ h⟩
  by_cases hx : x = w
  · simp [hx, h, DigHolds]
  · simp [hx, mt this.mp hx, DigHolds]

theorem valS_of_max {v : A} (h : ∀ w, ¬IsSucc v w) : valS v = 0 := by
  unfold valS
  rw [tokVal_dgl]
  simp [DigHolds, h]

end Proof
