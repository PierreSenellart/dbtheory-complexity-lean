import Proof.Defs

/-!
# Basic facts about the universe and the ultrametric
-/

namespace Thm57

theorem pair_blk_ix (n : ℕ) : Nat.pair (blk n) (ix n) = n := Nat.pair_unpair n

theorem ix_eq (n : ℕ) : ix n = 5 * cl n + pt n := by
  unfold cl pt; omega

theorem pt_lt (n : ℕ) : pt n < 5 := Nat.mod_lt _ (by norm_num)

theorem cl_lt {n : ℕ} (h : valid n) : cl n < NN (blk n) := by
  unfold valid at h; unfold cl; omega

theorem two_le_NN (x : ℕ) : 2 ≤ NN x := by unfold NN; omega

theorem blk_pair (x i : ℕ) : blk (Nat.pair x i) = x := by simp [blk]
theorem ix_pair (x i : ℕ) : ix (Nat.pair x i) = i := by simp [ix]

theorem eq_of_blk_ix {a b : ℕ} (h1 : blk a = blk b) (h2 : ix a = ix b) : a = b := by
  rw [← pair_blk_ix a, ← pair_blk_ix b, h1, h2]

theorem eq_of_blk_cl_pt {a b : ℕ} (h1 : blk a = blk b) (h2 : cl a = cl b) (h3 : pt a = pt b) :
    a = b := eq_of_blk_ix h1 (by rw [ix_eq, ix_eq b, h2, h3])

theorem kind_symm (j j' : ℕ) : kind j j' = kind j' j := by
  unfold kind; split_ifs <;> omega

theorem kind_ge (j j' : ℕ) : 1 ≤ kind j j' := by unfold kind; split_ifs <;> omega
theorem kind_le (j j' : ℕ) : kind j j' ≤ 3 := by unfold kind; split_ifs <;> omega

theorem kind_ultra (j k l : ℕ) : kind j l ≤ max (kind j k) (kind k l) := by
  unfold kind; split_ifs <;> omega

theorem same_symm {a b : ℕ} : same a b ↔ same b a := by
  unfold same; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3.symm⟩

theorem Unum_symm (a b : ℕ) (h : blk a = blk b) : Unum a b = Unum b a := by
  unfold Unum
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases hc : cl a = cl b
    · simp only [hab, hba, hc, ite_true, ite_false, h, kind_symm]
    · have hc' : cl b ≠ cl a := Ne.symm hc
      simp only [hab, hba, hc, hc', ite_false, h]

theorem u_symm (a b : ℕ) : u a b = u b a := by
  unfold u
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases hs : same a b
    · have hs' : same b a := same_symm.mp hs
      simp only [hab, hba, hs, hs', ite_true, ite_false, Unum_symm a b hs.2.2, hs.2.2]
    · have hs' : ¬ same b a := fun h => hs (same_symm.mp h)
      simp only [hab, hba, hs, hs', ite_false]

theorem u_self (a : ℕ) : u a a = 0 := by simp [u]

/-! ### Values in `ℚ` -/

/-- Lower end of the band of block `x`. -/
def lo (x : ℕ) : ℚ := ((x : ℚ) + 1) / (2 * ((x : ℚ) + 3))
/-- Upper end of the band of block `x`. -/
def hi (x : ℕ) : ℚ := ((x : ℚ) + 2) / (2 * ((x : ℚ) + 4))
/-- The distance between different clusters of block `x`. -/
def Mv (x : ℕ) : ℚ := ((x : ℚ) + 5) / (2 * ((x : ℚ) + 3))

theorem Qd_pos (x : ℕ) : 0 < Qd x := by unfold Qd; positivity

theorem u_coe_same {a b : ℕ} (hab : a ≠ b) (hs : same a b) :
    (u a b : ℚ) = (Unum a b : ℚ) / (Qd (blk a) : ℚ) := by
  simp [u, hab, hs]

theorem u_coe_not_same {a b : ℕ} (hab : a ≠ b) (hs : ¬ same a b) : u a b = 1 := by
  simp [u, hab, hs]

theorem Unum_cross {a b : ℕ} (hab : a ≠ b) (hc : cl a ≠ cl b) : Unum a b = Mn (blk a) := by
  simp [Unum, hab, hc]

theorem Unum_clus {a b : ℕ} (hab : a ≠ b) (hc : cl a = cl b) :
    Unum a b = base (blk a) + 2 * (3 * cl a + kind (pt a) (pt b)) := by
  simp [Unum, hab, hc]

theorem u_cross {a b : ℕ} (hab : a ≠ b) (hs : same a b) (hc : cl a ≠ cl b) :
    (u a b : ℚ) = Mv (blk a) := by
  rw [u_coe_same hab hs, Unum_cross hab hc]
  unfold Mn Qd Mv
  push_cast
  field_simp

/-- The value of a distance inside a cluster, from `m = 3 i + kind`. -/
theorem clus_val (x m : ℕ) :
    ((base x + 2 * m : ℕ) : ℚ) / (Qd x : ℚ) =
      lo x + (m : ℚ) / (((x : ℚ) + 3) * ((x : ℚ) + 4) * (3 * (NN x : ℚ) + 1)) := by
  unfold base Qd lo
  push_cast
  field_simp

theorem lo_lt_clus (x m : ℕ) (hm : 1 ≤ m) :
    lo x < ((base x + 2 * m : ℕ) : ℚ) / (Qd x : ℚ) := by
  rw [clus_val]
  have : (0 : ℚ) < (m : ℚ) / (((x : ℚ) + 3) * ((x : ℚ) + 4) * (3 * (NN x : ℚ) + 1)) := by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    positivity
  linarith

theorem clus_lt_hi (x m : ℕ) (hm : m < 3 * NN x + 1) :
    ((base x + 2 * m : ℕ) : ℚ) / (Qd x : ℚ) < hi x := by
  rw [clus_val]
  have hD : (0 : ℚ) < ((x : ℚ) + 3) * ((x : ℚ) + 4) * (3 * (NN x : ℚ) + 1) := by positivity
  have hm' : (m : ℚ) < 3 * (NN x : ℚ) + 1 := by exact_mod_cast hm
  have h1 : (m : ℚ) / (((x : ℚ) + 3) * ((x : ℚ) + 4) * (3 * (NN x : ℚ) + 1)) <
      1 / (((x : ℚ) + 3) * ((x : ℚ) + 4)) := by
    rw [div_lt_div_iff₀ hD (by positivity)]
    nlinarith [mul_pos (by positivity : (0:ℚ) < ((x : ℚ) + 3) * ((x : ℚ) + 4))
      (sub_pos.mpr hm')]
  have h2 : lo x + 1 / (((x : ℚ) + 3) * ((x : ℚ) + 4)) = hi x := by
    unfold lo hi; field_simp; ring
  linarith

theorem u_clus {a b : ℕ} (hab : a ≠ b) (hs : same a b) (hc : cl a = cl b) :
    lo (blk a) < (u a b : ℚ) ∧ (u a b : ℚ) < hi (blk a) := by
  rw [u_coe_same hab hs, Unum_clus hab hc]
  have hcl := cl_lt hs.1
  have h1 := kind_ge (pt a) (pt b)
  have h2 := kind_le (pt a) (pt b)
  exact ⟨lo_lt_clus _ _ (by omega), clus_lt_hi _ _ (by omega)⟩

theorem lo_pos (x : ℕ) : 0 < lo x := by unfold lo; positivity

theorem hi_lt_half (x : ℕ) : hi x < 1 / 2 := by
  unfold hi; rw [div_lt_iff₀ (by positivity)]; linarith

theorem half_lt_Mv (x : ℕ) : 1 / 2 < Mv x := by
  unfold Mv; rw [lt_div_iff₀ (by positivity)]; linarith

theorem Mv_lt_one (x : ℕ) : Mv x < 1 := by
  unfold Mv; rw [div_lt_iff₀ (by positivity)]; linarith

theorem Mv_anti {x y : ℕ} (h : x < y) : Mv y < Mv x := by
  unfold Mv
  have : (x : ℚ) + 1 ≤ y := by exact_mod_cast h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hi_le_lo {x y : ℕ} (h : y < x) : hi y ≤ lo x := by
  unfold hi lo
  have : (y : ℚ) + 1 ≤ x := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem lo_lt_half (x : ℕ) : lo x < 1 / 2 := by
  unfold lo; rw [div_lt_iff₀ (by positivity)]; linarith

/-- Every distance inside block `x` lies strictly above `lo x` and at most `Mv x`. -/
theorem u_in_block {a b : ℕ} (hab : a ≠ b) (hs : same a b) :
    lo (blk a) < (u a b : ℚ) ∧ (u a b : ℚ) ≤ Mv (blk a) := by
  by_cases hc : cl a = cl b
  · obtain ⟨h1, h2⟩ := u_clus hab hs hc
    exact ⟨h1, by linarith [hi_lt_half (blk a), half_lt_Mv (blk a)]⟩
  · rw [u_cross hab hs hc]
    exact ⟨by linarith [lo_lt_half (blk a), half_lt_Mv (blk a)], le_rfl⟩

theorem u_lt_one {a b : ℕ} (hab : a ≠ b) (hs : same a b) : (u a b : ℚ) < 1 :=
  lt_of_le_of_lt (u_in_block hab hs).2 (Mv_lt_one _)

theorem u_le_one (a b : ℕ) : u a b ≤ 1 := by
  by_cases hab : a = b
  · subst hab; simp [u_self]
  by_cases hs : same a b
  · have := u_lt_one hab hs
    exact_mod_cast this.le
  · rw [u_coe_not_same hab hs]

theorem u_pos {a b : ℕ} (hab : a ≠ b) : 0 < u a b := by
  by_cases hs : same a b
  · have := (u_in_block hab hs).1
    have h0 := lo_pos (blk a)
    exact_mod_cast (lt_trans h0 this)
  · rw [u_coe_not_same hab hs]; norm_num

theorem u_eq_one_iff {a b : ℕ} : u a b = 1 ↔ a ≠ b ∧ ¬ same a b := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab; simp [u_self] at h
    refine ⟨hab, fun hs => ?_⟩
    have := u_lt_one hab hs
    rw [h] at this; norm_num at this
  · rintro ⟨hab, hs⟩; exact u_coe_not_same hab hs

theorem same_trans {a b c : ℕ} (h1 : same a b) (h2 : same b c) : same a c :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem cl_ne_of_ne {a b : ℕ} (hab : a ≠ b) (hs : same a b) (hc : cl a = cl b) :
    pt a ≠ pt b := fun hp => hab (eq_of_blk_cl_pt hs.2.2 hc hp)

/-- The strong triangle inequality. -/
theorem u_ultra (a b c : ℕ) : u a c ≤ max (u a b) (u b c) := by
  by_cases hac : a = c
  · subst hac; simp [u_self]
  by_cases hsac : same a c
  swap
  · -- `u a c = 1`
    rw [u_coe_not_same hac hsac]
    by_cases hab : a = b
    · subst hab
      rw [u_coe_not_same hac hsac]; exact le_max_right _ _
    by_cases hbc : b = c
    · subst hbc
      rw [u_coe_not_same hab hsac]; exact le_max_left _ _
    by_cases hsab : same a b
    · have hsbc : ¬ same b c := fun h => hsac (same_trans hsab h)
      rw [u_coe_not_same hbc hsbc]; exact le_max_right _ _
    · rw [u_coe_not_same hab hsab]; exact le_max_left _ _
  by_cases hab : a = b
  · subst hab; simp
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hsab : same a b
  swap
  · rw [u_coe_not_same hab hsab]; exact le_trans (u_le_one _ _) (le_max_left _ _)
  by_cases hsbc : same b c
  swap
  · rw [u_coe_not_same hbc hsbc]; exact le_trans (u_le_one _ _) (le_max_right _ _)
  -- all three in the same block
  have hxb : blk b = blk a := hsab.2.2.symm
  rw [← NNRat.coe_le_coe, NNRat.coe_max]
  by_cases hcac : cl a = cl c
  · by_cases hcab : cl a = cl b
    · have hcbc : cl b = cl c := hcab.symm.trans hcac
      rw [u_coe_same hac hsac, u_coe_same hab hsab, u_coe_same hbc hsbc, Unum_clus hac hcac,
        Unum_clus hab hcab, Unum_clus hbc hcbc, hxb, ← hcab]
      have hk := kind_ultra (pt a) (pt b) (pt c)
      have hQ : (0 : ℚ) < Qd (blk a) := by exact_mod_cast Qd_pos _
      rcases le_total (kind (pt a) (pt b)) (kind (pt b) (pt c)) with h | h
      · apply le_max_of_le_right
        apply div_le_div_of_nonneg_right _ hQ.le
        have : kind (pt a) (pt c) ≤ kind (pt b) (pt c) := by omega
        exact_mod_cast (by omega : base (blk a) + 2 * (3 * cl a + kind (pt a) (pt c)) ≤
          base (blk a) + 2 * (3 * cl a + kind (pt b) (pt c)))
      · apply le_max_of_le_left
        apply div_le_div_of_nonneg_right _ hQ.le
        have : kind (pt a) (pt c) ≤ kind (pt a) (pt b) := by omega
        exact_mod_cast (by omega : base (blk a) + 2 * (3 * cl a + kind (pt a) (pt c)) ≤
          base (blk a) + 2 * (3 * cl a + kind (pt a) (pt b)))
    · apply le_max_of_le_left
      rw [u_cross hab hsab hcab]
      exact (u_in_block hac hsac).2
  · by_cases hcab : cl a = cl b
    · have hcbc : cl b ≠ cl c := fun h => hcac (hcab.trans h)
      apply le_max_of_le_right
      rw [u_cross hbc hsbc hcbc, u_cross hac hsac hcac, hxb]
    · apply le_max_of_le_left
      rw [u_cross hab hsab hcab, u_cross hac hsac hcac]

theorem u_ultrametric : Problem.IsUltrametric u := by
  refine ⟨⟨fun a b => ⟨fun h => ?_, fun h => h ▸ u_self a⟩, u_symm, fun a b c => ?_⟩, u_ultra⟩
  · by_contra hab
    exact (u_pos hab).ne' h
  · exact le_trans (u_ultra a b c) (max_le_add_of_nonneg (by positivity) (by positivity))

end Thm57
