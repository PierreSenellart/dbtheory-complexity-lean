import Proof.Sound

/-!
# Completeness of the walk: the constants
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

/-- The atoms. -/
noncomputable def atoms (A : Type) [L.Structure A] [Fintype A] : Finset A :=
  Finset.univ.filter fun a => Kd .pAttr a ∨ Kd .cAtom a

/-- The denominator of an atom. -/
noncomputable def dn (a : A) : ℕ := numOf (CP A) sDenBit (pos h a)
/-- The numerator (absolute value) of an atom. -/
noncomputable def nm (a : A) : ℕ := numOf (CP A) sNumBit (pos h a)

/-- The common denominator. -/
noncomputable def Dst : ℕ := ∏ a ∈ atoms A, dn h a
/-- The granularity. -/
abbrev Gr (A : Type) [Fintype A] : ℕ := 2 ^ nA A
/-- `Q`. -/
noncomputable def Qst : ℕ := Gr A * Dst h
/-- `q_a = Q / den_a`. -/
noncomputable def qst (a : A) : ℕ := Qst h / dn h a
/-- `C_a = num_a * q_a`. -/
noncomputable def Cst (a : A) : ℕ := nm h a * qst h a
/-- The cap. -/
noncomputable def Mst : ℕ := ((atoms A).filter fun a => Kd .cAtom a).sup (fun a => Cst h a / Gr A)

theorem dn_pos {a : A} (ha : a ∈ atoms A) : 0 < dn h a := by
  have hk : Kd .pAttr a ∨ Kd .cAtom a := (Finset.mem_filter.mp ha).2
  have := numOf_pos h (pos h a) sDenBit (by rw [el_pos]; exact ((h.atoms a).1 hk).2.2)
  exact this

theorem Dst_pos : 0 < Dst h := Finset.prod_pos fun a ha => dn_pos h ha

theorem Qst_pos : 0 < Qst h := Nat.mul_pos (by positivity) (Dst_pos h)

theorem dn_dvd_Dst {a : A} (ha : a ∈ atoms A) : dn h a ∣ Dst h :=
  Finset.dvd_prod_of_mem _ ha

theorem dn_qst {a : A} (ha : a ∈ atoms A) : dn h a * qst h a = Qst h := by
  simp only [qst, Qst]
  rw [Nat.mul_div_cancel' (Dvd.dvd.mul_left (dn_dvd_Dst h ha) _)]

theorem Gr_dvd_qst {a : A} (ha : a ∈ atoms A) : Gr A ∣ qst h a := by
  simp only [qst, Qst]
  obtain ⟨c, hc⟩ := dn_dvd_Dst h ha
  rw [hc, show Gr A * (dn h a * c) = dn h a * (Gr A * c) by ring,
    Nat.mul_div_cancel_left _ (dn_pos h ha)]
  exact Dvd.intro c rfl

theorem Gr_dvd_Cst {a : A} (ha : a ∈ atoms A) : Gr A ∣ Cst h a :=
  Dvd.dvd.mul_left (Gr_dvd_qst h ha) _

theorem Cst_le_Mst {a : A} (ha : a ∈ atoms A) (hc : Kd .cAtom a) : Cst h a ≤ Mst h * Gr A := by
  have := Finset.le_sup (f := fun a => Cst h a / Gr A)
    (Finset.mem_filter.mpr ⟨ha, hc⟩)
  have e := Nat.div_mul_cancel (Gr_dvd_Cst h ha)
  calc Cst h a = Cst h a / Gr A * Gr A := e.symm
    _ ≤ Mst h * Gr A := Nat.mul_le_mul_right _ this

/-! ### Bounds -/

theorem numOf_lt (R : L.Relations 2) (a : A) : numOf (CP A) R (pos h a) < 2 ^ nA A := by
  rw [← num1_numOf h]; exact num1_lt h _

theorem Dst_le : Dst h ≤ 2 ^ (nA A * nA A) := by
  calc Dst h = ∏ a ∈ atoms A, dn h a := rfl
    _ ≤ ∏ _a ∈ atoms A, 2 ^ nA A := Finset.prod_le_prod' fun a _ => (numOf_lt h _ a).le
    _ = (2 ^ nA A) ^ (atoms A).card := Finset.prod_const _
    _ ≤ (2 ^ nA A) ^ nA A := Nat.pow_le_pow_right (by positivity) (Finset.card_le_univ _)
    _ = 2 ^ (nA A * nA A) := by rw [← pow_mul]

theorem Qst_le : Qst h ≤ 2 ^ (nA A + nA A * nA A) := by
  simp only [Qst, Gr, pow_add]
  exact Nat.mul_le_mul_left _ (Dst_le h)

theorem qst_le (a : A) : qst h a ≤ Qst h := Nat.div_le_self _ _

theorem Cst_le (a : A) : Cst h a ≤ 2 ^ (2 * nA A + nA A * nA A) := by
  simp only [Cst]
  calc nm h a * qst h a ≤ 2 ^ nA A * 2 ^ (nA A + nA A * nA A) :=
        Nat.mul_le_mul (numOf_lt h _ a).le ((qst_le h a).trans (Qst_le h))
    _ = 2 ^ (2 * nA A + nA A * nA A) := by rw [← pow_add]; ring_nf

theorem MG_le : Mst h * Gr A ≤ 2 ^ (2 * nA A + nA A * nA A) := by
  rcases Finset.eq_empty_or_nonempty ((atoms A).filter fun a => Kd .cAtom a) with he | hne
  · simp [Mst, he]
  · obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup _ hne (fun a => Cst h a / Gr A)
    simp only [Mst, e]
    exact (Nat.div_mul_le_self _ _).trans (Cst_le h a)

/-- Four elements give enough room for every number of the walk. -/
theorem room (h4 : 4 ≤ nA A) : 2 ^ (2 * nA A + nA A * nA A + 3) ≤ 2 ^ (nA A ^ 3) := by
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

/-! ### Guards are integral at scale `D*` -/

theorem gint_treeG_st (k : Fin (CP A).card) : GInt (Dst h) (Mst h) (treeG A k) := by
  by_cases ha : Kd .cAnd (el A k)
  · rw [treeG_and h k ha]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl ha))
    exact ⟨gint_treeG_st (lc h k), gint_treeG_st (rc h k)⟩
  by_cases ho : Kd .cOr (el A k)
  · rw [treeG_or h k ho]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr ho))
    exact ⟨gint_treeG_st (lc h k), gint_treeG_st (rc h k)⟩
  by_cases ht : Kd .cAtom (el A k)
  · rw [treeG_atom k ht]
    set n := el A k
    have hk : pos h n = k := pos_el h k
    have hna : n ∈ atoms A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ht⟩
    obtain ⟨r, hr⟩ := dn_dvd_Dst h hna
    have hd0 := dn_pos h hna
    have hq : qst h n = Gr A * r := by
      simp only [qst, Qst, hr]
      rw [show Gr A * (dn h n * r) = dn h n * (Gr A * r) by ring,
        Nat.mul_div_cancel_left _ hd0]
    have hC : Cst h n = Gr A * (nm h n * r) := by simp only [Cst, hq]; ring
    refine ⟨((nm h n * r : ℕ) : ℤ), ?_, ?_⟩
    · have e1 : numOf (CP A) sNumBit k = nm h n := by simp [nm, hk]
      have e2 : numOf (CP A) sDenBit k = dn h n := by simp [dn, hk]
      rw [e1, e2, hr]
      have : (dn h n : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast
      field_simp
    · have hle := Cst_le_Mst h hna ht
      rw [hC, mul_comm] at hle
      have : nm h n * r ≤ Mst h := Nat.le_of_mul_le_mul_right hle (by positivity)
      exact_mod_cast this
  · rw [treeG_other k (by tauto)]; trivial
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem guardsInt_st : GuardsInt (TA A) (Dst h) (Mst h) := by
  intro τ hτ
  obtain ⟨t, -, rfl⟩ := (mem_trans_iff h τ).mp hτ
  exact gint_treeG_st h _

end Proof
