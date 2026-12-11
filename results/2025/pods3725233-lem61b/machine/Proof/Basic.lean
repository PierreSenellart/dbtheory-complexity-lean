import Spec

namespace Problem

/-- Whether the constraint of entry `e` contributes to the constraint of `V`. -/
def Entry.hits {n : ℕ} (V : Finset (Fin n)) (e : Entry n) : Prop :=
  e.constraint.X ⊆ V ∧ ¬ e.constraint.Y ⊆ V

instance {n : ℕ} (V : Finset (Fin n)) (e : Entry n) : Decidable (e.hits V) := by
  unfold Entry.hits; infer_instance

/-- The value of the coordinate of an entry. -/
noncomputable def Entry.val {n : ℕ} (e : Entry n) : ℝ := (e.num : ℝ) / (e.den : ℝ)

/-- `L(V)`: the left-hand side of the constraint of `V`, as a list sum. -/
noncomputable def Lsum (I : Instance) (V : Finset (Fin I.n)) : ℝ :=
  (I.entries.map fun e => if e.hits V then e.val else 0).sum

theorem sum_filter_eq_Lsum (I : Instance) (V : Finset (Fin I.n)) (c : ℝ) :
    ∑ i ∈ Finset.univ.filter
        (fun i : Fin I.dc.length => (I.dc.get i).X ⊆ V ∧ ¬ (I.dc.get i).Y ⊆ V),
      (c • I.deltaHat) i = c * Lsum I V := by
  rw [Finset.sum_filter, Lsum, ← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  have hlen : I.dc.length = I.entries.length := by simp [Instance.dc]
  refine Fintype.sum_equiv (finCongr hlen) _ _ (fun i => ?_)
  have hg : I.dc.get i = I.entries[(i : ℕ)].constraint := by
    exact List.getElem_map ..
  have hd : I.deltaHat i = I.entries[(i : ℕ)].val := by
    simp [Instance.deltaHat, Entry.val]
  simp only [finCongr_apply, Fin.val_cast, Pi.smul_apply, smul_eq_mul, hg, hd, Entry.hits]
  split_ifs <;> simp

theorem deltaHat_nonneg (I : Instance) (i : Fin I.dc.length) : 0 ≤ I.deltaHat i := by
  unfold Instance.deltaHat; positivity

theorem smul_mem_Delta_iff (I : Instance) {c : ℝ} (hc : 0 ≤ c) :
    c • I.deltaHat ∈ Delta I.dc ↔ ∀ V : Finset (Fin I.n), V ≠ Finset.univ → 1 ≤ c * Lsum I V := by
  unfold Delta
  simp only [Set.mem_ofPred_eq, sum_filter_eq_Lsum]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun i => mul_nonneg hc (deltaHat_nonneg I i), h⟩

theorem mem_Delta_iff (I : Instance) :
    I.deltaHat ∈ Delta I.dc ↔ ∀ V : Finset (Fin I.n), V ≠ Finset.univ → 1 ≤ Lsum I V := by
  simpa using smul_mem_Delta_iff I (c := 1) zero_le_one

theorem not_mem_Delta_iff (I : Instance) :
    I.deltaHat ∉ Delta I.dc ↔ ∃ V : Finset (Fin I.n), V ≠ Finset.univ ∧ Lsum I V < 1 := by
  rw [mem_Delta_iff]; push Not; rfl

end Problem
