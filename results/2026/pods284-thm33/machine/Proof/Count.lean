import Problem

/-!
# `Problem.count` as a weighted count of pivotal sets (Proposition 3.2)
-/

namespace Proof

open Problem

/-- Some homomorphism maps `Q` into `D`. -/
def SatD (Q : CQ) (D : Finset Fact) : Prop := ∃ h, IsHom Q D h

theorem SatD.mono {Q : CQ} {D D' : Finset Fact} (h : SatD Q D) (hD : D ⊆ D') : SatD Q D' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun a ha => hD (hg a ha)⟩

theorem answersFin_nonempty_iff (Q : CQ) (hQ : Q.Safe) (D : Finset Fact) :
    (answersFin Q D).Nonempty ↔ SatD Q D := by
  rw [← Finset.coe_nonempty, coe_answersFin Q hQ]
  constructor
  · rintro ⟨t, h, hh, -⟩
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨_, h, hh, rfl⟩

open Classical in
/-- The weighted number of sets `C ⊆ Dⁿ ∖ {f}` for which `f` is pivotal. -/
noncomputable def pivCount (Q : CQ) (Dn Dx : Finset Fact) (f : Fact) : ℕ :=
  ∑ C ∈ (Dn.erase f).powerset,
    if ¬ SatD Q (C ∪ Dx) ∧ SatD Q (insert f C ∪ Dx) then
      C.card.factorial * (Dn.card - C.card - 1).factorial else 0

open Classical in
theorem aggEval_eq (p : Param) (D : Finset Fact) :
    aggEval p.α p.τ p.Q D = if SatD p.Q D then p.α {p.c} else 0 := by
  classical
  unfold aggEval valueBag Param.τ
  rw [Multiset.map_const']
  by_cases h : SatD p.Q D
  · rw [if_pos h]
    have hne := (answersFin_nonempty_iff p.Q p.Q_safe D).2 h
    have hpos : 0 < (answersFin p.Q D).val.card := by
      rw [Finset.card_val]; exact hne.card_pos
    have := p.α_constPerSingleton p.c _ 1 hpos one_pos
    rw [this]
    rfl
  · rw [if_neg h]
    have hne : ¬ (answersFin p.Q D).Nonempty := fun h' =>
      h ((answersFin_nonempty_iff p.Q p.Q_safe D).1 h')
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simpa using p.α_empty

theorem count_eq (p : Param) (I : Instance) (hI : Valid p I) :
    count p I = pivCount p.Q I.endo.toFinset I.exo.toFinset I.fact := by
  classical
  unfold count
  rw [if_pos hI]
  set Dn := I.endo.toFinset
  set Dx := I.exo.toFinset
  set f := I.fact
  have ha := p.α_c_ne_zero
  have key : (Dn.card.factorial : ℚ) * shapleyValue p I / p.α {p.c} =
      ((pivCount p.Q Dn Dx f : ℕ) : ℚ) := by
    unfold shapleyValue shapleyAgg shapley pivCount
    rw [Finset.mul_sum, Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [aggEval_eq, aggEval_eq, aggEval_eq]
    have hmono : SatD p.Q (C ∪ Dx) → SatD p.Q (insert f C ∪ Dx) := fun h =>
      h.mono (Finset.union_subset_union (Finset.subset_insert _ _) le_rfl)
    have hfact : (Dn.card.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> first
      | (exfalso; tauto)
      | (field_simp; ring)
      | simp
  rw [key, Nat.floor_natCast]

end Proof
