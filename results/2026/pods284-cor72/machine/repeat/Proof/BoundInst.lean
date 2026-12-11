import Proof.Bound

/-!
# The bit-length bound for the queried instances
-/

namespace Problem

open Finset Cslib.Logic.PL

/-- A bound on the absolute values of the constants. -/
def Vmax (φ : CNF ℕ) (N : ℕ) : ℕ := 4 * (φ.vars.sum + φ.length + N) + 8

/-- A bound on the number of endogenous facts and of edges. -/
def Lmax (φ : CNF ℕ) (N : ℕ) : ℕ :=
  (xsOf φ).length + (ybOf φ).length + (gEdges φ).length + N + 1

/-- The number of bits read per value. -/
def bitsPer (φ : CNF ℕ) (N : ℕ) : ℕ := bitBound (Lmax φ N) (Lmax φ N) (Vmax φ N + 1).size

theorem valBound_nat {φ : CNF ℕ} {N v : ℕ} (hv : v ∈ φ.vars) (a : ℕ) (ha : a ≤ 4) :
    IsInt (((4 * v + a : ℕ) : ℚ)) ∧ |(((4 * v + a : ℕ) : ℚ))| ≤ Vmax φ N := by
  refine ⟨IsInt.natCast _, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have := List.le_sum_of_mem hv
  unfold Vmax
  exact_mod_cast (by omega : 4 * v + a ≤ 4 * (φ.vars.sum + φ.length + N) + 8)

theorem valBound_nat3 {φ : CNF ℕ} {N v : ℕ} (hv : v ∈ φ.vars) (a : ℕ) (ha : a ≤ 3) :
    IsInt (((3 * v + a : ℕ) : ℚ)) ∧ |(((3 * v + a : ℕ) : ℚ))| ≤ Vmax φ N := by
  refine ⟨IsInt.natCast _, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have := List.le_sum_of_mem hv
  unfold Vmax
  exact_mod_cast (by omega : 3 * v + a ≤ 4 * (φ.vars.sum + φ.length + N) + 8)

theorem edge_vals {φ : CNF ℕ} {N r : ℕ} (hr : r ≤ N) {e : ℚ × ℚ} (he : e ∈ edgesOf φ r) :
    (IsInt e.1 ∧ |e.1| ≤ Vmax φ N) ∧ (IsInt e.2 ∧ |e.2| ≤ Vmax φ N) := by
  have h0 : IsInt (0 : ℚ) ∧ |(0 : ℚ)| ≤ Vmax φ N := ⟨IsInt.zero, by simp⟩
  have hx : ∀ u ∈ xsOf φ, IsInt u ∧ |u| ≤ Vmax φ N := by
    intro u hu
    simp only [xsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨v, hv, h | h | h⟩ := hu <;> subst h
    · exact valBound_nat3 hv 1 (by norm_num)
    · exact valBound_nat3 hv 2 (by norm_num)
    · exact valBound_nat3 hv 3 (by norm_num)
  have hy : ∀ w ∈ ybOf φ, IsInt w ∧ |w| ≤ Vmax φ N := by
    intro w hw
    simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hw
    rcases hw with ⟨v, hv, h | h | h⟩ | ⟨cj, hcj, h⟩ <;> subst h
    · exact valBound_nat hv 1 (by norm_num)
    · exact valBound_nat hv 2 (by norm_num)
    · exact valBound_nat hv 3 (by norm_num)
    · refine ⟨IsInt.natCast _, ?_⟩
      rw [cv, abs_of_nonneg (by positivity)]
      have := (List.mk_mem_zipIdx_iff_getElem?.1 hcj)
      have hj : cj.2 < φ.length := by
        by_contra hj
        rw [List.getElem?_eq_none (not_lt.1 hj)] at this
        exact absurd this (by simp)
      unfold Vmax
      exact_mod_cast (by omega : 4 * cj.2 + 4 ≤ 4 * (φ.vars.sum + φ.length + N) + 8)
  have hb : ∀ w ∈ fbOf r, IsInt w ∧ |w| ≤ Vmax φ N := by
    intro w hw
    simp only [fbOf, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨⟨-((i + 1 : ℕ) : ℤ), by simp [fbv]⟩, ?_⟩
    rw [fbv, abs_neg, abs_of_nonneg (by positivity)]
    unfold Vmax
    exact_mod_cast (by omega : i + 1 ≤ 4 * (φ.vars.sum + φ.length + N) + 8)
  simp only [edgesOf, List.mem_append, List.mem_map] at he
  rcases he with (⟨u, hu, rfl⟩ | he) | ⟨w, hw, rfl⟩
  · exact ⟨hx u hu, h0⟩
  · exact ⟨hx _ (gEdges_mem he).1, hy _ (gEdges_mem he).2⟩
  · exact ⟨h0, hb w hw⟩

theorem bag_bound {P : Param} (pt : Pattern P.query) {φ : CNF ℕ} {N r : ℕ} (hr : r ≤ N)
    {E : Finset Fact} (hE : E ⊆ (cnfInput φ r).db pt) :
    (P.bag E).card ≤ (edgesOf φ r).length ∧
      ∀ b ∈ P.bag E, IsInt b ∧ |b| ≤ Vmax φ N := by
  have hsub := (cnfInput φ r).answers_subset P pt hE
  constructor
  · rw [Param.bag, Multiset.card_map, Finset.card_val]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    exact List.toFinset_card_le _
  · intro b hb
    simp only [Param.bag, Multiset.mem_map, Finset.mem_val] at hb
    obtain ⟨t, ht, rfl⟩ := hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hsub ht)
    have he' := edge_vals hr (List.mem_toFinset.1 he)
    rw [List.getD_eq_getElem _ _ (by simpa using P.idx_lt), List.getElem_map]
    simp only [Pattern.g]
    split_ifs
    · exact he'.1
    · exact he'.2
    · exact ⟨IsInt.zero, by simp⟩

theorem card_endo_le {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) {N r : ℕ} (hr : r ≤ N) :
    ((cnfInput φ r).inst pt).endo.toFinset.card ≤ Lmax φ N := by
  refine (List.toFinset_card_le _).trans ?_
  simp [BInput.inst, cnfInput, fbOf, Lmax]
  omega

theorem length_edges_le (φ : CNF ℕ) {N r : ℕ} (hr : r ≤ N) : (edgesOf φ r).length ≤ Lmax φ N := by
  simp [edgesOf, fbOf, Lmax]
  omega

/-- **The bit-length bound.** -/
theorem count_qInst_lt {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) {N r : ℕ} (hr : r ≤ N)
    (s : Bool) : count P (qInst pt φ r s) < 2 ^ bitsPer φ N := by
  set I := (cnfInput φ r).inst pt
  have hf : I.fact ∈ I.endo.toFinset := List.mem_toFinset.2 (cnfInput_valid pt φ r).2.2
  have hbag : ∀ E ⊆ I.endo.toFinset ∪ I.exo.toFinset,
      (P.bag E).card ≤ (edgesOf φ r).length ∧ ∀ b ∈ P.bag E, IsInt b ∧ |b| ≤ Vmax φ N := by
    intro E hE
    refine bag_bound pt hr (hE.trans ?_)
    intro F hF
    simp only [BInput.db, List.mem_toFinset, List.mem_append, Finset.mem_union] at hF ⊢
    exact hF
  obtain ⟨hint, habs⟩ := shapley_bound P _ _ hf _ _ hbag
  obtain ⟨hint', habs'⟩ := boolShapley_bound P I.endo.toFinset I.exo.toFinset hf
  have hmono : bitBound I.endo.toFinset.card (edgesOf φ r).length (Vmax φ N + 1).size ≤
      bitsPer φ N :=
    bitBound_mono (card_endo_le pt φ hr) (length_edges_le φ hr) le_rfl
  rw [count, if_pos (qInst_valid pt φ r s)]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) hmono)
  cases s
  · simp only [qInst, Bool.false_eq_true, if_false]
    refine encodeRat_lt _ _ _ (Vmax φ N + 1) hint (habs.trans ?_)
    gcongr; push_cast; linarith
  · simp only [qInst, if_true]
    have heq := shapleyOf_shift_sub P I
    have hS : P.shapley (shiftInst P I).endo.toFinset (shiftInst P I).exo.toFinset
        (shiftInst P I).fact = P.shapley I.endo.toFinset I.exo.toFinset I.fact +
          P.boolShapley I.endo.toFinset I.exo.toFinset I.fact := by
      simp only [shapleyOf] at heq; linarith
    rw [hS]
    refine encodeRat_lt _ _ _ (Vmax φ N + 1) ?_ ?_
    · rw [add_mul]
      refine IsInt.add hint ?_
      have : P.boolShapley I.endo.toFinset I.exo.toFinset I.fact *
          ((I.endo.toFinset.card.factorial * (2 * (edgesOf φ r).length.factorial) : ℕ) : ℚ) =
          (P.boolShapley I.endo.toFinset I.exo.toFinset I.fact *
            (I.endo.toFinset.card.factorial : ℕ)) * ((2 * (edgesOf φ r).length.factorial : ℕ) : ℚ) := by
        push_cast; ring
      rw [this]
      exact IsInt.mul hint' (IsInt.natCast _)
    · calc _ ≤ |P.shapley I.endo.toFinset I.exo.toFinset I.fact| +
            |P.boolShapley I.endo.toFinset I.exo.toFinset I.fact| := abs_add_le _ _
        _ ≤ 2 ^ I.endo.toFinset.card * (2 * Vmax φ N) + 2 ^ I.endo.toFinset.card * 1 :=
          add_le_add habs habs'
        _ ≤ 2 ^ I.endo.toFinset.card * (2 * ((Vmax φ N + 1 : ℕ) : ℚ)) := by
          push_cast; nlinarith [pow_pos (two_pos : (0 : ℚ) < 2) I.endo.toFinset.card]

end Problem
