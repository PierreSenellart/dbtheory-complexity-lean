import Proof.Reduction
import Proof.Abstract

namespace Proof.Red

open Problem

theorem mem_eps {k : ℕ} {ε : ℚ} (h : ε ∈ eps k) : 0 < ε ∧ ε ≤ 1 / 4 := by
  unfold eps at h
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 h
  have hm : (0:ℚ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem eps_nodup (k : ℕ) : (eps k).Nodup := by
  unfold eps
  refine (List.nodup_range).map ?_
  intro a b h
  have ha : (0:ℚ) < (a:ℚ) + 4 := by positivity
  have hb : (0:ℚ) < (b:ℚ) + 4 := by positivity
  simp only [one_div, inv_inj] at h
  exact_mod_cast (add_right_cancel h)

theorem length_eps (k : ℕ) : (eps k).length = (k + 1) / 2 := by
  simp [eps]

theorem quarter_mem_eps {k : ℕ} (hk : 0 < k) : (1 / 4 : ℚ) ∈ eps k := by
  unfold eps
  refine List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by norm_num⟩

/-! ### Coordinates -/

theorem toVec_map {L : List ℕ} {n : ℕ} (hn : n = L.length) (f : ℕ → ℚ) (i : Fin n) :
    toVec n (L.map f) i = ((f (L.getD i 0) : ℚ) : ℝ) := by
  have hi : i.val < L.length := hn ▸ i.isLt
  unfold toVec
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem exists_index {L : List ℕ} {n : ℕ} (hn : n = L.length) {a : ℕ} (ha : a ∈ L) :
    ∃ i : Fin n, L.getD i 0 = a := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  exact ⟨⟨j, hn ▸ hj⟩, List.getD_eq_getElem _ _ hj⟩

theorem index_inj {L : List ℕ} (hL : L.Nodup) {n : ℕ} (hn : n = L.length) {i j : Fin n}
    (h : L.getD i 0 = L.getD j 0) : i = j := by
  have hi : i.val < L.length := hn ▸ i.isLt
  have hj : j.val < L.length := hn ▸ j.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact Fin.ext ((hL.getElem_inj_iff).1 h)

theorem getD_mem {L : List ℕ} {n : ℕ} (hn : n = L.length) (i : Fin n) : L.getD i 0 ∈ L := by
  have hi : i.val < L.length := hn ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-! ### The positive and negative examples -/

def Spos (k : ℕ) (L : List ℕ) (E : List (ℕ × ℕ)) : Finset (List ℚ) :=
  (E.flatMap (fun e => posBlock k (L, e))).toFinset

def Sneg (k : ℕ) (L : List ℕ) (E : List (ℕ × ℕ)) : Finset (List ℚ) :=
  (E.flatMap (fun e => negBlock k (L, e))).toFinset

theorem mem_Spos {k : ℕ} {L : List ℕ} {E : List (ℕ × ℕ)} {c : List ℚ} :
    c ∈ Spos k L E ↔ ∃ e ∈ E, ∃ ε ∈ eps k, c = posVec L e.1 e.2 ε ∨ c = posVec L e.2 e.1 ε := by
  simp [Spos, posBlock, List.mem_flatMap]

theorem mem_Sneg {k : ℕ} {L : List ℕ} {E : List (ℕ × ℕ)} {c : List ℚ} :
    c ∈ Sneg k L E ↔ ∃ e ∈ E, ∃ ε ∈ eps k, c = negVec L e ε := by
  simp [Sneg, negBlock, List.mem_flatMap, eq_comm]


/-- Left inverse of the guards: adds `1` to every coordinate in `(0,1)`. -/
def lift (v : List ℚ) : List ℚ := v.map (fun r => if 0 < r ∧ r < 1 then r + 1 else r)

theorem lift_posVec {L : List ℕ} {a b : ℕ} {ε : ℚ} (hε : 0 < ε ∧ ε ≤ 1 / 4) :
    lift (posVec L a b ε) = L.map (fun w => if w = a ∨ w = b then 1 + ε else 0) := by
  unfold lift posVec
  rw [List.map_map]
  refine List.map_congr_left (fun w _ => ?_)
  have h1 : ε < 1 := by linarith
  by_cases hwa : w = a
  · simp only [Function.comp_apply, hwa, ite_true, true_or, hε.1, h1, and_self]
    ring
  · by_cases hwb : w = b
    · have : ¬ (0 < 1 + ε ∧ 1 + ε < 1) := fun h => by linarith [h.2]
      simp only [Function.comp_apply, if_neg hwa, if_pos hwb, if_pos (Or.inr hwb : w = a ∨ w = b)]
      rw [if_neg this]
    · simp [hwa, hwb]

theorem negVec_inj {L : List ℕ} {e : ℕ × ℕ} (he : e.1 ∈ L) : Function.Injective (negVec L e) := by
  intro ε ε' h
  unfold negVec at h
  have := (List.map_inj_left.1 h) e.1 he
  simpa using this

theorem posVec_inj {L : List ℕ} {a b : ℕ} (ha : a ∈ L) : Function.Injective (posVec L a b) := by
  intro ε ε' h
  unfold posVec at h
  have := (List.map_inj_left.1 h) a ha
  simpa using this

section
variable {k p n : ℕ} {L : List ℕ} {E : List (ℕ × ℕ)}

theorem dsum_posVec_lt (hp : 0 < p) (hn : n = L.length) {a b : ℕ} (ha : a ∈ L) {ε : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (z : Fin n → ℝ) (hz : ∀ i : Fin n, L.getD i 0 = a → z i = 0) :
    dsum p n z (posVec L a b ε) <
      dsum p n z (L.map (fun w => if w = a ∨ w = b then 1 + ε else 0)) := by
  unfold dsum
  obtain ⟨i₀, hi₀⟩ := exists_index hn ha
  have hεr : (0:ℝ) < (ε:ℝ) := by exact_mod_cast hε.1
  have key : |(0:ℝ) - (ε:ℝ)| ^ p < |(0:ℝ) - ((1 + ε : ℚ) : ℝ)| ^ p := by
    push_cast
    rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hεr, abs_of_pos (by linarith)]
    exact pow_lt_pow_left₀ (by linarith) hεr.le hp.ne'
  apply Finset.sum_lt_sum
  · intro i _
    unfold posVec
    rw [toVec_map hn, toVec_map hn]
    by_cases hwa : L.getD i 0 = a
    · rw [hz i hwa]
      simp only [hwa, ite_true, true_or]
      exact key.le
    · rw [if_neg hwa]
      by_cases hwb : L.getD i 0 = b
      · rw [if_pos hwb, if_pos (Or.inr hwb)]
      · rw [if_neg hwb, if_neg (by tauto)]
  · refine ⟨i₀, Finset.mem_univ _, ?_⟩
    unfold posVec
    rw [toVec_map hn, toVec_map hn, hz i₀ hi₀]
    simp only [hi₀, ite_true, true_or]
    exact key

theorem dsum_neg_le (hp : 0 < p) (hL : L.Nodup) (hn : n = L.length) (e : ℕ × ℕ) {ε : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1 / 4) :
    dsum p n (toVec n (negVec L e (1 / 4))) (negVec L e ε) ≤ 1 / 2 := by
  classical
  unfold dsum negVec
  have hεr : (0:ℝ) < (ε:ℝ) := by exact_mod_cast hε.1
  have hεr' : (ε:ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hε.2
    push_cast at this
    exact this
  let P : Fin n → Prop := fun i => L.getD i 0 = e.1 ∨ L.getD i 0 = e.2
  have hcard : (Finset.univ.filter P).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun i => L.getD i 0) (t := {e.1, e.2})
      ?_ ?_) (Finset.card_le_two)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at hi
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact hi
    · intro i _ j _ h
      exact index_inj hL hn h
  calc (∑ i, |toVec n (L.map fun w => if w = e.1 ∨ w = e.2 then 1 + 1 / 4 else 0) i -
          toVec n (L.map fun w => if w = e.1 ∨ w = e.2 then 1 + ε else 0) i| ^ p)
      ≤ ∑ i, if P i then (1 / 4 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        rw [toVec_map hn, toVec_map hn]
        by_cases hP : P i
        · simp only [P] at hP
          simp only [hP, ite_true, P]
          push_cast
          have h1 : |(1 + 1 / 4 : ℝ) - (1 + (ε:ℝ))| ≤ 1 / 4 := by
            rw [abs_le]; constructor <;> linarith
          calc |(1 + 1 / 4 : ℝ) - (1 + (ε:ℝ))| ^ p ≤ (1 / 4 : ℝ) ^ p :=
                pow_le_pow_left₀ (abs_nonneg _) h1 p
            _ ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) hp.ne'
        · simp only [P] at hP
          simp only [hP, ite_false, P]
          simp [hp.ne']
    _ = ∑ i ∈ Finset.univ.filter P, (1 / 4 : ℝ) := (Finset.sum_filter _ _).symm
    _ = (Finset.univ.filter P).card * (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 / 4 : ℝ) := by
        gcongr
        exact_mod_cast hcard
    _ = 1 / 2 := by norm_num

theorem one_le_dsum_pos (hp : 0 < p) (hn : n = L.length) {e : ℕ × ℕ}
    (he : e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) (a b : ℕ) {ε : ℚ} (hε : 0 < ε ∧ ε ≤ 1 / 4) :
    1 ≤ dsum p n (toVec n (negVec L e (1 / 4))) (posVec L a b ε) := by
  obtain ⟨w, hwL, hwe, hwb⟩ : ∃ w, w ∈ L ∧ (w = e.1 ∨ w = e.2) ∧ w ≠ b := by
    by_cases h : e.1 = b
    · exact ⟨e.2, he.2.1, Or.inr rfl, fun h' => he.2.2 (h.trans h'.symm)⟩
    · exact ⟨e.1, he.1, Or.inl rfl, h⟩
  obtain ⟨i, hi⟩ := exists_index hn hwL
  unfold dsum
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => pow_nonneg (abs_nonneg _) p)
    (Finset.mem_univ i))
  unfold negVec posVec
  rw [toVec_map hn, toVec_map hn, hi]
  simp only [hwe, ite_true, hwb, ite_false]
  apply one_le_pow₀
  have hεr : (0:ℝ) < (ε:ℝ) := by exact_mod_cast hε.1
  have hεr' : (ε:ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hε.2
    push_cast at this
    exact this
  by_cases hwa : w = a
  · simp only [hwa, ite_true]
    push_cast
    rw [le_abs]; left; linarith
  · simp only [hwa, ite_false]
    push_cast
    rw [le_abs]; left; linarith

end

end Proof.Red
