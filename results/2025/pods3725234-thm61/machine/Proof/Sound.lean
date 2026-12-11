import Proof.Verifier
import Proof.Knn

/-!
# Soundness of the verifier, and the meaning of its distances
-/

namespace Proof

open Problem

theorem cl_eq {D : ℕ} {q : ℚ} (h : intOK D q = true) : ((cl D q : ℤ) : ℚ) = D * q := by
  simp only [intOK, decide_eq_true_eq] at h
  exact Rat.intCast_num_of_den_eq_one h

theorem cl_eq_real {D : ℕ} {q : ℚ} (h : intOK D q = true) :
    ((cl D q : ℤ) : ℝ) = D * (q : ℝ) := by
  have := congrArg (fun r : ℚ => (r : ℝ)) (cl_eq h)
  push_cast at this
  exact this

theorem cl_zero (D : ℕ) : cl D 0 = 0 := by simp [cl]

theorem sum_map_zip {α β M : Type*} [AddCommMonoid M] (f : α × β → M) (d₁ : α) (d₂ : β) :
    ∀ (n : ℕ) (l₁ : List α) (l₂ : List β), l₁.length = n → l₂.length = n →
      ((l₁.zip l₂).map f).sum = ∑ i : Fin n, f (l₁.getD i d₁, l₂.getD i d₂)
  | 0, [], [], _, _ => by simp
  | n + 1, a :: l₁, b :: l₂, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    rw [Fin.sum_univ_succ]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.val_zero, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ]
    rw [sum_map_zip f d₁ d₂ n l₁ l₂ h₁ h₂]

/-- The rational point `w / D`. -/
noncomputable def yOf (n D : ℕ) (w : List ℤ) : Fin n → ℝ := fun i => ((w.getD i 0 : ℤ) : ℝ) / D

theorem dist_eq {n D : ℕ} (hD : 0 < D) {w : List ℤ} {v : List ℚ} (hw : w.length = n)
    (hv : v.length = n) (hok : ∀ q ∈ v, intOK D q = true) :
    (dist D w v : ℝ) = D * l1Dist (yOf n D w) (toVec n v) := by
  unfold dist l1Dist
  rw [sum_map_zip _ 0 0 n w v hw hv]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hq : intOK D (v.getD i 0) = true := by
    rcases List.getD_mem_or v i 0 with h | h
    · exact hok _ h
    · rw [h]; simp [intOK]
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, cl_eq_real hq, yOf, toVec_apply,
    ← abs_of_pos hDr, ← abs_mul, abs_of_pos hDr, mul_sub, mul_div_cancel₀ _ hDr.ne']

theorem yOf_map_cl {n D : ℕ} (hD : 0 < D) {x : List ℚ} (hok : ∀ q ∈ x, intOK D q = true) :
    yOf n D (x.map (cl D)) = toVec n x := by
  funext i
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hq : intOK D (x.getD i 0) = true := by
    rcases List.getD_mem_or x i 0 with h | h
    · exact hok _ h
    · rw [h]; simp [intOK]
  rw [yOf, toVec_apply, ← cl_zero D, List.getD_map, cl_eq_real hq, mul_div_cancel_left₀ _ hDr.ne']

theorem F_iff {n D : ℕ} (hD : 0 < D) {Sp Sn : List (List ℚ)} {w : List ℤ} {y : Fin n → ℝ}
    (hdist : ∀ v ∈ Sp ++ Sn, (dist D w v : ℝ) = D * l1Dist y (toVec n v)) :
    F Sp Sn D w = true ↔ ∃ q ∈ toSet n Sn, ∀ p ∈ toSet n Sp, l1Dist y p ≤ l1Dist y q := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [F, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨toVec n q, ⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h1 := h p hp
    have h2 : (dist D w p : ℝ) ≤ dist D w q := by exact_mod_cast h1
    rw [hdist p (List.mem_append_left _ hp), hdist q (List.mem_append_right _ hq)] at h2
    exact le_of_mul_le_mul_left h2 hDr
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    refine ⟨q, hq, fun p hp => ?_⟩
    have h1 := h _ ⟨p, hp, rfl⟩
    have h2 : (dist D w p : ℝ) ≤ dist D w q := by
      rw [hdist p (List.mem_append_left _ hp), hdist q (List.mem_append_right _ hq)]
      exact mul_le_mul_of_nonneg_left h1 hDr.le
    exact_mod_cast h2

theorem l1Dist_comm {n : ℕ} (u v : Fin n → ℝ) : l1Dist u v = l1Dist v u := by
  unfold l1Dist
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

/-- The facts recorded by `wfB`. -/
theorem wfB_iff (k : ℕ) (d : Data) :
    wfB k d = true ↔
      0 < d.2.2.1.length ∧ (∀ v ∈ d.1, v.length = d.2.2.1.length) ∧
      (∀ v ∈ d.2.1, v.length = d.2.2.1.length) ∧ d.1.Nodup ∧ d.2.1.Nodup ∧
      d.1.length = (k + 1) / 2 ∧ d.2.1.length = (k + 1) / 2 ∧ (∀ v ∈ d.1, v ∉ d.2.1) ∧
      0 < d.2.2.2 := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.any_eq_false]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun v hv hvN => h8 v hv v hvN rfl, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun v hv u hu huv => h8 v hv (huv ▸ hu), h9⟩

theorem denOK_iff (d : Data) (D : ℕ) :
    denOK d D = true ↔ (∀ v ∈ d.1, ∀ q ∈ v, intOK D q = true) ∧
      (∀ v ∈ d.2.1, ∀ q ∈ v, intOK D q = true) ∧ (∀ q ∈ d.2.2.1, intOK D q = true) ∧
      intOK D d.2.2.2 = true := by
  simp only [denOK, Bool.and_eq_true, List.all_eq_true]

/-- **Soundness of the verifier.** -/
theorem sound {k : ℕ} (hk : Odd k) (I : Instance) (c : Cert) (h : checkI k (I, c) = true) :
    IsYes ⟨k, hk⟩ I := by
  obtain ⟨D, w⟩ := c
  simp only [checkI, check, Spec.toData, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  obtain ⟨hwf, hD, hwl, hden, hball, hF⟩ := h
  rw [wfB_iff] at hwf
  rw [denOK_iff] at hden
  obtain ⟨hn, hPl, hNl, hPn, hNn, hPk, hNk, hdisj, hell⟩ := hwf
  obtain ⟨hdP, hdN, hdx, hdl⟩ := hden
  simp only at hn hPl hNl hPn hNn hPk hNk hdisj hell hdP hdN hdx hdl hwl hball hF
  have hwl' : w.length = I.x.length := of_decide_eq_true hwl
  have hball' : ((dist D w I.x : ℕ) : ℤ) ≤ cl D I.ell := of_decide_eq_true hball
  set n := I.x.length with hn_def
  have hPf := toSet_finite (n := n) I.Spos
  have hNf := toSet_finite (n := n) I.Sneg
  have hPc := ncard_toSet hPn hPl
  have hNc := ncard_toSet hNn hNl
  have hdj := disjoint_toSet hPl hNl hdisj
  have hU : (toSet n I.Spos ∪ toSet n I.Sneg).ncard = k + 1 := by
    rw [Set.ncard_union_eq hdj hPf hNf, hPc, hNc, hPk, hNk, ← two_mul, odd_two_mul_half hk]
  refine ⟨⟨hn, hPl, hNl, hPn, hNn, hPk, hNk, by change k ≤ (toSet n I.Spos ∪ toSet n I.Sneg).ncard; omega, by exact_mod_cast hell⟩,
    yOf n D w, ?_, ?_⟩
  · have hdx' := dist_eq (n := n) hD hwl' rfl hdx
    have hb : (dist D w I.x : ℝ) ≤ (cl D I.ell : ℝ) := by exact_mod_cast hball'
    rw [hdx', cl_eq_real hdl] at hb
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    show l1Dist (toVec n I.x) (yOf n D w) ≤ I.ell
    rw [l1Dist_comm]
    exact le_of_mul_le_mul_left hb hDr
  · have hall : ∀ v ∈ I.Spos ++ I.Sneg, v.length = n ∧ ∀ q ∈ v, intOK D q = true := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact ⟨hPl v hv, hdP v hv⟩
      · exact ⟨hNl v hv, hdN v hv⟩
    have hFy := F_iff (n := n) hD (Sp := I.Spos) (Sn := I.Sneg) (w := w) (y := yOf n D w)
      fun v hv => dist_eq hD hwl' (hall v hv).1 (hall v hv).2
    have hFx := F_iff (n := n) hD (Sp := I.Spos) (Sn := I.Sneg) (w := I.x.map (cl D))
      (y := toVec n I.x) fun v hv => by
        rw [← yOf_map_cl hD hdx]
        exact dist_eq hD (by simp [n]) (hall v hv).1 (hall v hv).2
    have hk1 := knnPositive_iff hk hPf hNf (hPc.trans hPk) (hNc.trans hNk) hdj
    show ¬(knnPositive k (toSet n I.Spos) (toSet n I.Sneg) (toVec n I.x) ↔
      knnPositive k (toSet n I.Spos) (toSet n I.Sneg) (yOf n D w))
    rw [hk1, hk1, ← hFx, ← hFy]
    intro hiff
    exact hF (Bool.eq_iff_iff.2 hiff)

end Proof
