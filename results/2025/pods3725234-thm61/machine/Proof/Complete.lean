import Proof.Sound
import Proof.LP

/-!
# Completeness of the verifier

From a real counterfactual explanation `ȳ` we obtain a rational one `w / D` of small size, by
the cell linear program of `Proof.LP`. All numbers of the instance are cleared by the product `L`
of their denominators.
-/

namespace Proof

open Problem

/-- All numbers of an instance. -/
def allQ (I : Instance) : List ℚ := I.ell :: (I.x ++ (I.Spos ++ I.Sneg).flatten)

/-- The product of all denominators. -/
def Lof (I : Instance) : ℕ := ((allQ I).map Rat.den).prod

/-- The reference vectors: `x̄`, then `S⁺`, then `S⁻`. -/
def refs (I : Instance) : List (List ℚ) := I.x :: (I.Spos ++ I.Sneg)

/-- The scaled integer reference vectors. -/
def Xof (I : Instance) (r : Fin (refs I).length) (i : Fin I.x.length) : ℤ :=
  cl (Lof I) (((refs I).get r).getD i 0)

/-- The scaled radius. -/
def Λof (I : Instance) : ℤ := cl (Lof I) I.ell

/-- The bound on the entries of the linear program. -/
def Bof (I : Instance) : ℕ :=
  (∑ r, ∑ i, |Xof I r i|).toNat + (Λof I).natAbs

theorem intOK_iff {D : ℕ} {q : ℚ} : intOK D q = true ↔ ∃ z : ℤ, (D : ℚ) * q = z := by
  simp only [intOK, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨_, (Rat.intCast_num_of_den_eq_one h).symm⟩
  · rintro ⟨z, hz⟩
    rw [hz]
    exact Rat.den_intCast z

theorem intOK_of_dvd {D : ℕ} {q : ℚ} (h : q.den ∣ D) : intOK D q = true := by
  obtain ⟨m, hm⟩ := h
  rw [intOK_iff]
  refine ⟨m * q.num, ?_⟩
  rw [hm]
  push_cast
  rw [mul_comm (q.den : ℚ) m, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]

theorem intOK_mul {D : ℕ} {q : ℚ} (h : intOK D q = true) (S : ℕ) : intOK (D * S) q = true := by
  rw [intOK_iff] at h ⊢
  obtain ⟨z, hz⟩ := h
  refine ⟨S * z, ?_⟩
  push_cast
  rw [mul_comm (D : ℚ), mul_assoc, hz]

theorem intOK_zero (D : ℕ) : intOK D 0 = true := by simp [intOK]

theorem Lof_pos (I : Instance) : 0 < Lof I :=
  List.prod_pos fun d hd => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hd
    exact q.den_pos

theorem intOK_Lof {I : Instance} {q : ℚ} (hq : q ∈ allQ I) : intOK (Lof I) q = true :=
  intOK_of_dvd (List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩))

theorem mem_allQ_of_refs {I : Instance} {v : List ℚ} (hv : v ∈ refs I) {q : ℚ} (hq : q ∈ v) :
    q ∈ allQ I := by
  simp only [refs, List.mem_cons] at hv
  simp only [allQ, List.mem_cons, List.mem_append, List.mem_flatten]
  rcases hv with rfl | hv
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr ⟨v, List.mem_append.1 hv, hq⟩)

theorem intOK_refs {I : Instance} {v : List ℚ} (hv : v ∈ refs I) (S : ℕ) :
    ∀ q ∈ v, intOK (Lof I * S) q = true :=
  fun q hq => intOK_mul (intOK_Lof (mem_allQ_of_refs hv hq)) S

/-- The scaled distances are the linear program's distances. -/
theorem LPD_eq {I : Instance} (y : Fin I.x.length → ℝ) (r : Fin (refs I).length) :
    LP.D (Xof I) (fun i => (Lof I : ℝ) * y i) r =
      (Lof I : ℝ) * l1Dist y (toVec I.x.length ((refs I).get r)) := by
  unfold LP.D l1Dist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hok : intOK (Lof I) (((refs I).get r).getD i 0) = true := by
    rcases List.getD_mem_or ((refs I).get r) i 0 with h | h
    · exact intOK_Lof (mem_allQ_of_refs (List.get_mem _ _) h)
    · rw [h]; exact intOK_zero _
  rw [Xof, cl_eq_real hok, toVec_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]

theorem hB_of (I : Instance) (r : Fin (refs I).length) :
    ∑ i, |Xof I r i| + |Λof I| ≤ (Bof I : ℤ) := by
  unfold Bof
  push_cast
  have h1 : ∑ i, |Xof I r i| ≤ ∑ r, ∑ i, |Xof I r i| :=
    Finset.single_le_sum (f := fun r => ∑ i, |Xof I r i|)
      (fun r _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ r)
  have h2 : ∑ r, ∑ i, |Xof I r i| ≤ ((∑ r, ∑ i, |Xof I r i|).toNat : ℤ) := Int.self_le_toNat _
  linarith

/-- The real classification predicate. -/
def RF (n : ℕ) (Sp Sn : List (List ℚ)) (z : Fin n → ℝ) : Prop :=
  ∃ q ∈ toSet n Sn, ∀ p ∈ toSet n Sp, l1Dist z p ≤ l1Dist z q

theorem refs_get_zero (I : Instance) : (refs I).get ⟨0, by simp [refs]⟩ = I.x := rfl

theorem mem_refs_of_Spos {I : Instance} {v : List ℚ} (h : v ∈ I.Spos) : v ∈ refs I := by
  simp [refs, h]

theorem mem_refs_of_Sneg {I : Instance} {v : List ℚ} (h : v ∈ I.Sneg) : v ∈ refs I := by
  simp [refs, h]

/-- **The semantic part of completeness.** -/
theorem complete_sem {k : ℕ} (hk : Odd k) (I : Instance) (h : IsYes ⟨k, hk⟩ I) :
    ∃ (S : ℤ) (P : Fin I.x.length → ℤ), 0 < S ∧
      S ≤ LP.bnd I.x.length (refs I).length (Bof I) ∧
      (∀ i, |P i| ≤ LP.bnd I.x.length (refs I).length (Bof I)) ∧
      checkI k (I, (Lof I * S.toNat, List.ofFn P)) = true := by
  obtain ⟨⟨hn, hPl, hNl, hPn, hNn, hPk, hNk, hU, hell⟩, y, hy, hcf⟩ := h
  set n := I.x.length with hn_def
  change Fin n → ℝ at y
  change l1Dist (toVec n I.x) y ≤ I.ell at hy
  change ¬(knnPositive k (toSet n I.Spos) (toSet n I.Sneg) (toVec n I.x) ↔
    knnPositive k (toSet n I.Spos) (toSet n I.Sneg) y) at hcf
  change ∀ v ∈ I.Spos, v.length = n at hPl
  change ∀ v ∈ I.Sneg, v.length = n at hNl
  change k ≤ (toSet n I.Spos ∪ toSet n I.Sneg).ncard at hU
  -- disjointness
  have hdisj : ∀ v ∈ I.Spos, v ∉ I.Sneg := by
    intro v hvP hvN
    have hle := ncard_union_le_of_common hk hPn hNn hPl hNl hPk hNk hvP hvN
    have heq : (toSet n I.Spos ∪ toSet n I.Sneg).ncard = k := le_antisymm hle hU
    have hP := (ncard_toSet hPn hPl).trans hPk
    exact hcf ⟨fun _ => knnPositive_of_ncard_eq hk hP heq _,
      fun _ => knnPositive_of_ncard_eq hk hP heq _⟩
  have hPf := toSet_finite (n := n) I.Spos
  have hNf := toSet_finite (n := n) I.Sneg
  have hknn := knnPositive_iff hk hPf hNf ((ncard_toSet hPn hPl).trans hPk)
    ((ncard_toSet hNn hNl).trans hNk) (disjoint_toSet hPl hNl hdisj)
  have hRF : ¬(RF n I.Spos I.Sneg (toVec n I.x) ↔ RF n I.Spos I.Sneg y) := by
    unfold RF
    rw [← hknn, ← hknn]
    exact hcf
  -- the linear program
  set L := Lof I with hL
  have hLpos : 0 < L := Lof_pos I
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  set z : Fin n → ℝ := fun i => (L : ℝ) * y i with hz
  let r0 : Fin (refs I).length := ⟨0, by simp [refs]⟩
  have hball : LP.D (Xof I) z r0 ≤ Λof I := by
    rw [LPD_eq, refs_get_zero, Λof, cl_eq_real (intOK_Lof (by simp [allQ])), l1Dist_comm]
    exact mul_le_mul_of_nonneg_left hy hLR.le
  -- the comparisons
  obtain ⟨act, δ, hC, hfinal⟩ : ∃ (act : Fin (refs I).length → Fin (refs I).length → Bool)
      (δ : Bool), (∀ a b, act a b = true →
        if δ then LP.D (Xof I) z a < LP.D (Xof I) z b else LP.D (Xof I) z a ≤ LP.D (Xof I) z b) ∧
      ∀ y' : Fin n → ℝ, (∀ a b, act a b = true →
        if δ then LP.D (Xof I) (fun i => (L : ℝ) * y' i) a < LP.D (Xof I) (fun i => (L : ℝ) * y' i) b
        else LP.D (Xof I) (fun i => (L : ℝ) * y' i) a ≤ LP.D (Xof I) (fun i => (L : ℝ) * y' i) b) →
        ¬(RF n I.Spos I.Sneg (toVec n I.x) ↔ RF n I.Spos I.Sneg y') := by
    by_cases hRy : RF n I.Spos I.Sneg y
    · -- `f(ȳ) = 1`: compare every positive point with the farthest negative point `q₀`
      have hRx : ¬ RF n I.Spos I.Sneg (toVec n I.x) := fun h => hRF ⟨fun _ => hRy, fun _ => h⟩
      obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hq₀max⟩ := hRy
      obtain ⟨b₀, hb₀⟩ := List.mem_iff_get.1 (mem_refs_of_Sneg hq₀)
      refine ⟨fun a b => decide (b = b₀ ∧ (refs I).get a ∈ I.Spos), false, ?_, ?_⟩
      · intro a b hab
        simp only [decide_eq_true_eq] at hab
        obtain ⟨rfl, ha⟩ := hab
        simp only [Bool.false_eq_true, if_false]
        rw [LPD_eq, LPD_eq, hb₀]
        exact mul_le_mul_of_nonneg_left (hq₀max _ ⟨_, ha, rfl⟩) hLR.le
      · intro y' hy'
        refine fun hiff => hRx (hiff.2 ⟨_, ⟨q₀, hq₀, rfl⟩, ?_⟩)
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha⟩ := List.mem_iff_get.1 (mem_refs_of_Spos hp)
        have := hy' a b₀ (decide_eq_true ⟨rfl, ha ▸ hp⟩)
        simp only [Bool.false_eq_true, if_false] at this
        rw [LPD_eq, LPD_eq, ha, hb₀] at this
        exact le_of_mul_le_mul_left this hLR
    · -- `f(ȳ) = 0`: every negative point is strictly closer than the farthest positive point
      have hRx : RF n I.Spos I.Sneg (toVec n I.x) := by
        by_contra h
        exact hRF ⟨fun h' => absurd h' h, fun h' => absurd h' hRy⟩
      have hPne : I.Spos ≠ [] := by
        intro h
        rw [h] at hPk
        simp at hPk
        obtain ⟨j, rfl⟩ := hk
        omega
      obtain ⟨p₀, hp₀, hp₀max⟩ := Set.exists_max_image (toSet n I.Spos) (fun v => l1Dist y v) hPf
        (by
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hPne
          exact ⟨_, v, hv, rfl⟩)
      obtain ⟨p₁, hp₁, rfl⟩ := hp₀
      obtain ⟨b₀, hb₀⟩ := List.mem_iff_get.1 (mem_refs_of_Spos hp₁)
      have hlt : ∀ q ∈ I.Sneg, l1Dist y (toVec n q) < l1Dist y (toVec n p₁) := by
        intro q hq
        by_contra hge
        push Not at hge
        exact hRy ⟨_, ⟨q, hq, rfl⟩, fun p hp => (hp₀max p hp).trans hge⟩
      refine ⟨fun a b => decide (b = b₀ ∧ (refs I).get a ∈ I.Sneg), true, ?_, ?_⟩
      · intro a b hab
        simp only [decide_eq_true_eq] at hab
        obtain ⟨rfl, ha⟩ := hab
        simp only [if_true]
        rw [LPD_eq, LPD_eq, hb₀]
        exact mul_lt_mul_of_pos_left (hlt _ ha) hLR
      · intro y' hy'
        refine fun hiff => ?_
        obtain ⟨_, ⟨q, hq, rfl⟩, hqmax⟩ := hiff.1 hRx
        obtain ⟨a, ha⟩ := List.mem_iff_get.1 (mem_refs_of_Sneg hq)
        have := hy' a b₀ (decide_eq_true ⟨rfl, ha ▸ hq⟩)
        simp only [if_true] at this
        rw [LPD_eq, LPD_eq, ha, hb₀] at this
        have h1 := lt_of_mul_lt_mul_left this hLR.le
        have h2 := hqmax _ ⟨p₁, hp₁, rfl⟩
        linarith
  -- rounding
  obtain ⟨S, P, hS, hSb, hPb, hball', hC'⟩ :=
    LP.round (Xof I) r0 (Λof I) act δ (Bof I) (hB_of I) z hball hC
  refine ⟨S, P, hS, hSb, hPb, ?_⟩
  -- the certificate passes the check
  set D : ℕ := L * S.toNat with hD
  have hS' : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
    have : ((S.toNat : ℕ) : ℤ) = S := Int.toNat_of_nonneg hS.le
    exact_mod_cast this
  have hDpos : 0 < D := Nat.mul_pos hLpos (by omega)
  have hDR : (D : ℝ) = L * S := by rw [hD]; push_cast; rw [hS']
  set w : List ℤ := List.ofFn P with hw
  have hwl : w.length = n := by simp [hw, n]
  have hy' : yOf n D w = fun i => (P i : ℝ) / S / L := by
    funext i
    have hi : i.1 < (List.ofFn P).length := by simp [n]
    simp only [yOf, hw, List.getD_eq_getElem _ _ hi, List.getElem_ofFn, hDR]
    rw [div_div, mul_comm (L : ℝ)]
  have hz' : (fun i => (L : ℝ) * yOf n D w i) = fun i => (P i : ℝ) / S := by
    funext i
    rw [hy']
    field_simp
  have hok : ∀ q ∈ allQ I, intOK D q = true := fun q hq => intOK_mul (intOK_Lof hq) _
  simp only [checkI, check, Spec.toData, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨?_, hDpos, decide_eq_true hwl, ?_, ?_, ?_⟩
  · exact (wfB_iff k _).2 ⟨hn, hPl, hNl, hPn, hNn, hPk, hNk, hdisj, by exact_mod_cast hell⟩
  · refine (denOK_iff _ _).2 ⟨fun v hv q hq => hok q ?_, fun v hv q hq => hok q ?_,
      fun q hq => hok q ?_, hok _ (by simp [allQ])⟩
    · exact mem_allQ_of_refs (mem_refs_of_Spos hv) hq
    · exact mem_allQ_of_refs (mem_refs_of_Sneg hv) hq
    · exact mem_allQ_of_refs (by simp [refs]) hq
  · have hx := dist_eq (n := n) hDpos hwl rfl (fun q hq => hok q (mem_allQ_of_refs
      (by simp [refs]) hq))
    have hb2 := hball'
    rw [← hz', LPD_eq, refs_get_zero] at hb2
    rw [Λof, cl_eq_real (intOK_Lof (by simp [allQ]))] at hb2
    have hb3 : l1Dist (yOf n D w) (toVec n I.x) ≤ I.ell := le_of_mul_le_mul_left hb2 hLR
    have : (dist D w I.x : ℝ) ≤ (cl D I.ell : ℝ) := by
      rw [hx, cl_eq_real (hok _ (by simp [allQ]))]
      exact mul_le_mul_of_nonneg_left hb3 (Nat.cast_nonneg _)
    exact decide_eq_true (by exact_mod_cast this)
  · have hall : ∀ v ∈ I.Spos ++ I.Sneg, v.length = n ∧ ∀ q ∈ v, intOK D q = true := by
      intro v hv
      rcases List.mem_append.1 hv with hv' | hv'
      · exact ⟨hPl v hv', fun q hq => hok q (mem_allQ_of_refs (mem_refs_of_Spos hv') hq)⟩
      · exact ⟨hNl v hv', fun q hq => hok q (mem_allQ_of_refs (mem_refs_of_Sneg hv') hq)⟩
    have hFy := F_iff (n := n) hDpos (Sp := I.Spos) (Sn := I.Sneg) (w := w) (y := yOf n D w)
      fun v hv => dist_eq hDpos hwl (hall v hv).1 (hall v hv).2
    have hFx := F_iff (n := n) hDpos (Sp := I.Spos) (Sn := I.Sneg) (w := I.x.map (cl D))
      (y := toVec n I.x) fun v hv => by
        rw [← yOf_map_cl hDpos (fun q hq => hok q (mem_allQ_of_refs (by simp [refs]) hq))]
        exact dist_eq hDpos (by simp [n]) (hall v hv).1 (hall v hv).2
    have hfin := hfinal (yOf n D w) (by rw [hz']; exact hC')
    intro hFeq
    apply hfin
    unfold RF
    rw [← hFx, ← hFy, hFeq]

end Proof
