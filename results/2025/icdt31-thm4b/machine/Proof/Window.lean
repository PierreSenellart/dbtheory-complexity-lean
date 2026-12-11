import Mathlib

/-!
# Bounded windows for unit-step paths

A graph on `V × ℤ` whose edges change the time by at most one, and which is invariant under
time shifts beyond `R` (and below `L`), has the following property: a shortest path from a node
with time in `[L, R]` to a target set (also shift invariant) has all its times in
`[L - N(N+1), R + N(N+1)]`, where `N` bounds the number of vertices. This is the loop-removal
argument of Lemma 22 of the full version of the paper.
-/

namespace Proof.Window

variable {V : Type} (E : V × ℤ → V × ℤ → Prop) (B : V × ℤ → Prop)

/-- A path of length `n`, as a function. -/
def IsPath (p : ℕ → V × ℤ) (n : ℕ) : Prop := ∀ i < n, E (p i) (p (i + 1))

/-- Shift a node in time. -/
def sh (d : ℤ) (x : V × ℤ) : V × ℤ := (x.1, x.2 + d)

variable {E B}

/-- Discrete intermediate values along a unit-step path. -/
theorem ivt (hunit : ∀ x y, E x y → y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1) {p : ℕ → V × ℤ} {n : ℕ}
    (hp : IsPath E p n) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {h : ℤ}
    (h1 : (p a).2 ≤ h) (h2 : h ≤ (p b).2) : ∃ c, a ≤ c ∧ c ≤ b ∧ (p c).2 = h := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm h1 h2⟩
  | succ b hab ih =>
    by_cases hb : h ≤ (p b).2
    · obtain ⟨c, hc1, hc2, hc3⟩ := ih (by omega) hb
      exact ⟨c, hc1, by omega, hc3⟩
    · have := hunit _ _ (hp b (by omega))
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

theorem ivt' (hunit : ∀ x y, E x y → y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1) {p : ℕ → V × ℤ} {n : ℕ}
    (hp : IsPath E p n) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {h : ℤ}
    (h1 : h ≤ (p a).2) (h2 : (p b).2 ≤ h) : ∃ c, a ≤ c ∧ c ≤ b ∧ (p c).2 = h := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm h2 h1⟩
  | succ b hab ih =>
    by_cases hb : (p b).2 ≤ h
    · obtain ⟨c, hc1, hc2, hc3⟩ := ih (by omega) hb
      exact ⟨c, hc1, by omega, hc3⟩
    · have := hunit _ _ (hp b (by omega))
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

theorem shift_iter {R : ℤ}
    (hshift : ∀ v t w t', R ≤ t → R ≤ t' → (E (v, t) (w, t') ↔ E (v, t + 1) (w, t' + 1)))
    (d : ℕ) : ∀ v t w t', R ≤ t → R ≤ t' →
      (E (v, t) (w, t') ↔ E (v, t + d) (w, t' + d)) := by
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro v t w t' ht ht'
    rw [ih v t w t' ht ht', hshift v (t + d) w (t' + d) (by omega) (by omega)]
    push_cast; ring_nf

theorem shiftB_iter {R : ℤ} (hB : ∀ v t, R ≤ t → (B (v, t) ↔ B (v, t + 1))) (d : ℕ) :
    ∀ v t, R ≤ t → (B (v, t) ↔ B (v, t + d)) := by
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro v t ht
    rw [ih v t ht, hB v (t + d) (by omega)]
    push_cast; ring_nf

/-- **The upper bound**: a shortest path stays below `R + N (N + 1)`. -/
theorem upper (S : Finset V) (R : ℤ)
    (hunit : ∀ x y, E x y → y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1)
    (hshift : ∀ v t w t', R ≤ t → R ≤ t' → (E (v, t) (w, t') ↔ E (v, t + 1) (w, t' + 1)))
    (hB : ∀ v t, R ≤ t → (B (v, t) ↔ B (v, t + 1)))
    {p : ℕ → V × ℤ} {n : ℕ} (hp : IsPath E p n) (hBn : B (p n)) (h0 : (p 0).2 ≤ R)
    (hS : ∀ i ≤ n, (p i).1 ∈ S)
    (hmin : ∀ (q : ℕ → V × ℤ) (m : ℕ), IsPath E q m → q 0 = p 0 → B (q m) → n ≤ m) :
    ∀ i ≤ n, (p i).2 ≤ R + S.card * (S.card + 1) := by
  classical
  by_contra hcon
  push Not at hcon
  -- the peak
  obtain ⟨k, hkn, hkmax⟩ : ∃ k ≤ n, ∀ i ≤ n, (p i).2 ≤ (p k).2 := by
    obtain ⟨k, hk, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun i => (p i).2)
      ⟨0, by simp⟩
    exact ⟨k, by simpa [Nat.lt_succ_iff] using hk,
      fun i hi => hmax i (by simpa [Nat.lt_succ_iff] using hi)⟩
  set T := (p k).2 with hT
  have hTbig : R + S.card * (S.card + 1) < T := by
    obtain ⟨i, hi, hi'⟩ := hcon
    exact lt_of_lt_of_le hi' (hkmax i hi)
  -- last visit of level `h` before the peak
  have hexI : ∀ h : ℤ, R < h → h ≤ T → ∃ c, c ≤ k ∧ (p c).2 = h := by
    intro h hh1 hh2
    obtain ⟨c, -, hc2, hc3⟩ := ivt hunit hp (Nat.zero_le k) hkn (by omega) hh2
    exact ⟨c, hc2, hc3⟩
  let I : ℤ → ℕ := fun h => Nat.findGreatest (fun c => (p c).2 = h) k
  have hI : ∀ h : ℤ, R < h → h ≤ T → I h ≤ k ∧ (p (I h)).2 = h ∧
      ∀ c, I h < c → c ≤ k → h < (p c).2 := by
    intro h hh1 hh2
    obtain ⟨c, hc1, hc2⟩ := hexI h hh1 hh2
    have hspec : (p (I h)).2 = h := Nat.findGreatest_spec (P := fun c => (p c).2 = h) hc1 hc2
    refine ⟨Nat.findGreatest_le k, hspec, fun c hc hck => ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨c', hc'1, hc'2, hc'3⟩ := ivt hunit hp hck hkn hle (by omega)
    have : c' ≤ I h := Nat.le_findGreatest (P := fun c => (p c).2 = h) hc'2 hc'3
    omega
  -- first visit of level `h` after the peak, when there is one
  let J : ℤ → Option ℕ := fun h =>
    if hj : ∃ c, k ≤ c ∧ c ≤ n ∧ (p c).2 = h then some (Nat.find hj) else none
  have hJsome : ∀ h : ℤ, R < h → h ≤ T → ∀ j, J h = some j →
      k ≤ j ∧ j ≤ n ∧ (p j).2 = h ∧ ∀ c, k ≤ c → c < j → h < (p c).2 := by
    intro h hh1 hh2 j hj
    simp only [J] at hj
    split_ifs at hj with hex
    cases hj
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨h1, h2, h3, fun c hc1 hc2 => ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨c', hc'1, hc'2, hc'3⟩ := ivt' hunit hp hc1 (by omega) hh2 hle
    have := Nat.find_min hex (m := c') (by omega)
    exact this ⟨by omega, by omega, hc'3⟩
  have hJnone : ∀ h : ℤ, R < h → h ≤ T → J h = none → ∀ c, k ≤ c → c ≤ n → h < (p c).2 := by
    intro h hh1 hh2 hj c hc1 hc2
    simp only [J] at hj
    split_ifs at hj with hex
    by_contra hle
    push Not at hle
    obtain ⟨c', hc'1, hc'2, hc'3⟩ := ivt' hunit hp hc1 hc2 hh2 hle
    exact hex ⟨c', hc'1, by omega, hc'3⟩
  -- pigeonhole on the labels of the levels `R + 1, …, T`
  let lab : ℤ → V × Option V := fun h => ((p (I h)).1, (J h).map fun j => (p j).1)
  let S' : Finset (Option V) := insert none (S.map Function.Embedding.some)
  have hmaps : ∀ h ∈ Finset.Ioc R T, lab h ∈ S ×ˢ S' := by
    intro h hh
    rw [Finset.mem_Ioc] at hh
    obtain ⟨h1, h2, -⟩ := hI h hh.1 hh.2
    refine Finset.mem_product.2 ⟨hS _ (by omega), ?_⟩
    rcases hj : J h with _ | j
    · simp [lab, hj, S']
    · obtain ⟨-, hj2, -⟩ := hJsome h hh.1 hh.2 j hj
      simp only [lab, hj, Option.map_some, S', Finset.mem_insert, Finset.mem_map,
        Function.Embedding.some_apply]
      exact .inr ⟨_, hS _ hj2, rfl⟩
  have hcard : (S ×ˢ S').card < (Finset.Ioc R T).card := by
    have h1 : S'.card ≤ S.card + 1 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h2 : (S ×ˢ S').card ≤ S.card * (S.card + 1) := by
      rw [Finset.card_product]; exact Nat.mul_le_mul_left _ h1
    rw [Int.card_Ioc]
    have : ((S.card * (S.card + 1) : ℕ) : ℤ) < T - R := by push_cast; omega
    omega
  obtain ⟨h1, hh1, h2, hh2, hne, hlab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- without loss of generality `h1 < h2`
  wlog hlt : h1 < h2 generalizing h1 h2
  · exact this h2 hh2 h1 hh1 (Ne.symm hne) hlab.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  rw [Finset.mem_Ioc] at hh1 hh2
  obtain ⟨hI1k, hI1t, hI1⟩ := hI h1 hh1.1 hh1.2
  obtain ⟨hI2k, hI2t, hI2⟩ := hI h2 hh2.1 hh2.2
  simp only [lab, Prod.mk.injEq] at hlab
  obtain ⟨hv, hw⟩ := hlab
  have hI12 : I h1 < I h2 := by
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq
    · have := hI2 (I h1) hlt' hI1k; omega
    · rw [← heq] at hI1t; omega
  set i1 := I h1
  set i2 := I h2
  set d : ℕ := (h2 - h1).toNat with hd
  have hdpos : (d : ℤ) = h2 - h1 := by omega
  -- times strictly inside the cut segments are above `h2`
  have seg1 : ∀ c, i2 ≤ c → c ≤ k → h2 ≤ (p c).2 := by
    intro c hc1 hc2
    rcases Nat.lt_or_eq_of_le hc1 with h | h
    · exact le_of_lt (hI2 c h hc2)
    · rw [← h, hI2t]
  -- shifted edges inside the zone
  have shE : ∀ x y : V × ℤ, E x y → h2 ≤ x.2 → h2 ≤ y.2 → E (sh (-(d : ℤ)) x) (sh (-(d : ℤ)) y) := by
    intro x y hxy hx hy
    have := (shift_iter hshift d x.1 (x.2 - d) y.1 (y.2 - d) (by omega) (by omega)).2
    simp only [sub_add_cancel] at this
    simpa [sh, sub_eq_add_neg] using this hxy
  rcases hj2 : J h2 with _ | j2
  · -- no return to level `h2`: cut the suffix
    have hsuf : ∀ c, i2 ≤ c → c ≤ n → h2 ≤ (p c).2 := by
      intro c hc1 hc2
      by_cases hck : c ≤ k
      · exact seg1 c hc1 hck
      · exact le_of_lt (hJnone h2 hh2.1 hh2.2 hj2 c (by omega) hc2)
    let q : ℕ → V × ℤ := fun i => if i ≤ i1 then p i else sh (-(d : ℤ)) (p (i - i1 + i2))
    have hq0 : q 0 = p 0 := by simp [q]
    have hqpath : IsPath E q (i1 + (n - i2)) := by
      intro i hi
      by_cases hi1 : i + 1 ≤ i1
      · simp only [q, hi1, show i ≤ i1 by omega, ite_true]
        exact hp i (by omega)
      · have hq1 : q (i + 1) = sh (-(d : ℤ)) (p (i + 1 - i1 + i2)) := by
          simp only [q, hi1, ite_false]
        have hq : q i = sh (-(d : ℤ)) (p (i - i1 + i2)) := by
          by_cases h : i ≤ i1
          · have : i = i1 := by omega
            subst this
            simp only [q, le_refl, ite_true, Nat.sub_self, Nat.zero_add]
            ext
            · exact hv
            · simp [sh, hI1t, hI2t]; omega
          · simp only [q, h, ite_false]
        rw [hq, hq1, show i + 1 - i1 + i2 = (i - i1 + i2) + 1 by omega]
        exact shE _ _ (hp _ (by omega)) (hsuf _ (by omega) (by omega))
          (hsuf _ (by omega) (by omega))
    have hqB : B (q (i1 + (n - i2))) := by
      have hqn : q (i1 + (n - i2)) = sh (-(d : ℤ)) (p n) := by
        have : ¬ (i1 + (n - i2) ≤ i1) ∨ n = i2 := by omega
        rcases this with h | h
        · simp only [q, h, ite_false]; congr 2; omega
        · subst h
          simp only [q, Nat.sub_self, Nat.add_zero, le_refl, ite_true]
          ext
          · exact hv
          · simp [sh, hI1t, hI2t]; omega
      rw [hqn]
      have hpn := hsuf n (by omega) le_rfl
      have := (shiftB_iter hB d (p n).1 ((p n).2 - d) (by omega)).2
      simp only [sub_add_cancel] at this
      simpa [sh, sub_eq_add_neg] using this hBn
    have := hmin q _ hqpath hq0 hqB
    omega
  · -- return to level `h2` at `j2`, hence to `h1` at `j1`
    obtain ⟨hj2k, hj2n, hj2t, hj2b⟩ := hJsome h2 hh2.1 hh2.2 j2 hj2
    rcases hj1 : J h1 with _ | j1
    · simp [hj1, hj2] at hw
    · obtain ⟨hj1k, hj1n, hj1t, hj1b⟩ := hJsome h1 hh1.1 hh1.2 j1 hj1
      rw [hj1, hj2] at hw
      simp only [Option.map_some, Option.some.injEq] at hw
      have hj21 : j2 < j1 := by
        by_contra hle
        push Not at hle
        rcases Nat.lt_or_eq_of_le hle with hlt' | heq
        · have := hj2b j1 hj1k hlt'; omega
        · rw [heq] at hj1t; omega
      have hseg : ∀ c, i2 ≤ c → c ≤ j2 → h2 ≤ (p c).2 := by
        intro c hc1 hc2
        by_cases hck : c ≤ k
        · exact seg1 c hc1 hck
        · rcases Nat.lt_or_eq_of_le hc2 with h | h
          · exact le_of_lt (hj2b c (by omega) h)
          · rw [h, hj2t]
      let q : ℕ → V × ℤ := fun i =>
        if i ≤ i1 then p i
        else if i ≤ i1 + (j2 - i2) then sh (-(d : ℤ)) (p (i - i1 + i2))
        else p (i - i1 - (j2 - i2) + j1)
      have hq0 : q 0 = p 0 := by simp [q]
      have hmid : ∀ i, i1 ≤ i → i ≤ i1 + (j2 - i2) → q i = sh (-(d : ℤ)) (p (i - i1 + i2)) := by
        intro i h1' h2'
        by_cases h : i ≤ i1
        · have : i = i1 := by omega
          subst this
          simp only [q, le_refl, ite_true, Nat.sub_self, Nat.zero_add]
          ext
          · exact hv
          · simp [sh, hI1t, hI2t]; omega
        · simp only [q, h, h2', ite_false, ite_true]
      have hlast : ∀ i, i1 + (j2 - i2) ≤ i → q i = p (i - i1 - (j2 - i2) + j1) := by
        intro i h'
        by_cases h : i ≤ i1 + (j2 - i2)
        · have : i = i1 + (j2 - i2) := by omega
          subst this
          rw [hmid _ (by omega) le_rfl, show i1 + (j2 - i2) - i1 - (j2 - i2) + j1 = j1 by omega,
            show i1 + (j2 - i2) - i1 + i2 = j2 by omega]
          ext
          · exact hw.symm
          · simp [sh, hj1t, hj2t]; omega
        · simp only [q, h, ite_false, show ¬ i ≤ i1 by omega]
      have hqpath : IsPath E q (i1 + (j2 - i2) + (n - j1)) := by
        intro i hi
        by_cases hi1 : i + 1 ≤ i1
        · simp only [q, hi1, show i ≤ i1 by omega, ite_true]
          exact hp i (by omega)
        · by_cases hi2 : i + 1 ≤ i1 + (j2 - i2)
          · rw [hmid i (by omega) (by omega), hmid (i + 1) (by omega) hi2,
              show i + 1 - i1 + i2 = (i - i1 + i2) + 1 by omega]
            exact shE _ _ (hp _ (by omega)) (hseg _ (by omega) (by omega))
              (hseg _ (by omega) (by omega))
          · rw [hlast i (by omega), hlast (i + 1) (by omega),
              show i + 1 - i1 - (j2 - i2) + j1 = (i - i1 - (j2 - i2) + j1) + 1 by omega]
            exact hp _ (by omega)
      have hqB : B (q (i1 + (j2 - i2) + (n - j1))) := by
        rw [hlast _ (by omega), show i1 + (j2 - i2) + (n - j1) - i1 - (j2 - i2) + j1 = n by omega]
        exact hBn
      have := hmin q _ hqpath hq0 hqB
      omega

theorem exists_path_of_rtg {a b : V × ℤ} (h : Relation.ReflTransGen E a b) :
    ∃ p n, p 0 = a ∧ p n = b ∧ IsPath E p n := by
  induction h with
  | refl => exact ⟨fun _ => a, 0, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, n, h0, hn, hp⟩ := ih
    refine ⟨fun i => if i ≤ n then p i else c, n + 1, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases hin : i + 1 ≤ n
    · simp only [hin, show i ≤ n by omega, ite_true]; exact hp i (by omega)
    · have : i = n := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, hn]
      exact hbc

theorem rtg_of_path {P : V × ℤ → V × ℤ → Prop} {p : ℕ → V × ℤ} {n : ℕ}
    (hp : ∀ i < n, P (p i) (p (i + 1))) : Relation.ReflTransGen P (p 0) (p n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (ih fun i hi => hp i (by omega)).tail (hp n (by omega))

/-- Reflection of time. -/
def rf (x : V × ℤ) : V × ℤ := (x.1, -x.2)

@[simp] theorem rf_rf (x : V × ℤ) : rf (rf x) = x := by simp [rf]

/-- **Bounded window**: if a target is reachable from a node with time in `[L, R]`, it is
reachable along a path whose times stay in `[L - N(N+1), R + N(N+1)]`. -/
theorem window (S : Finset V) (L R : ℤ)
    (hunit : ∀ x y, E x y → y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1)
    (hshiftR : ∀ v t w t', R ≤ t → R ≤ t' → (E (v, t) (w, t') ↔ E (v, t + 1) (w, t' + 1)))
    (hBR : ∀ v t, R ≤ t → (B (v, t) ↔ B (v, t + 1)))
    (hshiftL : ∀ v t w t', t ≤ L → t' ≤ L → (E (v, t) (w, t') ↔ E (v, t - 1) (w, t' - 1)))
    (hBL : ∀ v t, t ≤ L → (B (v, t) ↔ B (v, t - 1)))
    (hclosed : ∀ x y, E x y → x.1 ∈ S → y.1 ∈ S)
    {x₀ y : V × ℤ} (hx₀ : x₀.1 ∈ S) (hL : L ≤ x₀.2) (hR : x₀.2 ≤ R)
    (h : Relation.ReflTransGen E x₀ y) (hy : B y) :
    ∃ y', Relation.ReflTransGen (fun x z => E x z ∧
        (L - S.card * (S.card + 1) ≤ x.2 ∧ x.2 ≤ R + S.card * (S.card + 1)) ∧
        (L - S.card * (S.card + 1) ≤ z.2 ∧ z.2 ≤ R + S.card * (S.card + 1))) x₀ y' ∧ B y' := by
  classical
  have hex : ∃ n, ∃ p : ℕ → V × ℤ, p 0 = x₀ ∧ IsPath E p n ∧ B (p n) := by
    obtain ⟨p, n, h0, hn, hp⟩ := exists_path_of_rtg h
    exact ⟨n, p, h0, hp, hn ▸ hy⟩
  obtain ⟨p, hp0, hp, hpB⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hmin : ∀ (q : ℕ → V × ℤ) (m : ℕ), IsPath E q m → q 0 = p 0 → B (q m) → n ≤ m :=
    fun q m hq hq0 hqB => Nat.find_min' hex ⟨q, hq0.trans hp0, hq, hqB⟩
  have hS : ∀ i ≤ n, (p i).1 ∈ S := by
    intro i hi
    induction i with
    | zero => rw [hp0]; exact hx₀
    | succ i ih => exact hclosed _ _ (hp i (by omega)) (ih (by omega))
  have hup := upper S R hunit hshiftR hBR hp hpB (by rw [hp0]; exact hR) hS hmin
  -- the reflected graph
  have hlow : ∀ i ≤ n, -(p i).2 ≤ -L + S.card * (S.card + 1) := by
    refine upper (E := fun x z => E (rf x) (rf z)) (B := fun x => B (rf x)) (p := rf ∘ p) S (-L)
      (fun x z hxz => by have := hunit _ _ hxz; simp only [rf] at this; omega)
      (fun v t w t' ht ht' => by
        simp only [rf]
        rw [hshiftL v (-t) w (-t') (by omega) (by omega)]
        constructor <;> intro h' <;> convert h' using 3 <;> ring)
      (fun v t ht => by
        simp only [rf]
        rw [hBL v (-t) (by omega)]
        constructor <;> intro h' <;> convert h' using 3 <;> ring)
      (fun i hi => by simpa using hp i hi) (by simpa using hpB)
      (by simp only [Function.comp, rf]; rw [hp0]; omega) (fun i hi => hS i hi)
      (fun q m hq hq0 hqB => hmin (rf ∘ q) m (fun i hi => by simpa using hq i hi)
        (by simp [hq0]) (by simpa using hqB))
  refine ⟨p n, ?_, hpB⟩
  rw [← hp0]
  exact rtg_of_path fun i hi =>
    ⟨hp i hi, ⟨by have := hlow i (by omega); omega, hup i (by omega)⟩,
      ⟨by have := hlow (i + 1) (by omega); omega, hup (i + 1) (by omega)⟩⟩

end Proof.Window
