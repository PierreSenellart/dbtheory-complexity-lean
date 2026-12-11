import Proof.Region

/-!
# Grid valuations

Valuations whose scaled values are multiples of `1 / G` (`G` even, larger than
twice the number of clocks) are enough: every valuation is region-equivalent to
one with even multiples (`normalize`), and from such a valuation every region
reachable by a delay is reachable by a delay that is a multiple of `1 / G`
(`grid_delay`).
-/

namespace Proof

open Problem

variable {D : ℚ} {M : ℕ}

theorem fract_nat_div (m G : ℕ) : Int.fract ((m : ℚ) / G) = ((m % G : ℕ) : ℚ) / G :=
  Int.fract_div_natCast_eq_div_natCast_mod

open Classical in
/-- **Normalization**: every valuation with nonnegative values on a domain of
at most `n` clocks is region-equivalent to one whose scaled values are even
multiples of `1 / G`, at most `M + 1`. -/
theorem normalize (hD : 0 < D) (G n : ℕ) (hG : 2 * (n + 1) ≤ G) (hGe : Even G)
    (Z : Finset ℕ) (hZc : Z.card ≤ n) (ν : Valuation) (hZ : ∀ z, (ν z).isSome → z ∈ Z)
    (hnn : ∀ z v, ν z = some v → 0 ≤ v) :
    ∃ m : ℕ → ℕ, (∀ z, Even (m z) ∧ m z ≤ (M + 1) * G) ∧
      RegEq D M ν (fun z => (ν z).map fun _ => (m z : ℚ) / (G * D)) := by
  have hG0 : (0 : ℚ) < G := by exact_mod_cast (show 0 < G by omega)
  let fz : ℕ → ℚ := fun z => Int.fract (D * val ν z)
  let Sm : ℕ → Prop := fun z => ∃ v, ν z = some v ∧ D * v ≤ M
  let F : Finset ℚ := (Z.filter fun z => Sm z ∧ 0 < fz z).image fz
  let rk : ℚ → ℕ := fun f => (F.filter (· ≤ f)).card
  have hFpos : ∀ f ∈ F, 0 < f := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
    exact (Finset.mem_filter.mp hz).2.2
  have hrk_le : ∀ f, rk f ≤ n := fun f =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hZc))
  have hrk0 : ∀ f, f = 0 → rk f = 0 := by
    intro f hf
    simp only [rk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    have := hFpos x hx
    rw [hf]; exact not_le.mpr this
  have hrk_mono : ∀ f f', f ≤ f' → rk f ≤ rk f' := fun f f' h =>
    Finset.card_le_card (Finset.monotone_filter_right _ fun x _ hx => le_trans hx h)
  have hrk_strict : ∀ f f', f' ∈ F → f < f' → rk f < rk f' := by
    intro f f' hf' h
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ fun x _ hx => le_trans hx h.le, fun hs => ?_⟩
    have := hs (Finset.mem_filter.mpr ⟨hf', le_rfl⟩)
    exact absurd (Finset.mem_filter.mp this).2 (not_le.mpr h)
  have hfz_mem : ∀ z, z ∈ Z → Sm z → 0 < fz z → fz z ∈ F := fun z hz hs hp =>
    Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hs, hp⟩, rfl⟩
  -- the floor of a small value
  have hfl : ∀ z v, ν z = some v → 0 ≤ ⌊D * v⌋ := fun z v hv =>
    Int.floor_nonneg.mpr (mul_nonneg hD.le (hnn z v hv))
  let m : ℕ → ℕ := fun z => if Sm z then G * (⌊D * val ν z⌋).toNat + 2 * rk (fz z)
    else (M + 1) * G
  -- the scaled value of the normalized clock
  have hval : ∀ z v, ν z = some v → D * ((m z : ℚ) / (G * D)) = (m z : ℚ) / G := by
    intro z v hv; field_simp
  have hsmall : ∀ z v, ν z = some v → D * v ≤ M →
      (m z : ℚ) / G = ⌊D * v⌋ + (2 * rk (fz z) : ℕ) / G := by
    intro z v hv hs
    have hS : Sm z := ⟨v, hv, hs⟩
    simp only [m, hS, if_true]
    rw [val_of hv]
    have e : ((⌊D * v⌋.toNat : ℕ) : ℚ) = (⌊D * v⌋ : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (hfl z v hv)
    push_cast
    rw [e]
    field_simp
  have hfrac_lt : ∀ z, ((2 * rk (fz z) : ℕ) : ℚ) / G < 1 := by
    intro z
    rw [div_lt_one hG0]
    have := hrk_le (fz z)
    exact_mod_cast (show 2 * rk (fz z) < G by omega)
  have hfloor : ∀ z v, ν z = some v → D * v ≤ M →
      ⌊(m z : ℚ) / G⌋ = ⌊D * v⌋ ∧ Int.fract ((m z : ℚ) / G) = ((2 * rk (fz z) : ℕ) : ℚ) / G := by
    intro z v hv hs
    rw [hsmall z v hv hs]
    have h1 := hfrac_lt z
    have h0 : (0 : ℚ) ≤ ((2 * rk (fz z) : ℕ) : ℚ) / G := by positivity
    have : ⌊(⌊D * v⌋ : ℚ) + ((2 * rk (fz z) : ℕ) : ℚ) / G⌋ = ⌊D * v⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    refine ⟨this, ?_⟩
    rw [Int.fract, this]; ring
  have hzero : ∀ z v, ν z = some v → D * v ≤ M → (Int.fract (D * v) = 0 ↔ rk (fz z) = 0) := by
    intro z v hv hs
    have hfzv : fz z = Int.fract (D * v) := by simp only [fz, val_of hv]
    constructor
    · intro h0; exact hrk0 _ (hfzv.trans h0)
    · intro h0
      by_contra hc
      have hpos : 0 < fz z := hfzv ▸ lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hc)
      have := hrk_strict 0 (fz z) (hfz_mem z (hZ z (by rw [hv]; rfl)) ⟨v, hv, hs⟩ hpos) hpos
      rw [hrk0 0 rfl] at this
      omega
  refine ⟨m, fun z => ⟨?_, ?_⟩, fun z => ?_, fun z v w hv hw => ?_,
    fun z z' v v' w w' hv hv' hw hw' hs hs' => ?_⟩
  · simp only [m]; split_ifs
    · exact (hGe.mul_right _).add (even_two_mul _)
    · exact hGe.mul_left _
  · simp only [m]; split_ifs with hS
    · obtain ⟨v, hv, hs⟩ := hS
      have hfl' : ⌊D * v⌋ ≤ M := Int.floor_le_iff.mpr (by push_cast; linarith)
      rw [val_of hv]
      have := hrk_le (fz z)
      have : (⌊D * v⌋).toNat ≤ M := by omega
      nlinarith
    · exact le_rfl
  · simp
  · simp only [Option.map_eq_some_iff] at hw
    obtain ⟨-, -, rfl⟩ := hw
    rw [hval z v hv]
    by_cases hs : D * v ≤ M
    · obtain ⟨hf1, hf2⟩ := hfloor z v hv hs
      refine ⟨⟨fun hh => absurd hh (not_lt.mpr hs), fun hh => ?_⟩, fun _ => ⟨hf1.symm, ?_⟩⟩
      · exfalso
        rw [hsmall z v hv hs] at hh
        have hfl' : ⌊D * v⌋ ≤ M := Int.floor_le_iff.mpr (by push_cast; linarith)
        rcases lt_or_eq_of_le hfl' with h1 | h1
        · have : (⌊D * v⌋ : ℚ) + 1 ≤ M := by exact_mod_cast h1
          linarith [hfrac_lt z]
        · have hDv : D * v = M := le_antisymm hs (by
            have := Int.floor_le (D * v); rw [h1] at this; exact_mod_cast this)
          have : Int.fract (D * v) = 0 := by rw [hDv]; simp
          rw [(hzero z v hv hs).mp this] at hh
          rw [h1] at hh
          simp at hh
      · rw [hf2, hzero z v hv hs]
        constructor
        · intro h0; rw [h0]; simp
        · intro h0
          have : (2 * rk (fz z) : ℕ) = 0 := by
            have := (div_eq_zero_iff.mp h0)
            rcases this with h | h
            · exact_mod_cast h
            · exact absurd h hG0.ne'
          omega
    · have hS : ¬ Sm z := by
        rintro ⟨v', hv', hs'⟩
        rw [hv] at hv'; cases hv'; exact hs hs'
      simp only [m, hS, if_false]
      refine ⟨⟨fun _ => ?_, fun _ => not_le.mp hs⟩, fun hh => absurd hh hs⟩
      push_cast
      rw [mul_div_assoc, div_self hG0.ne', mul_one]; linarith
  · simp only [Option.map_eq_some_iff] at hw hw'
    obtain ⟨-, -, rfl⟩ := hw
    obtain ⟨-, -, rfl⟩ := hw'
    rw [hval z v hv, hval z' v' hv', (hfloor z v hv hs).2, (hfloor z' v' hv' hs').2,
      div_le_div_iff_of_pos_right hG0]
    have e1 : fz z = Int.fract (D * v) := by simp only [fz, val_of hv]
    have e2 : fz z' = Int.fract (D * v') := by simp only [fz, val_of hv']
    rw [← e1, ← e2]
    constructor
    · intro h; exact_mod_cast (show 2 * rk (fz z) ≤ 2 * rk (fz z') by
        have := hrk_mono _ _ h; omega)
    · intro h
      have h' : rk (fz z) ≤ rk (fz z') := by
        have : (2 * rk (fz z) : ℕ) ≤ 2 * rk (fz z') := by exact_mod_cast h
        omega
      by_contra hc
      have hlt := not_le.mp hc
      have hpos : 0 < fz z := lt_of_le_of_lt (Int.fract_nonneg _) (e2 ▸ hlt)
      have := hrk_strict _ _ (hfz_mem z (hZ z (by rw [hv]; rfl)) ⟨v, hv, hs⟩ hpos) hlt
      omega

theorem even_mod_of_even {m G : ℕ} (hm : Even m) (hG : Even G) : Even (m % G) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hG
  rw [← two_mul, ← two_mul, Nat.mul_mod_mul_left]
  exact even_two_mul _

open Classical in
/-- **Grid delays**: from a valuation whose scaled values are even multiples of
`1 / G`, every region reachable by a delay is reachable by a delay whose scaled
value is a multiple of `1 / G`, at most `M + 1`. -/
theorem grid_delay (hD : 0 < D) (G : ℕ) (hG2 : 2 ≤ G) (hGe : Even G)
    (Z : Finset ℕ) (ν : Valuation) (hZ : ∀ z, (ν z).isSome → z ∈ Z)
    (hgrid : ∀ z v, ν z = some v → ∃ m : ℕ, Even m ∧ v = m / (G * D)) (d : ℚ) (hd : 0 < d) :
    ∃ j : ℕ, 0 < j ∧ j ≤ (M + 1) * G ∧ RegEq D M (ν.add d) (ν.add ((j : ℚ) / (G * D))) := by
  have hG0 : (0 : ℚ) < G := by exact_mod_cast (show 0 < G by omega)
  have hnn : ∀ z v, ν z = some v → 0 ≤ v := by
    intro z v hv
    obtain ⟨m, -, rfl⟩ := hgrid z v hv
    positivity
  by_cases hbig : (M : ℚ) + 1 ≤ D * d
  · refine ⟨(M + 1) * G, by positivity, le_rfl, fun z => ?_, fun z v w hv hw => ?_,
      fun z z' v v' w w' hv _ _ _ hs _ => ?_⟩
    · simp [Valuation.add]
    · simp only [Valuation.add, Option.map_eq_some_iff] at hv hw
      obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨w, hw, rfl⟩ := hw
      rw [hv] at hw; cases hw
      have h0 := hnn z v hv
      have e : D * (v + (((M + 1) * G : ℕ) : ℚ) / (G * D)) = D * v + (M + 1) := by
        push_cast; field_simp
      have : (M : ℚ) < D * (v + d) := by nlinarith
      refine ⟨⟨fun _ => by rw [e]; nlinarith, fun _ => this⟩, fun hh => absurd hh (not_le.mpr this)⟩
    · simp only [Valuation.add, Option.map_eq_some_iff] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      have := hnn z v hv
      exact absurd hs (not_le.mpr (by nlinarith))
  have hsmall : D * d < M + 1 := not_le.mp hbig
  let P : Finset ℚ := insert 0 (Z.image fun z => Int.fract (D * val ν z))
  have hPgrid : ∀ p ∈ P, ∃ b : ℕ, 2 * b < G ∧ p = 2 * b / G := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨0, by omega, by simp⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    cases hz : ν z with
    | none => exact ⟨0, by omega, by simp [val, hz]⟩
    | some v =>
      obtain ⟨m, hm, rfl⟩ := hgrid z v hz
      have e : D * val ν z = (m : ℚ) / G := by rw [val_of hz]; field_simp
      obtain ⟨b, hb⟩ := even_mod_of_even hm hGe
      have hlt : m % G < G := Nat.mod_lt _ (by omega)
      refine ⟨b, by omega, ?_⟩
      rw [e, fract_nat_div, hb]; push_cast; ring
  let x0 : ℚ := Int.fract (-(D * d))
  have hx0 : 0 ≤ x0 ∧ x0 < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- the image of `x0`
  obtain ⟨y0, ⟨a, ha, rfl⟩, hy0⟩ : ∃ y0 : ℚ, (∃ a : ℕ, a < G ∧ y0 = a / G) ∧
      ∀ p ∈ P, (p < x0 ↔ p < y0) ∧ (p = x0 ↔ p = y0) := by
    by_cases hx : x0 ∈ P
    · obtain ⟨b, hb, e⟩ := hPgrid x0 hx
      exact ⟨x0, ⟨2 * b, hb, by rw [e]; push_cast; ring⟩, fun p _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · have hQ : (P.filter (· < x0)).Nonempty := ⟨0, by
        simp only [Finset.mem_filter]
        refine ⟨Finset.mem_insert_self _ _, lt_of_le_of_ne hx0.1 ?_⟩
        intro h0; exact hx (h0 ▸ Finset.mem_insert_self _ _)⟩
      set ps := (P.filter (· < x0)).max' hQ with hps
      have hpsm := Finset.max'_mem _ hQ
      rw [← hps] at hpsm
      obtain ⟨hpsP, hpsx⟩ := Finset.mem_filter.mp hpsm
      obtain ⟨b, hb, eb⟩ := hPgrid ps hpsP
      have hb2 : 2 * b + 2 ≤ G := by
        obtain ⟨c, hc⟩ := hGe; omega
      refine ⟨(2 * b + 1 : ℕ) / G, ⟨2 * b + 1, by omega, rfl⟩, fun p hp => ?_⟩
      obtain ⟨b', hb', eb'⟩ := hPgrid p hp
      have hne : p ≠ x0 := fun h => hx (h ▸ hp)
      have hne' : p ≠ ((2 * b + 1 : ℕ) : ℚ) / G := by
        rw [eb']
        intro h
        rw [div_left_inj' hG0.ne'] at h
        have : 2 * b' = 2 * b + 1 := by exact_mod_cast h
        omega
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => absurd h hne, fun h => absurd h hne'⟩⟩
      · have : p ≤ ps := Finset.le_max' _ p (Finset.mem_filter.mpr ⟨hp, h⟩)
        rw [eb, eb'] at this
        rw [eb', div_lt_div_iff_of_pos_right hG0]
        have : (2 * b' : ℚ) ≤ 2 * b := by
          rwa [div_le_div_iff_of_pos_right hG0] at this
        push_cast; linarith
      · by_contra hc
        have hgt : x0 < p := lt_of_le_of_ne (not_lt.mp hc) hne.symm
        have : ps < p := hpsx.trans hgt
        rw [eb, eb', div_lt_div_iff_of_pos_right hG0] at this
        have : b < b' := by
          have : (b : ℚ) < b' := by linarith
          exact_mod_cast this
        rw [eb', div_lt_div_iff_of_pos_right hG0] at h
        have : (2 * b' : ℚ) < 2 * b + 1 := by push_cast at h; linarith
        have : 2 * b' < 2 * b + 1 := by exact_mod_cast this
        omega
  -- the interpolation
  let X : Finset ℚ := insert x0 P
  let g : ℚ → ℚ := fun x => if x = x0 then (a : ℚ) / G else x
  have hPX : ∀ p ∈ P, 0 ≤ p ∧ p < 1 := by
    intro p hp
    obtain ⟨b, hb, e⟩ := hPgrid p hp
    rw [e]
    refine ⟨by positivity, (div_lt_one hG0).mpr (by exact_mod_cast hb)⟩
  have hgP : ∀ p ∈ P, g p = p := by
    intro p hp
    simp only [g]
    split_ifs with h
    · exact ((hy0 p hp).2.mp h).symm
    · rfl
  have hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hx0
    · exact hPX x hx
  have hay : (0 : ℚ) ≤ a / G ∧ (a : ℚ) / G < 1 :=
    ⟨by positivity, (div_lt_one hG0).mpr (by exact_mod_cast ha)⟩
  have hg : ∀ x ∈ X, 0 ≤ g x ∧ g x < 1 := by
    intro x hx
    simp only [g]
    split_ifs
    · exact hay
    · exact hX x hx
  have hmono : ∀ x ∈ X, ∀ y ∈ X, x < y → g x < g y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxe | hxP <;> rcases Finset.mem_insert.mp hy with hye | hyP
    · rw [hxe, hye] at hxy; exact absurd hxy (lt_irrefl _)
    · rw [hgP y hyP]
      have : g x = a / G := by simp only [g, hxe, if_true]
      rw [this]
      have h1 : ¬ y < x0 := by rw [← hxe]; exact not_lt.mpr hxy.le
      have h2 : y ≠ x0 := by rw [← hxe]; exact hxy.ne'
      have h1' : ¬ y < a / G := fun hh => h1 ((hy0 y hyP).1.mpr hh)
      have h2' : y ≠ a / G := fun hh => h2 ((hy0 y hyP).2.mpr hh)
      exact lt_of_le_of_ne (not_lt.mp h1') (Ne.symm h2')
    · rw [hgP x hxP]
      have : g y = a / G := by simp only [g, hye, if_true]
      rw [this]
      exact (hy0 x hxP).1.mp (hye ▸ hxy)
    · rw [hgP x hxP, hgP y hyP]; exact hxy
  have hg0 : g 0 = 0 := hgP 0 (Finset.mem_insert_self _ _)
  obtain ⟨φ, hφ, hφX⟩ := exists_phi hX hg hmono
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hg0
  -- `φ` fixes the scaled values of `ν`
  have hfix : REqφ D M φ ν ν := by
    refine ⟨fun z => rfl, fun z v w hv hw => ?_⟩
    rw [hv] at hw; cases hw
    by_cases hs : D * v ≤ M
    · refine Or.inl ⟨hs, ?_⟩
      have hzZ : z ∈ Z := hZ z (by rw [hv]; rfl)
      have hm : Int.fract (D * v) ∈ X := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨z, hzZ, by rw [val_of hv]⟩))
      have hmP : Int.fract (D * v) ∈ P :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzZ, by rw [val_of hv]⟩)
      have := hφX _ hm ⌊D * v⌋
      rw [hgP _ hmP, Int.floor_add_fract] at this
      exact this.symm
    · exact Or.inr ⟨not_le.mp hs, not_le.mp hs⟩
  obtain ⟨hd'pos, hreq⟩ := REq.add hD hφ hfix hd
  have hφx0 : φ (-(D * d)) = ⌊-(D * d)⌋ + (a : ℚ) / G := by
    have := hφX x0 (Finset.mem_insert_self _ _) ⌊-(D * d)⌋
    simp only [g, if_true] at this
    rw [Int.floor_add_fract] at this
    exact this
  -- the delay is a multiple of `1 / (G * D)`
  set c : ℤ := -⌊-(D * d)⌋ with hc
  have hc1 : 1 ≤ c := by
    have : ⌊-(D * d)⌋ < 0 := Int.floor_lt.mpr (by push_cast; nlinarith)
    omega
  have hcM : c ≤ M + 1 := by
    have : -((M : ℤ) + 1) ≤ ⌊-(D * d)⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hj : a < c.toNat * G := by
    have : 1 ≤ c.toNat := by omega
    nlinarith
  refine ⟨c.toNat * G - a, by omega, ?_, ?_⟩
  · have : c.toNat ≤ M + 1 := by omega
    have := Nat.mul_le_mul_right G this
    omega
  · have e : -φ (-(D * d)) / D = (((c.toNat * G - a : ℕ) : ℚ)) / (G * D) := by
      rw [hφx0, Nat.cast_sub hj.le]
      have e2 : ((c.toNat : ℕ) : ℚ) = (c : ℚ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ c by omega)
        exact_mod_cast this
      push_cast
      rw [e2, hc]; push_cast
      field_simp
      ring
    rw [← e]
    exact regEq_of_REq ⟨_, hφ.conj (D * d), hreq⟩

end Proof
