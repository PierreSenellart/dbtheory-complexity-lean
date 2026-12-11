import Proof.CFComp2
import Proof.Grid2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Completeness, part 3: certificates of the yes-instances

A well-formed yes-instance has a certificate (`exists_cert`): the counterfactual point given by
the characterization is moved onto a grid by `Grid.grid_point`, whose step `1/Δ` is the product
of all the denominators times a constant depending only on `k`; the size of `Δ` is then bounded
by `2 ^ (mNk k · |A|² − 2)` up to the needed factor.
-/

namespace CF.Cmp

open FirstOrder Language Structure DescriptiveComplexity Spec Sys IPGen Snd Snd.Sol
open Classical

attribute [local instance] ftA

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The constant of the grid. -/
noncomputable def Kk (k : ℕ) : ℕ := Grid.Kc (k + 2)

/-- The number of blocks of the bit width. -/
noncomputable def mNk (k : ℕ) : ℕ := k + Kk k + 11

theorem two_le_mNk (k : ℕ) : 2 ≤ mNk k := by unfold mNk; omega

theorem Kc_mono {m m' : ℕ} (h : m ≤ m') : Grid.Kc m ≤ Grid.Kc m' := by
  unfold Grid.Kc
  apply Nat.factorial_le
  apply Nat.mul_le_mul (Nat.factorial_le h)
  rcases Nat.eq_zero_or_pos m' with h0 | h0
  · subst h0
    have : m = 0 := by omega
    subst this
    simp
  · calc (4 * m) ^ m ≤ (4 * m') ^ m := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4 * m') ^ m' := Nat.pow_le_pow_right (by omega) h

theorem natVal_lt_W (W : WF A) (b : A → Prop) : Spec.natVal b < 2 ^ W.P := by
  rw [W.natVal_eq]
  have h1 : (∑ i : Fin W.P, if b (W.eq i) then 2 ^ (i : ℕ) else 0) ≤
      ∑ i : Fin W.P, 2 ^ (i : ℕ) := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
  have h2 : ∑ i : Fin W.P, 2 ^ (i : ℕ) = 2 ^ W.P - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) W.P, Nat.geomSum_eq (le_refl 2) W.P]
    simp
  have h3 : 1 ≤ 2 ^ W.P := Nat.one_le_two_pow
  omega

theorem P_le_NA (W : WF A) : W.P ≤ NA A := by
  have := Nat.card_le_card_of_injective W.eq W.hen.injective
  simpa [NA] using this

theorem natCard_eq_filter (p : A → Prop) :
    Nat.card {a : A // p a} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card]
  convert Fintype.card_subtype p

theorem ratVal_mul_int (sg : Prop) (num den : A → Prop) (hd : 0 < Spec.natVal den) (m : ℕ)
    (hdvd : Spec.natVal den ∣ m) : ∃ n : ℤ, (Spec.ratVal sg num den : ℝ) * m = n := by
  obtain ⟨t, rfl⟩ := hdvd
  have hd' : (Spec.natVal den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hs : sg
  · refine ⟨-(Spec.natVal num * t : ℕ), ?_⟩
    rw [Spec.ratVal, if_pos hs]
    push_cast
    field_simp
  · refine ⟨(Spec.natVal num * t : ℕ), ?_⟩
    rw [Spec.ratVal, if_neg hs]
    push_cast
    field_simp

theorem dist1_eq_dl1 (u v : Coords A → ℝ) : dist1 u v = Grid.dl1 u v := by
  rw [dist1, finsum_eq_sum_of_fintype, Grid.dl1]

/-- The product of the denominators. -/
noncomputable def denProd (A : Type) [Spec.cfLang.Structure A] [Finite A] : ℕ :=
  (∏ p ∈ Finset.univ.filter (Pt (A := A)), ∏ c : Coords A, Spec.natVal (CFDenBit p c.1)) *
    Spec.natVal (CFEllDen (A := A))

/-- The points as vectors (zero elsewhere). -/
noncomputable def eP (p : A) : Coords A → ℝ := fun c => if Pt p then vecOf p c else 0

theorem dl1_eP {p : A} (hpt : Pt p) (w : Coords A → ℝ) : Grid.dl1 w (eP p) = dist1 w (vecOf p) := by
  rw [dist1_eq_dl1]
  simp only [Grid.dl1, eP, if_pos hpt]

section
variable (W : WF A)
include W

theorem den_pos {p c : A} (hpt : Pt p) (hcc : CFCoord c) : 0 < Spec.natVal (CFDenBit p c) := by
  have := natD_pos W hpt hcc
  rwa [Db_pt W hpt hcc] at this

theorem denℓ_pos : 0 < Spec.natVal (CFEllDen (A := A)) := by
  have := natD_ell_pos W
  rwa [Db_ell W] at this

theorem dvd_denProd {p c : A} (hpt : Pt p) (hcc : CFCoord c) :
    Spec.natVal (CFDenBit p c) ∣ denProd A := by
  unfold denProd
  apply Dvd.dvd.mul_right
  have hmem : p ∈ Finset.univ.filter (Pt (A := A)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  apply Dvd.dvd.mul_right
  have hc : (⟨c, hcc⟩ : Coords A) ∈ (Finset.univ : Finset (Coords A)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hc]
  exact Dvd.intro _ rfl

theorem dvdℓ_denProd : Spec.natVal (CFEllDen (A := A)) ∣ denProd A := dvd_mul_left _ _

theorem denProd_pos : 0 < denProd A := by
  unfold denProd
  apply Nat.mul_pos _ (denℓ_pos W)
  apply Finset.prod_pos
  intro p hp'
  apply Finset.prod_pos
  intro c _
  exact den_pos W (Finset.mem_filter.mp hp').2 c.2

theorem eP_int (p : A) (c : Coords A) : ∃ n : ℤ, eP p c * (denProd A : ℕ) = n := by
  by_cases hpt : Pt p
  · simp only [eP, if_pos hpt, vecOf, entryVal]
    exact ratVal_mul_int _ _ _ (den_pos W hpt c.2) _ (dvd_denProd W hpt c.2)
  · exact ⟨0, by simp [eP, hpt]⟩

theorem ell_int : ∃ n : ℤ, (ellVal A : ℝ) * (denProd A : ℕ) = n := by
  simp only [ellVal]
  exact ratVal_mul_int _ _ _ (denℓ_pos W) _ (dvdℓ_denProd W)

theorem pts_card {k : ℕ} (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2)
    (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2) (hk : k + 1 = 2 * ((k + 1) / 2)) :
    (Finset.univ.filter (Pt (A := A))).card ≤ k + 2 := by
  have hsub : Finset.univ.filter (Pt (A := A)) ⊆
      (Finset.univ.filter CFPos ∪ Finset.univ.filter CFNeg) ∪ {W.x₀} := by
    intro p hp'
    have hpt : Pt p := (Finset.mem_filter.mp hp').2
    rcases hpt with h | h | h
    · simp [h]
    · simp [h]
    · have := (W.hx₀ p).mp h; simp [this]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter CFPos).card + (Finset.univ.filter CFNeg).card + 1 := by
      rw [Finset.card_singleton]
      have := Finset.card_union_le (Finset.univ.filter (CFPos (A := A))) (Finset.univ.filter CFNeg)
      omega
    _ = k + 2 := by
      rw [← natCard_eq_filter, ← natCard_eq_filter, hp, hn]; omega

theorem denProd_le {k : ℕ} (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2)
    (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2) (hk : k + 1 = 2 * ((k + 1) / 2)) :
    denProd A ≤ 2 ^ (NA A * NA A * (k + 2) + NA A) := by
  set n := NA A with hnA
  set P := W.P with hP
  have hPn : P ≤ n := P_le_NA W
  have hcoords : Fintype.card (Coords A) ≤ n := by
    rw [hnA, NA, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hlt : ∀ b : A → Prop, Spec.natVal b ≤ 2 ^ P := fun b => (natVal_lt_W W b).le
  have hin : ∀ p ∈ Finset.univ.filter (Pt (A := A)),
      ∏ c : Coords A, Spec.natVal (CFDenBit p c.1) ≤ (2 ^ P) ^ n := by
    intro p _
    calc ∏ c : Coords A, Spec.natVal (CFDenBit p c.1)
        ≤ (2 ^ P) ^ (Finset.univ : Finset (Coords A)).card :=
          Finset.prod_le_pow_card _ _ _ (fun c _ => hlt _)
      _ ≤ (2 ^ P) ^ n := Nat.pow_le_pow_right (by positivity) (by simpa using hcoords)
  unfold denProd
  calc _ ≤ ((2 ^ P) ^ n) ^ (Finset.univ.filter (Pt (A := A))).card * 2 ^ P :=
        Nat.mul_le_mul (Finset.prod_le_pow_card _ _ _ hin) (hlt _)
    _ ≤ ((2 ^ P) ^ n) ^ (k + 2) * 2 ^ P :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (pts_card W hp hn hk)) le_rfl
    _ = 2 ^ (P * n * (k + 2) + P) := by rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc]
    _ ≤ 2 ^ (n * n * (k + 2) + n) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : P * n * (k + 2) ≤ n * n * (k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hPn le_rfl) le_rfl
        omega

end

theorem exp_bound (k n K : ℕ) (hn1 : 1 ≤ n) (hK : K ≤ Kk k) :
    n * n * (k + 2) + n + K + (n + n + 4) ≤ mNk k * (n * n) - 2 := by
  have hm : n ≤ n * n := Nat.le_mul_of_pos_left n hn1
  have hK' : Kk k ≤ Kk k * (n * n) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : mNk k * (n * n) = k * (n * n) + Kk k * (n * n) + 11 * (n * n) := by
    unfold mNk; ring
  have e2 : n * n * (k + 2) = k * (n * n) + 2 * (n * n) := by ring
  rw [e1, e2]
  generalize k * (n * n) = a at *
  generalize Kk k * (n * n) = b at *
  omega

/-- **Certificates of the yes-instances.** -/
theorem exists_cert {k : ℕ} (hk : k + 1 = 2 * ((k + 1) / 2)) (hr : 1 ≤ (k + 1) / 2)
    (hc : CoreWF A) (hs : ShapeWF A)
    (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2)
    (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2) (hsg : ¬ CFEllSgn A)
    (hnum : ∃ b : A, CFEllNum b) (h : CFHolds k A) : Nonempty (Cert k (mNk k) A) := by
  obtain ⟨W⟩ := WF.nonempty hc hs
  obtain ⟨hd, hell, x, hx, ax, ay, hax, hay, hside, y, hy, hfx, hfy⟩ :=
    (cfHolds_iff_char hk W.sorts hp hn).mp h
  have hxe : x = W.x₀ := (W.hx₀ x).mp hx
  rw [hxe] at hy hfx
  have hq : CFQuery W.x₀ := (W.hx₀ _).mpr rfl
  have hxpt : Pt W.x₀ := Or.inr (Or.inr hq)
  have hopp_pt : ∀ b, CF.Opp ay b → Pt b := by
    rintro b (⟨-, hb⟩ | ⟨-, hb⟩)
    · exact Or.inr (Or.inl hb)
    · exact Or.inl hb
  have hay_pt : Pt ay := by rcases hay with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  set Cmp : Finset (A × A) := Finset.univ.filter (fun ab => ab.1 = ay ∧ CF.Opp ay ab.2) with hCmp
  have hmem : ∀ ab ∈ Cmp, ab.1 = ay ∧ CF.Opp ay ab.2 := fun ab hab =>
    (Finset.mem_filter.mp hab).2
  have hC : Cmp.Nonempty := by
    by_cases hpos : CFPos ay
    · obtain ⟨⟨v, hv⟩⟩ : Nonempty {a : A // CFNeg a} := (Nat.card_pos_iff.mp (by omega)).1
      exact ⟨(ay, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl ⟨hpos, hv⟩⟩⟩
    · obtain ⟨⟨v, hv⟩⟩ : Nonempty {a : A // CFPos a} := (Nat.card_pos_iff.mp (by omega)).1
      have hneg : CFNeg ay := hay.resolve_left hpos
      exact ⟨(ay, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr ⟨hneg, hv⟩⟩⟩
  set gap : A × A → ℝ := fun ab => Grid.dl1 y (eP ab.1) - Grid.dl1 y (eP ab.2) with hgapd
  set η : ℝ := if CFPos ay then Cmp.inf' hC gap else 0 with hηd
  have hgap : ∀ ab ∈ Cmp, (if CFPos ay then 0 < gap ab else 0 ≤ gap ab) := by
    intro ab hab
    obtain ⟨h1, h2⟩ := hmem ab hab
    have hf := hfy ab.2 h2
    have hg : gap ab = dist1 y (vecOf ay) - dist1 y (vecOf ab.2) := by
      simp only [hgapd, h1, dl1_eP hay_pt, dl1_eP (hopp_pt _ h2)]
    rw [hg]
    split_ifs with hpos
    · rw [if_pos hpos] at hf; linarith
    · rw [if_neg hpos] at hf; linarith
  have hη_pos : CFPos ay → 0 < η := by
    intro hpos
    rw [hηd, if_pos hpos, Finset.lt_inf'_iff]
    intro ab hab
    have := hgap ab hab
    rwa [if_pos hpos] at this
  have hη : 0 ≤ η := by
    by_cases hpos : CFPos ay
    · exact (hη_pos hpos).le
    · rw [hηd, if_neg hpos]
  have hcmpy : ∀ ab ∈ Cmp, η ≤ Grid.dl1 y (eP ab.1) - Grid.dl1 y (eP ab.2) := by
    intro ab hab
    by_cases hpos : CFPos ay
    · rw [hηd, if_pos hpos]
      exact Finset.inf'_le gap hab
    · have := hgap ab hab
      rw [if_neg hpos] at this
      rw [hηd, if_neg hpos]
      exact this
  have hy' : Grid.dl1 y (eP W.x₀) ≤ (ellVal A : ℝ) := by
    rw [dl1_eP hxpt, dist1_comm']; exact hy
  obtain ⟨z, hz1, hz2, hz3⟩ :=
    Grid.grid_point eP W.x₀ (ellVal A : ℝ) Cmp hC (denProd A) (eP_int W) (ell_int W) η hη y hy'
      hcmpy
  -- the bound
  have hCcard : Cmp.card ≤ k + 1 := by
    have hsub : Cmp ⊆ (Finset.univ.filter (fun b : A => CFPos b ∨ CFNeg b)).image
        (fun b => (ay, b)) := by
      intro ab hab
      obtain ⟨h1, h2⟩ := hmem ab hab
      rw [Finset.mem_image]
      refine ⟨ab.2, ?_, ?_⟩
      · rcases h2 with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp [hb]
      · rw [← h1]
    calc Cmp.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ ≤ (Finset.univ.filter CFPos).card + (Finset.univ.filter CFNeg).card := by
        rw [Finset.filter_or]; exact Finset.card_union_le _ _
      _ = k + 1 := by
        rw [← natCard_eq_filter, ← natCard_eq_filter, hp, hn]; omega
  have hKle : Grid.Kc (Cmp.card + 1) ≤ 2 ^ Kk k := by
    have h1 := Kc_mono (show Cmp.card + 1 ≤ k + 2 by omega)
    have h2 : Kk k < 2 ^ Kk k := Nat.lt_two_pow_self
    unfold Kk at *
    omega
  have hn1 : 1 ≤ NA A := NA_pos
  have hPn : W.P ≤ NA A := P_le_NA W
  have hbound : denProd A * Grid.Kc (Cmp.card + 1) * 2 ^ (NA A + W.P + 4) ≤
      2 ^ (mNk k * (NA A * NA A) - 2) := by
    calc denProd A * Grid.Kc (Cmp.card + 1) * 2 ^ (NA A + W.P + 4)
        ≤ 2 ^ (NA A * NA A * (k + 2) + NA A) * 2 ^ Kk k * 2 ^ (NA A + NA A + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (denProd_le W hp hn hk) hKle)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (NA A * NA A * (k + 2) + NA A + Kk k + (NA A + NA A + 4)) := by
          rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (mNk k * (NA A * NA A) - 2) :=
          Nat.pow_le_pow_right (by norm_num) (exp_bound k (NA A) (Kk k) hn1 le_rfl)
  refine ⟨{
    W := W, hp := hp, hn := hn, hsg := hsg, hnum := hnum, hd := hd, ax := ax, ay := ay,
    hax := hax, hay := hay, hside := hside, z := z,
    hcost := ?_, hfx := hfx, hfy := ?_, Δ := denProd A * Grid.Kc (Cmp.card + 1),
    hΔ := Nat.mul_pos (denProd_pos W) (Grid.Kc_pos _),
    hD := fun p c hpt hcc => Dvd.dvd.mul_right (dvd_denProd W hpt hcc) _,
    hDℓ := Dvd.dvd.mul_right (dvdℓ_denProd W) _,
    hz := ?_, hbound := hbound }⟩
  · rw [dist1_comm', ← dl1_eP hxpt]; exact hz1
  · intro b hb
    have hab : (ay, b) ∈ Cmp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hb⟩
    have h2 := hz2 _ hab
    rw [dl1_eP hay_pt, dl1_eP (hopp_pt _ hb)] at h2
    split_ifs with hpos
    · have := hη_pos hpos; linarith
    · linarith
  · intro c
    obtain ⟨m, hm⟩ := hz3 c
    exact ⟨m, by push_cast; exact hm⟩

end CF.Cmp
