import Proof.Interp
import Problem

/-!
# Clock regions

Clock values are compared at scale `D` (so that all constants become integers)
against the cap `M`. Two valuations are equivalent (`REq`) when a map `φ` with
`IsPhi φ` sends the scaled values of one to those of the other, below the cap.
This relation is transitive, preserved by resets and by delays (for a suitable
second delay), and preserves guards. `RegEq` is the classical region
equivalence (same integer parts, same zero fractional parts, same order of
fractional parts), which is equivalent to `REq` on finite domains.
-/

namespace Proof

open Problem

/-- Two clock values related by `φ` at scale `D`, below the cap `M`. -/
def RelV (D M : ℚ) (φ : ℚ → ℚ) (v w : ℚ) : Prop :=
  (D * v ≤ M ∧ D * w = φ (D * v)) ∨ (M < D * v ∧ M < D * w)

/-- Same domain. -/
def SameDom (ν μ : Valuation) : Prop := ∀ z, (ν z).isSome = (μ z).isSome

/-- Equivalence through a given `φ`. -/
def REqφ (D M : ℚ) (φ : ℚ → ℚ) (ν μ : Valuation) : Prop :=
  SameDom ν μ ∧ ∀ z v w, ν z = some v → μ z = some w → RelV D M φ v w

/-- Region equivalence, through some `φ`. -/
def REq (D M : ℚ) (ν μ : Valuation) : Prop := ∃ φ, IsPhi φ ∧ REqφ D M φ ν μ

variable {D : ℚ} {M : ℕ}

theorem RelV.trans {φ ψ : ℚ → ℚ} (hφ : IsPhi φ) {u v w : ℚ} (h1 : RelV D M φ u v)
    (h2 : RelV D M ψ v w) : RelV D M (ψ ∘ φ) u w := by
  rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · have hv : D * v ≤ M := by
      rw [e1, ← hφ.natc M]; exact hφ.mono.monotone h1
    rcases h2 with ⟨-, e2⟩ | ⟨h2, -⟩
    · exact Or.inl ⟨h1, by rw [e2, e1]; rfl⟩
    · exact absurd h2 (not_lt.mpr hv)
  · rcases h2 with ⟨h2, -⟩ | ⟨-, e2⟩
    · exact absurd e1 (not_lt.mpr h2)
    · exact Or.inr ⟨h1, e2⟩

theorem REq.trans {ν μ ρ : Valuation} (h1 : REq D M ν μ) (h2 : REq D M μ ρ) : REq D M ν ρ := by
  obtain ⟨φ, hφ, hd1, h1⟩ := h1
  obtain ⟨ψ, hψ, hd2, h2⟩ := h2
  refine ⟨ψ ∘ φ, hφ.comp hψ, fun z => (hd1 z).trans (hd2 z), fun z v w hv hw => ?_⟩
  have : (μ z).isSome := by rw [← hd1 z, hv]; rfl
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
  exact (h1 z v u hv hu).trans hφ (h2 z u w hu hw)

theorem REq.reset {ν μ : Valuation} (h : REq D M ν μ) (Z : Finset ℕ) :
    REq D M (Valuation.reset Z ν) (Valuation.reset Z μ) := by
  obtain ⟨φ, hφ, hd, h⟩ := h
  refine ⟨φ, hφ, fun z => ?_, fun z v w hv hw => ?_⟩
  · simp only [Valuation.reset]; split_ifs
    · rfl
    · exact hd z
  · simp only [Valuation.reset] at hv hw
    split_ifs at hv hw with hz
    · cases hv; cases hw
      exact Or.inl ⟨by simp, by simp [hφ.zero]⟩
    · exact h z v w hv hw

theorem REq.add {ν μ : Valuation} {φ : ℚ → ℚ} (hD : 0 < D) (hφ : IsPhi φ) (h : REqφ D M φ ν μ)
    {d : ℚ} (hd : 0 < d) :
    0 < -φ (-(D * d)) / D ∧
      REqφ D M (fun x => φ (x - D * d) - φ (-(D * d))) (ν.add d) (μ.add (-φ (-(D * d)) / D)) := by
  have hneg : φ (-(D * d)) < 0 := by
    have := hφ.mono (show -(D * d) < 0 by nlinarith)
    rwa [hφ.zero] at this
  have hconj := hφ.conj (D * d)
  refine ⟨div_pos (by linarith) hD, fun z => ?_, fun z v w hv hw => ?_⟩
  · simp only [Valuation.add, Option.isSome_map]; exact h.1 z
  · simp only [Valuation.add, Option.map_eq_some_iff] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    have e : D * (w + -φ (-(D * d)) / D) = D * w - φ (-(D * d)) := by field_simp; ring
    rcases h.2 z v w hv hw with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have key : D * (w + -φ (-(D * d)) / D) =
          (fun x => φ (x - D * d) - φ (-(D * d))) (D * (v + d)) := by
        rw [e, e1]; simp only; ring_nf
      by_cases hc : D * (v + d) ≤ M
      · exact Or.inl ⟨hc, key⟩
      · refine Or.inr ⟨not_le.mp hc, ?_⟩
        rw [key]
        have := hconj.mono (not_le.mp hc)
        rwa [hconj.natc M] at this
    · refine Or.inr ⟨by nlinarith, ?_⟩
      rw [e]; linarith

/-! ### Guards -/

/-- All constants of a clock condition become integers at most `M` at scale `D`. -/
def GInt (D M : ℚ) : ClockCond → Prop
  | .top => True
  | .atom _ _ num den => ∃ n : ℤ, D * ((num : ℚ) / (den : ℚ)) = n ∧ (n : ℚ) ≤ M
  | .and γ₁ γ₂ => GInt D M γ₁ ∧ GInt D M γ₂
  | .or γ₁ γ₂ => GInt D M γ₁ ∧ GInt D M γ₂

theorem holds_iff_of_relV {φ : ℚ → ℚ} (hD : 0 < D) (hφ : IsPhi φ) {v w : ℚ}
    (h : RelV D M φ v w) {c : ℚ} {n : ℤ} (hc : D * c = n) (hn : (n : ℚ) ≤ M) (op : Cmp) :
    op.holds v c ↔ op.holds w c := by
  have key : ∀ x y : ℚ, op.holds x y ↔ op.holds (D * x) (D * y) := by
    intro x y
    cases op <;> simp only [Cmp.holds, mul_lt_mul_iff_right₀ hD, mul_le_mul_iff_right₀ hD, ge_iff_le,
      gt_iff_lt, mul_right_inj' hD.ne']
  rw [key v c, key w c, hc]
  rcases h with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · rw [e1]
    have hm := hφ.mono
    have gen : ∀ x y : ℚ, op.holds x y ↔ op.holds (φ x) (φ y) := by
      intro x y
      cases op <;> simp only [Cmp.holds, hm.lt_iff_lt, hm.le_iff_le, hm.injective.eq_iff,
        ge_iff_le, gt_iff_lt]
    rw [gen (D * v) n, hφ.int n]
  · have a1 : (n : ℚ) < D * v := lt_of_le_of_lt hn h1
    have a2 : (n : ℚ) < D * w := lt_of_le_of_lt hn e1
    cases op <;> simp only [Cmp.holds, ge_iff_le, gt_iff_lt] <;>
      constructor <;> intro hh <;> first | linarith | exact a1.le | exact a2.le | exact a1 | exact a2

theorem eval_iff {ν μ : Valuation} (hD : 0 < D) (h : REq D M ν μ) :
    ∀ γ : ClockCond, GInt D M γ → (γ.eval ν ↔ γ.eval μ)
  | .top, _ => Iff.rfl
  | .atom z op num den, ⟨n, hn, hnM⟩ => by
    obtain ⟨φ, hφ, hd, hr⟩ := h
    simp only [ClockCond.eval]
    constructor
    · rintro ⟨v, hv, hop⟩
      have : (μ z).isSome := by rw [← hd z, hv]; rfl
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
      exact ⟨w, hw, (holds_iff_of_relV hD hφ (hr z v w hv hw) hn hnM op).mp hop⟩
    · rintro ⟨w, hw, hop⟩
      have : (ν z).isSome := by rw [hd z, hw]; rfl
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
      exact ⟨v, hv, (holds_iff_of_relV hD hφ (hr z v w hv hw) hn hnM op).mpr hop⟩
  | .and γ₁ γ₂, ⟨h1, h2⟩ => by
    simp only [ClockCond.eval]; rw [eval_iff hD h γ₁ h1, eval_iff hD h γ₂ h2]
  | .or γ₁ γ₂, ⟨h1, h2⟩ => by
    simp only [ClockCond.eval]; rw [eval_iff hD h γ₁ h1, eval_iff hD h γ₂ h2]

theorem sat_iff {ν μ : Valuation} (hD : 0 < D) (h : REq D M ν μ) (γ : ClockCond)
    (hγ : GInt D M γ) : ClockCond.Sat ν γ ↔ ClockCond.Sat μ γ := by
  obtain ⟨φ, hφ, hd, hr⟩ := h
  show ((∀ z ∈ γ.clocks, (ν z).isSome) ∧ γ.eval ν) ↔ ((∀ z ∈ γ.clocks, (μ z).isSome) ∧ γ.eval μ)
  rw [eval_iff hD ⟨φ, hφ, hd, hr⟩ γ hγ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun z hz => by rw [← hd z]; exact h1 z hz, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun z hz => by rw [hd z]; exact h1 z hz, h2⟩

/-! ### The region conditions -/

/-- The region equivalence: same domain, same cap status, same integer part
and zero fractional part below the cap, same order of fractional parts. -/
def RegEq (D M : ℚ) (ν μ : Valuation) : Prop :=
  SameDom ν μ ∧
  (∀ z v w, ν z = some v → μ z = some w →
    (M < D * v ↔ M < D * w) ∧
    (D * v ≤ M → ⌊D * v⌋ = ⌊D * w⌋ ∧ (Int.fract (D * v) = 0 ↔ Int.fract (D * w) = 0))) ∧
  (∀ z z' v v' w w', ν z = some v → ν z' = some v' → μ z = some w → μ z' = some w' →
    D * v ≤ M → D * v' ≤ M →
    (Int.fract (D * v) ≤ Int.fract (D * v') ↔ Int.fract (D * w) ≤ Int.fract (D * w')))

theorem regEq_of_REq {ν μ : Valuation} (h : REq D M ν μ) : RegEq D M ν μ := by
  obtain ⟨φ, hφ, hd, hr⟩ := h
  have small : ∀ z v w, ν z = some v → μ z = some w → D * v ≤ M →
      D * w = φ (D * v) := by
    intro z v w hv hw hs
    rcases hr z v w hv hw with ⟨-, e⟩ | ⟨h1, -⟩
    · exact e
    · exact absurd h1 (not_lt.mpr hs)
  refine ⟨hd, fun z v w hv hw => ?_, fun z z' v v' w w' hv hv' hw hw' hs hs' => ?_⟩
  · rcases hr z v w hv hw with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have hw' : D * w ≤ M := by rw [e1, ← hφ.natc M]; exact hφ.mono.monotone h1
      refine ⟨⟨fun hh => absurd hh (not_lt.mpr h1), fun hh => absurd hh (not_lt.mpr hw')⟩,
        fun _ => ⟨by rw [e1, hφ.floor_eq], ?_⟩⟩
      rw [e1, hφ.fract_eq]
      constructor
      · intro h0; rw [h0, hφ.zero]
      · intro h0
        rw [← hφ.zero] at h0
        exact hφ.mono.injective h0
    · exact ⟨⟨fun _ => e1, fun _ => h1⟩, fun hh => absurd h1 (not_lt.mpr hh)⟩
  · rw [small z v w hv hw hs, small z' v' w' hv' hw' hs', hφ.fract_eq, hφ.fract_eq]
    exact hφ.mono.le_iff_le.symm

/-- The value of a defined clock. -/
def val (ν : Valuation) (z : ℕ) : ℚ := (ν z).getD 0

theorem val_of {ν : Valuation} {z : ℕ} {v : ℚ} (h : ν z = some v) : val ν z = v := by
  simp [val, h]

open Classical in
theorem REq_of_regEq {ν μ : Valuation} (Z : Finset ℕ) (hZ : ∀ z, (ν z).isSome → z ∈ Z)
    (h : RegEq D M ν μ) : REq D M ν μ := by
  obtain ⟨hd, h1, h2⟩ := h
  -- small clocks
  let Sm : ℕ → Prop := fun z => ∃ v, ν z = some v ∧ D * v ≤ M
  let X : Finset ℚ := insert 0 ((Z.filter Sm).image fun z => Int.fract (D * val ν z))
  let g : ℚ → ℚ := fun x =>
    if hx : ∃ z ∈ Z, Sm z ∧ Int.fract (D * val ν z) = x then
      Int.fract (D * val μ (Classical.choose hx)) else x
  have hμ : ∀ z, Sm z → ∃ w, μ z = some w := by
    intro z ⟨v, hv, _⟩
    have : (μ z).isSome := by rw [← hd z, hv]; rfl
    exact Option.isSome_iff_exists.mp this
  have hg_eq : ∀ z ∈ Z, Sm z → g (Int.fract (D * val ν z)) = Int.fract (D * val μ z) := by
    intro z hz hs
    have hx : ∃ z' ∈ Z, Sm z' ∧ Int.fract (D * val ν z') = Int.fract (D * val ν z) :=
      ⟨z, hz, hs, rfl⟩
    simp only [g, hx, dif_pos]
    obtain ⟨-, hs', he⟩ := Classical.choose_spec hx
    set z' := Classical.choose hx
    obtain ⟨v, hv, hvs⟩ := hs
    obtain ⟨v', hv', hvs'⟩ := hs'
    obtain ⟨w, hw⟩ := hμ z ⟨v, hv, hvs⟩
    obtain ⟨w', hw'⟩ := hμ z' ⟨v', hv', hvs'⟩
    rw [val_of hv, val_of hv'] at he
    rw [val_of hw, val_of hw']
    have a := (h2 z z' v v' w w' hv hv' hw hw' hvs hvs').mp he.symm.le
    have b := (h2 z' z v' v w' w hv' hv hw' hw hvs' hvs).mp he.le
    exact le_antisymm b a
  have hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hg : ∀ x ∈ X, 0 ≤ g x ∧ g x < 1 := by
    intro x hx
    simp only [g]
    split_ifs
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · exact hX x hx
  have hg0 : g 0 = 0 := by
    simp only [g]
    split_ifs with hx
    · obtain ⟨hz, hs, he⟩ := Classical.choose_spec hx
      set z := Classical.choose hx
      obtain ⟨v, hv, hvs⟩ := hs
      obtain ⟨w, hw⟩ := hμ z ⟨v, hv, hvs⟩
      rw [val_of hv] at he
      rw [val_of hw]
      exact ((h1 z v w hv hw).2 hvs).2.mp he
    · rfl
  have hmono : ∀ x ∈ X, ∀ y ∈ X, x < y → g x < g y := by
    intro x hx y hy hxy
    have gen : ∀ x ∈ X, x = 0 ∨ ∃ z ∈ Z, Sm z ∧ Int.fract (D * val ν z) = x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl rfl
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        exact Or.inr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2, rfl⟩
    rcases gen y hy with rfl | ⟨z2, hz2, hs2, rfl⟩
    · exact absurd hxy (not_lt.mpr (hX x hx).1)
    rw [hg_eq z2 hz2 hs2]
    obtain ⟨v2, hv2, hvs2⟩ := hs2
    obtain ⟨w2, hw2⟩ := hμ z2 ⟨v2, hv2, hvs2⟩
    rw [val_of hv2] at hxy
    rw [val_of hw2]
    rcases gen x hx with rfl | ⟨z1, hz1, hs1, rfl⟩
    · rw [hg0]
      rcases lt_or_eq_of_le (Int.fract_nonneg (D * w2)) with hh | hh
      · exact hh
      · exact absurd (((h1 z2 v2 w2 hv2 hw2).2 hvs2).2.mpr hh.symm) hxy.ne'
    · rw [hg_eq z1 hz1 hs1]
      obtain ⟨v1, hv1, hvs1⟩ := hs1
      obtain ⟨w1, hw1⟩ := hμ z1 ⟨v1, hv1, hvs1⟩
      rw [val_of hv1] at hxy
      rw [val_of hw1]
      by_contra hc
      exact absurd ((h2 z2 z1 v2 v1 w2 w1 hv2 hv1 hw2 hw1 hvs2 hvs1).mpr (not_lt.mp hc))
        (not_le.mpr hxy)
  obtain ⟨φ, hφ, hφX⟩ := exists_phi hX hg hmono (Finset.mem_insert_self 0 _) hg0
  refine ⟨φ, hφ, hd, fun z v w hv hw => ?_⟩
  by_cases hs : D * v ≤ M
  · refine Or.inl ⟨hs, ?_⟩
    have hzZ : z ∈ Z := hZ z (by rw [hv]; rfl)
    have hSm : Sm z := ⟨v, hv, hs⟩
    have hmem : Int.fract (D * val ν z) ∈ X :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, hSm⟩, rfl⟩)
    have := hφX _ hmem ⌊D * v⌋
    rw [hg_eq z hzZ hSm, val_of hv, val_of hw, Int.floor_add_fract,
      ((h1 z v w hv hw).2 hs).1] at this
    rw [this, Int.floor_add_fract]
  · exact Or.inr ⟨not_le.mp hs, (h1 z v w hv hw).1.mp (not_le.mp hs)⟩

end Proof
