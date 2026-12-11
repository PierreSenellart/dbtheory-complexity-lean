import Proof.Grid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Counterfactual points on a grid

If some `y` lies within ℓ₁ distance `ℓ` of `e x₀` and satisfies the comparisons
`d(y, e a) − d(y, e b) ≥ η` for `(a, b) ∈ Cmp` (with `η ≥ 0`), then so does some `z` whose
coordinates lie in `(1/(Δ · Kc (|Cmp| + 1))) ℤ`, as soon as `Δ` clears the denominators of all
the points and of `ℓ` (`grid_point`). The signs of `y − e p` are frozen, which makes every
distance linear, and `grid_extreme` is applied to the polytope of the points with these signs,
maximizing a slack `ε` below all the comparisons.
-/

namespace CF.Grid

open Matrix Finset

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

/-- The ℓ₁ distance. -/
def dl1 (u v : ι → ℝ) : ℝ := ∑ c, |u c - v c|

theorem abs_le_dl1 (u v : ι → ℝ) (c : ι) : |u c - v c| ≤ dl1 u v :=
  Finset.single_le_sum (f := fun c => |u c - v c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

set_option maxHeartbeats 2000000 in
/-- **Counterfactual points on a grid.** -/
theorem grid_point (e : Pt → ι → ℝ) (x₀ : Pt) (ℓ : ℝ) (Cmp : Finset (Pt × Pt))
    (hC : Cmp.Nonempty) (Δ : ℕ) (he : ∀ p c, ∃ n : ℤ, e p c * Δ = n)
    (hℓ : ∃ n : ℤ, ℓ * Δ = n) (η : ℝ) (hη : 0 ≤ η) (y : ι → ℝ) (hy : dl1 y (e x₀) ≤ ℓ)
    (hcmp : ∀ ab ∈ Cmp, η ≤ dl1 y (e ab.1) - dl1 y (e ab.2)) :
    ∃ z : ι → ℝ, dl1 z (e x₀) ≤ ℓ ∧ (∀ ab ∈ Cmp, η ≤ dl1 z (e ab.1) - dl1 z (e ab.2)) ∧
      ∀ c, ∃ n : ℤ, z c * (Δ * Kc (Cmp.card + 1)) = n := by
  classical
  -- the frozen signs
  let σ : Pt → ι → ℤ := fun p c => if e p c ≤ y c then 1 else -1
  have hσ : ∀ p c, (σ p c : ℝ) * (y c - e p c) = |y c - e p c| := by
    intro p c
    simp only [σ]
    split_ifs with h
    · simp [abs_of_nonneg (sub_nonneg.mpr h)]
    · push Not at h
      simp [abs_of_neg (sub_neg.mpr h)]
  have hσ1 : ∀ p c, σ p c = 1 ∨ σ p c = -1 := by
    intro p c; simp only [σ]; split_ifs <;> simp
  -- the rows
  let Cm := {ab // ab ∈ Cmp}
  let R := (Pt × ι) ⊕ (Unit ⊕ (Cm ⊕ Unit))
  let α : R → Option ι → ℤ
    | .inl (p, c) => fun k => match k with
      | some c' => if c' = c then σ p c else 0
      | none => 0
    | .inr (.inl _) => fun k => match k with
      | some c' => -σ x₀ c'
      | none => 0
    | .inr (.inr (.inl ab)) => fun k => match k with
      | some c' => σ ab.1.1 c' - σ ab.1.2 c'
      | none => -1
    | .inr (.inr (.inr _)) => fun k => match k with
      | some _ => 0
      | none => 1
  let β : R → ℝ
    | .inl (p, c) => σ p c * e p c
    | .inr (.inl _) => -ℓ - ∑ c, (σ x₀ c : ℝ) * e x₀ c
    | .inr (.inr (.inl ab)) => ∑ c, ((σ ab.1.1 c : ℝ) * e ab.1.1 c - σ ab.1.2 c * e ab.1.2 c)
    | .inr (.inr (.inr _)) => 0
  let unit : R → Prop
    | .inl _ => True
    | .inr (.inr (.inr _)) => True
    | _ => False
  have rowv_eq : ∀ (r : R) (v : Option ι → ℝ), rowv α r v =
      (α r none : ℝ) * v none + ∑ c, (α r (some c) : ℝ) * v (some c) := by
    intro r v
    rw [rowv, Fintype.sum_option]
  -- the rows, read on a point
  have hrow_unit : ∀ (p : Pt) (c : ι) (v : Option ι → ℝ),
      rowv α (.inl (p, c)) v = σ p c * v (some c) := by
    intro p c v
    rw [rowv_eq]
    simp only [α, Int.cast_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · simp
  have hrow_cost : ∀ (u : Unit) (v : Option ι → ℝ),
      rowv α (.inr (.inl u)) v = -∑ c, (σ x₀ c : ℝ) * v (some c) := by
    intro u v
    rw [rowv_eq]
    simp [α, Finset.sum_neg_distrib]
  have hrow_cmp : ∀ (ab : Cm) (v : Option ι → ℝ),
      rowv α (.inr (.inr (.inl ab))) v =
        -v none + ∑ c, ((σ ab.1.1 c : ℝ) - σ ab.1.2 c) * v (some c) := by
    intro ab v
    rw [rowv_eq]
    simp [α]
  have hrow_eps : ∀ (u : Unit) (v : Option ι → ℝ), rowv α (.inr (.inr (.inr u))) v = v none := by
    intro u v
    rw [rowv_eq]
    simp [α]
  -- membership in the polytope, read off
  have hmem : ∀ v : Option ι → ℝ, v ∈ Poly α β ↔
      (∀ p c, σ p c * e p c ≤ σ p c * v (some c)) ∧
      (∑ c, (σ x₀ c : ℝ) * (v (some c) - e x₀ c) ≤ ℓ) ∧
      (∀ ab ∈ Cmp, v none ≤ ∑ c, ((σ ab.1 c : ℝ) * (v (some c) - e ab.1 c) -
        σ ab.2 c * (v (some c) - e ab.2 c))) ∧ 0 ≤ v none := by
    intro v
    simp only [Poly, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun p c => ?_, ?_, fun ab hab => ?_, ?_⟩
      · have := h (.inl (p, c)); rwa [hrow_unit] at this
      · have := h (.inr (.inl ())); rw [hrow_cost] at this
        simp only [β] at this
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      · have := h (.inr (.inr (.inl ⟨ab, hab⟩))); rw [hrow_cmp] at this
        simp only [β] at this
        have e1 : ∑ c, ((σ ab.1 c : ℝ) * (v (some c) - e ab.1 c) -
            σ ab.2 c * (v (some c) - e ab.2 c)) =
            ∑ c, ((σ ab.1 c : ℝ) - σ ab.2 c) * v (some c) -
              ∑ c, ((σ ab.1 c : ℝ) * e ab.1 c - σ ab.2 c * e ab.2 c) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        rw [e1]
        linarith
      · have := h (.inr (.inr (.inr ()))); rwa [hrow_eps] at this
    · rintro ⟨h1, h2, h3, h4⟩ r
      rcases r with ⟨p, c⟩ | u | ab | u
      · rw [hrow_unit]; exact h1 p c
      · rw [hrow_cost]
        simp only [β]
        simp only [mul_sub, Finset.sum_sub_distrib] at h2
        linarith
      · rw [hrow_cmp]
        simp only [β]
        have := h3 ab.1 ab.2
        have e1 : ∑ c, ((σ ab.1.1 c : ℝ) * (v (some c) - e ab.1.1 c) -
            σ ab.1.2 c * (v (some c) - e ab.1.2 c)) =
            ∑ c, ((σ ab.1.1 c : ℝ) - σ ab.1.2 c) * v (some c) -
              ∑ c, ((σ ab.1.1 c : ℝ) * e ab.1.1 c - σ ab.1.2 c * e ab.1.2 c) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        rw [e1] at this
        linarith
      · rw [hrow_eps]; exact h4
  -- on the polytope, the frozen signs give the distances
  have hsgn : ∀ v ∈ Poly α β, ∀ p c, (σ p c : ℝ) * (v (some c) - e p c) = |v (some c) - e p c| := by
    intro v hv p c
    have h := ((hmem v).mp hv).1 p c
    rcases hσ1 p c with h1 | h1
    · rw [h1] at h ⊢
      simp only [Int.cast_one, one_mul] at h ⊢
      rw [abs_of_nonneg (by linarith)]
    · rw [h1] at h ⊢
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul] at h ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
  have hdist : ∀ v ∈ Poly α β, ∀ p, ∑ c, (σ p c : ℝ) * (v (some c) - e p c) =
      dl1 (fun c => v (some c)) (e p) := by
    intro v hv p
    exact Finset.sum_congr rfl fun c _ => hsgn v hv p c
  -- the point of `y`
  let vy : Option ι → ℝ := fun k => match k with
    | some c => y c
    | none => η
  have hvy : vy ∈ Poly α β := by
    rw [hmem]
    refine ⟨fun p c => ?_, ?_, fun ab hab => ?_, hη⟩
    · have := hσ p c
      have := abs_nonneg (y c - e p c)
      simp only [vy]
      nlinarith
    · simp only [vy]
      rw [show ∑ c, (σ x₀ c : ℝ) * (y c - e x₀ c) = dl1 y (e x₀) from
        Finset.sum_congr rfl fun c _ => hσ x₀ c]
      exact hy
    · simp only [vy]
      rw [Finset.sum_sub_distrib, show ∑ c, (σ ab.1 c : ℝ) * (y c - e ab.1 c) = dl1 y (e ab.1) from
        Finset.sum_congr rfl fun c _ => hσ ab.1 c,
        show ∑ c, (σ ab.2 c : ℝ) * (y c - e ab.2 c) = dl1 y (e ab.2) from
        Finset.sum_congr rfl fun c _ => hσ ab.2 c]
      exact hcmp ab hab
  -- boundedness
  obtain ⟨ab₀, hab₀⟩ := hC
  have hbdd : Bornology.IsBounded (Poly α β) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ c, (|e x₀ c| + |ℓ|) + dl1 (e ab₀.1) (e ab₀.2) + |ℓ|, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbd : 0 ≤ ∑ c, (|e x₀ c| + |ℓ|) + dl1 (e ab₀.1) (e ab₀.2) + |ℓ| := by
      have : 0 ≤ ∑ c, (|e x₀ c| + |ℓ|) := Finset.sum_nonneg fun _ _ => by positivity
      have : 0 ≤ dl1 (e ab₀.1) (e ab₀.2) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    refine (pi_norm_le_iff_of_nonneg hbd).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    obtain ⟨h1, h2, h3, h4⟩ := (hmem v).mp hv
    rw [hdist v hv] at h2
    rcases k with _ | c
    · have h5 := h3 ab₀ hab₀
      simp only [mul_sub] at h5
      have hle : ∑ c, ((σ ab₀.1 c : ℝ) * (v (some c) - e ab₀.1 c) -
          σ ab₀.2 c * (v (some c) - e ab₀.2 c)) ≤ dl1 (e ab₀.1) (e ab₀.2) := by
        rw [Finset.sum_sub_distrib, hdist v hv, hdist v hv]
        rw [dl1, dl1, dl1, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        have := abs_sub_abs_le_abs_sub (v (some c) - e ab₀.1 c) (v (some c) - e ab₀.2 c)
        have h' : v (some c) - e ab₀.1 c - (v (some c) - e ab₀.2 c) = -(e ab₀.1 c - e ab₀.2 c) := by
          ring
        rw [h', abs_neg] at this
        exact this
      have h3' := h3 ab₀ hab₀
      rw [abs_of_nonneg h4]
      have : 0 ≤ ∑ c, (|e x₀ c| + |ℓ|) := Finset.sum_nonneg fun _ _ => by positivity
      have : 0 ≤ |ℓ| := abs_nonneg ℓ
      linarith
    · have hc := abs_le_dl1 (fun c => v (some c)) (e x₀) c
      have hc2 : |v (some c)| ≤ |e x₀ c| + |ℓ| := by
        have := abs_sub_abs_le_abs_sub (v (some c)) (e x₀ c)
        have := le_abs_self ℓ
        linarith
      have : |e x₀ c| + |ℓ| ≤ ∑ c, (|e x₀ c| + |ℓ|) :=
        Finset.single_le_sum (f := fun c => |e x₀ c| + |ℓ|) (fun _ _ => by positivity)
          (Finset.mem_univ c)
      have : 0 ≤ dl1 (e ab₀.1) (e ab₀.2) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : 0 ≤ |ℓ| := abs_nonneg ℓ
      linarith
  -- apply the grid lemma, maximizing `ε`
  have hβ : ∀ r, ∃ n : ℤ, β r * Δ = n := by
    choose g hg using he
    obtain ⟨nℓ, hnℓ⟩ := hℓ
    intro r
    rcases r with ⟨p, c⟩ | u | ab | u
    · exact ⟨σ p c * g p c, by simp only [β]; rw [mul_assoc, hg]; push_cast; ring⟩
    · refine ⟨-nℓ - ∑ c, σ x₀ c * g x₀ c, ?_⟩
      simp only [β, sub_mul, neg_mul, Finset.sum_mul, hnℓ]
      push_cast
      rw [← Finset.sum_congr rfl fun c _ => show (σ x₀ c : ℝ) * e x₀ c * Δ = σ x₀ c * g x₀ c by
        rw [mul_assoc, hg]]
    · refine ⟨∑ c, (σ ab.1.1 c * g ab.1.1 c - σ ab.1.2 c * g ab.1.2 c), ?_⟩
      simp only [β, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sub_mul, mul_assoc, mul_assoc, hg, hg]
    · exact ⟨0, by simp [β]⟩
  have hunit : ∀ r, unit r → ∃ k, (α r k = 1 ∨ α r k = -1) ∧ ∀ k', k' ≠ k → α r k' = 0 := by
    intro r hr
    rcases r with ⟨p, c⟩ | u | ab | u
    · refine ⟨some c, by simpa [α] using hσ1 p c, fun k hk => ?_⟩
      rcases k with _ | c'
      · rfl
      · have : c' ≠ c := fun h => hk (h ▸ rfl)
        simp [α, this]
    · exact absurd hr (by simp [unit])
    · exact absurd hr (by simp [unit])
    · refine ⟨none, Or.inl rfl, fun k hk => ?_⟩
      rcases k with _ | c'
      · exact absurd rfl hk
      · rfl
  have hgen : ∀ r, ¬ unit r → ∀ k, |α r k| ≤ 2 := by
    intro r hr k
    rcases r with ⟨p, c⟩ | u | ab | u
    · exact absurd trivial hr
    · rcases k with _ | c'
      · simp [α]
      · rcases hσ1 x₀ c' with h | h <;> simp [α, h]
    · rcases k with _ | c'
      · simp [α]
      · rcases hσ1 ab.1.1 c' with h | h <;> rcases hσ1 ab.1.2 c' with h' | h' <;> simp [α, h, h']
    · exact absurd trivial hr
  have hm : Fintype.card {r // ¬ unit r} ≤ Cmp.card + 1 := by
    let g : {r // ¬ unit r} → Option Cm := fun r => match r with
      | ⟨.inr (.inr (.inl ab)), _⟩ => some ab
      | _ => none
    have hg : Function.Injective g := by
      rintro ⟨r, hr⟩ ⟨r', hr'⟩ h
      rcases r with ⟨p, c⟩ | u | ab | u
      · exact absurd trivial hr
      · rcases r' with ⟨p', c'⟩ | u' | ab' | u'
        · exact absurd trivial hr'
        · rfl
        · exact absurd (h : (none : Option Cm) = some ab') (by simp)
        · exact absurd trivial hr'
      · rcases r' with ⟨p', c'⟩ | u' | ab' | u'
        · exact absurd trivial hr'
        · exact absurd (h : (some ab : Option Cm) = none) (by simp)
        · have : ab = ab' := Option.some.inj (h : (some ab : Option Cm) = some ab')
          subst this
          rfl
        · exact absurd trivial hr'
      · exact absurd trivial hr
    have := Fintype.card_le_of_injective g hg
    simpa [Fintype.card_option, Cm] using this
  obtain ⟨v, hvP, hvmax, hvgrid⟩ := grid_extreme α β Δ hβ unit hunit hgen (Cmp.card + 1) hm
    (fun k => if k = none then 1 else 0) ⟨vy, hvy⟩ hbdd
  have hη' : η ≤ v none := by
    have := hvmax vy hvy
    simpa [Fintype.sum_option, vy] using this
  obtain ⟨h1, h2, h3, h4⟩ := (hmem v).mp hvP
  refine ⟨fun c => v (some c), ?_, fun ab hab => ?_, fun c => hvgrid (some c)⟩
  · rw [← hdist v hvP]; exact h2
  · have := h3 ab hab
    rw [Finset.sum_sub_distrib, hdist v hvP, hdist v hvP] at this
    linarith

end CF.Grid
