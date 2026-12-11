import Proof.Preact

/-!
# Rounding a fractional cut

`Φ f = ∑_{(a, b) arc, a ≠ b} max 0 (f a - f b)` is convex in every coordinate,
so on `[0, 1]^A` it is bounded by its value at some vertex, that is, by the
size of some cut. This replaces Claim 2 of the paper's proof.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

open Classical

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Fintype A]

/-- The fractional cut value. -/
def Φ (f : A → ℝ) : ℝ := ∑ p : AdjP A, max 0 (f p.1.1 - f p.1.2)

/-- The indicator of a set. -/
def ind (S : A → Prop) (a : A) : ℝ := if S a then 1 else 0

theorem max_convex (t X Y : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 ((1 - t) * X + t * Y) ≤ (1 - t) * max 0 X + t * max 0 Y := by
  have h1 : (1 - t) * X ≤ (1 - t) * max 0 X :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have h2 : t * Y ≤ t * max 0 Y := mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
  have h3 : 0 ≤ (1 - t) * max 0 X := mul_nonneg (by linarith) (le_max_left _ _)
  have h4 : 0 ≤ t * max 0 Y := mul_nonneg ht0 (le_max_left _ _)
  exact max_le (by linarith) (by linarith)

theorem Φ_convex (f f0 f1 : A → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ c, f c = (1 - t) * f0 c + t * f1 c) : Φ f ≤ (1 - t) * Φ f0 + t * Φ f1 := by
  unfold Φ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have := max_convex t (f0 p.1.1 - f0 p.1.2) (f1 p.1.1 - f1 p.1.2) ht0 ht1
  rw [h, h]
  convert this using 2
  ring

theorem round_aux (T : Finset A) : ∀ f : A → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
    (∀ a, a ∉ T → f a = 0 ∨ f a = 1) → ∃ S : A → Prop, Φ f ≤ Φ (ind S) := by
  induction T using Finset.induction_on with
  | empty =>
    intro f _ hT
    refine ⟨fun a => f a = 1, le_of_eq ?_⟩
    congr 1
    funext p
    have e : ∀ a, f a = ind (fun a => f a = 1) a := by
      intro a
      rcases hT a (Finset.notMem_empty a) with h | h <;> simp [ind, h]
    exact e p
  | insert a T ha ih =>
    intro f hf hT
    set t := f a
    have hT' : ∀ (c : ℝ), (c = 0 ∨ c = 1) → ∀ b, b ∉ T →
        Function.update f a c b = 0 ∨ Function.update f a c b = 1 := by
      intro c hc b hb
      by_cases hba : b = a
      · subst hba; simpa using hc
      · rw [Function.update_of_ne hba]
        exact hT b (by simp [hba, hb])
    have hf' : ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ b,
        0 ≤ Function.update f a c b ∧ Function.update f a c b ≤ 1 := by
      intro c h0 h1 b
      by_cases hba : b = a
      · subst hba; simp [h0, h1]
      · rw [Function.update_of_ne hba]; exact hf b
    obtain ⟨S0, h0⟩ := ih _ (hf' 0 le_rfl zero_le_one) (hT' 0 (Or.inl rfl))
    obtain ⟨S1, h1⟩ := ih _ (hf' 1 zero_le_one le_rfl) (hT' 1 (Or.inr rfl))
    have hconv := Φ_convex f (Function.update f a 0) (Function.update f a 1) t (hf a).1 (hf a).2
      (by
        intro c
        by_cases hca : c = a
        · subst hca; simp [t]
        · simp [Function.update_of_ne hca]; ring)
    by_cases hle : Φ (Function.update f a 0) ≤ Φ (Function.update f a 1)
    · refine ⟨S1, ?_⟩
      have : (1 - t) * Φ (Function.update f a 0) ≤ (1 - t) * Φ (Function.update f a 1) :=
        mul_le_mul_of_nonneg_left hle (by linarith [(hf a).2])
      linarith
    · refine ⟨S0, ?_⟩
      have : t * Φ (Function.update f a 1) ≤ t * Φ (Function.update f a 0) :=
        mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hle)) (hf a).1
      linarith

theorem round (f : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : ∃ S : A → Prop, Φ f ≤ Φ (ind S) :=
  round_aux Finset.univ f hf (fun a ha => absurd (Finset.mem_univ a) ha)

/-- The value of `Φ` at a vertex is the size of a cut. -/
theorem Φ_ind (S : A → Prop) :
    Φ (ind S) = ({p : A × A | CutRel MAGAdj S p.1 p.2}.ncard : ℝ) := by
  unfold Φ
  have h1 : ∀ p : AdjP A, max 0 (ind S p.1.1 - ind S p.1.2) =
      if S p.1.1 ∧ ¬ S p.1.2 then 1 else 0 := by
    intro p
    by_cases ha : S p.1.1 <;> by_cases hb : S p.1.2 <;> simp [ind, ha, hb]
  simp_rw [h1]
  rw [Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  refine Set.ncard_congr (fun p _ => p.1) ?_ ?_ ?_
  · rintro p ⟨h1, h2⟩
    exact ⟨p.2.1, h1, h2⟩
  · intro p q _ _ h
    exact Subtype.ext h
  · rintro p ⟨hadj, h1, h2⟩
    refine ⟨⟨p, hadj, fun he => h2 (he ▸ h1)⟩, ⟨h1, h2⟩, rfl⟩

/-- The number of marked pairs. -/
theorem card_markP : (Fintype.card (MarkP A) : ℝ) = ({p : A × A | MAGMarked p.1 p.2}.ncard : ℝ) := by
  congr 1
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  rfl

end FNNRed

end
