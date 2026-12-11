import Mathlib

/-! # Elementary facts on Mathlib's `Poly`: finite support, growth bound, congruences,
and finitely many dummy variables in Diophantine definitions. -/

open Dioph Function

namespace DPRM

local infixr:65 " ⊗ " => Sum.elim

variable {γ : Type}

theorem list_sum_map_le_append_left (L L' : List γ) (x : γ → ℕ) :
    (L.map x).sum ≤ ((L ++ L').map x).sum := by simp

theorem list_sum_map_le_append_right (L L' : List γ) (x : γ → ℕ) :
    (L'.map x).sum ≤ ((L ++ L').map x).sum := by simp

/-- Every polynomial depends on finitely many variables and is bounded by a polynomial in
the sum of these variables. -/
theorem poly_support_bound (p : Poly γ) : ∃ (L : List γ) (C d : ℕ),
    (∀ x y : γ → ℕ, (∀ i ∈ L, x i = y i) → p x = p y) ∧
    ∀ x, (p x).natAbs ≤ C * (1 + (L.map x).sum) ^ d := by
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨[i], 1, 1, fun x y h => by simp [h i (by simp)], fun x => ?_⟩
    simp
  | H2 n =>
    exact ⟨[], n.natAbs, 0, fun x y _ => by simp, fun x => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨Lf, Cf, df, hf1, hf2⟩ := hf
    obtain ⟨Lg, Cg, dg, hg1, hg2⟩ := hg
    refine ⟨Lf ++ Lg, Cf + Cg, df + dg, fun x y h => ?_, fun x => ?_⟩
    · simp only [sub_apply]
      rw [hf1 x y fun i hi => h i (List.mem_append_left _ hi),
        hg1 x y fun i hi => h i (List.mem_append_right _ hi)]
    · simp only [sub_apply]
      set B := 1 + ((Lf ++ Lg).map x).sum
      have hB1 : 1 ≤ B := by omega
      have hBf : 1 + (Lf.map x).sum ≤ B := by
        have := list_sum_map_le_append_left Lf Lg x; omega
      have hBg : 1 + (Lg.map x).sum ≤ B := by
        have := list_sum_map_le_append_right Lf Lg x; omega
      calc (f x - g x).natAbs ≤ (f x).natAbs + (g x).natAbs := Int.natAbs_sub_le _ _
        _ ≤ Cf * (1 + (Lf.map x).sum) ^ df + Cg * (1 + (Lg.map x).sum) ^ dg :=
            Nat.add_le_add (hf2 x) (hg2 x)
        _ ≤ Cf * B ^ (df + dg) + Cg * B ^ (df + dg) := by
            apply Nat.add_le_add
            · apply Nat.mul_le_mul_left
              calc (1 + (Lf.map x).sum) ^ df ≤ B ^ df := Nat.pow_le_pow_left hBf _
                _ ≤ B ^ (df + dg) := Nat.pow_le_pow_right hB1 (by omega)
            · apply Nat.mul_le_mul_left
              calc (1 + (Lg.map x).sum) ^ dg ≤ B ^ dg := Nat.pow_le_pow_left hBg _
                _ ≤ B ^ (df + dg) := Nat.pow_le_pow_right hB1 (by omega)
        _ = (Cf + Cg) * B ^ (df + dg) := by ring
  | H4 f g hf hg =>
    obtain ⟨Lf, Cf, df, hf1, hf2⟩ := hf
    obtain ⟨Lg, Cg, dg, hg1, hg2⟩ := hg
    refine ⟨Lf ++ Lg, Cf * Cg, df + dg, fun x y h => ?_, fun x => ?_⟩
    · simp only [mul_apply]
      rw [hf1 x y fun i hi => h i (List.mem_append_left _ hi),
        hg1 x y fun i hi => h i (List.mem_append_right _ hi)]
    · simp only [mul_apply]
      set B := 1 + ((Lf ++ Lg).map x).sum
      have hBf : 1 + (Lf.map x).sum ≤ B := by
        have := list_sum_map_le_append_left Lf Lg x; omega
      have hBg : 1 + (Lg.map x).sum ≤ B := by
        have := list_sum_map_le_append_right Lf Lg x; omega
      rw [Int.natAbs_mul]
      calc (f x).natAbs * (g x).natAbs
          ≤ (Cf * (1 + (Lf.map x).sum) ^ df) * (Cg * (1 + (Lg.map x).sum) ^ dg) :=
            Nat.mul_le_mul (hf2 x) (hg2 x)
        _ ≤ (Cf * B ^ df) * (Cg * B ^ dg) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBf _)
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBg _)
        _ = Cf * Cg * B ^ (df + dg) := by ring

/-- Polynomials respect congruences. -/
theorem poly_modEq (p : Poly γ) (m : ℕ) (x y : γ → ℕ) (h : ∀ i, x i ≡ y i [MOD m]) :
    p x ≡ p y [ZMOD m] := by
  induction p using Poly.induction with
  | H1 i => simpa using (Int.natCast_modEq_iff.mpr (h i))
  | H2 n => simp only [Poly.const_apply]; rfl
  | H3 f g hf hg => simpa using Int.ModEq.sub hf hg
  | H4 f g hf hg => simpa using Int.ModEq.mul hf hg

/-- A Diophantine set can be defined with finitely many dummy variables. -/
theorem dioph_fin_dummies {α : Type} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (n : ℕ) (p : Poly (α ⊕ Fin n)), ∀ v, v ∈ S ↔ ∃ t, p (v ⊗ t) = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := d
  obtain ⟨L, -, -, hL, -⟩ := poly_support_bound p
  set Lb : List β := L.filterMap (Sum.elim (fun _ => none) some) with hLb
  have memLb : ∀ b, Sum.inr b ∈ L → b ∈ Lb := by
    intro b hb
    rw [hLb, List.mem_filterMap]
    exact ⟨Sum.inr b, hb, rfl⟩
  let n := Lb.length + 1
  let idx : β → Fin n := fun b =>
    if h : b ∈ Lb then ⟨Lb.idxOf b, by have := List.idxOf_lt_length_of_mem h; omega⟩
    else ⟨Lb.length, by omega⟩
  let g : α ⊕ β → α ⊕ Fin n := Sum.elim Sum.inl (Sum.inr ∘ idx)
  refine ⟨n, p.map g, fun v => (hp v).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    let t' : Fin n → ℕ := fun i => if h : (i : ℕ) < Lb.length then t Lb[i] else 0
    refine ⟨t', ?_⟩
    rw [Poly.map_apply, ← ht]
    apply hL
    intro i hi
    rcases i with a | b
    · rfl
    · have hb := memLb b hi
      simp [g, idx, hb, t', List.idxOf_lt_length_of_mem hb]
  · rintro ⟨t, ht⟩
    refine ⟨t ∘ idx, ?_⟩
    rw [Poly.map_apply] at ht
    convert ht using 2
    funext i
    rcases i with a | b <;> rfl

end DPRM
