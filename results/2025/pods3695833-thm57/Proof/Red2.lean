import Proof.Red1
import Proof.Combi

/-!
# Semantics of the interpretation
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Sem

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev B (A : Type) [Language.setSystem.Structure A] [LinearOrder A] := interp.MapRel A

/-- Tag of a point. -/
def tg (x : B A) : Tg := x.1.1
/-- Coordinates of a point. -/
def cw (x : B A) : Fin 2 → A := x.1.2

theorem relMap_B {n : ℕ} (R : Spec.diversityInst.Relations n) (xs : Fin n → B A) :
    RelMap R xs ↔ (interp.relFormula R fun i => tg (xs i)).Realize fun p => cw (xs p.1) p.2 :=
  Iff.rfl

theorem item_iff (x : B A) : DVItem x ↔ ∃ k, tg x = Tg.it k := by
  show RelMap dvItem ![x] ↔ _
  rw [relMap_B]
  rcases h : tg x with k | ⟨g, r⟩
  · simp [interp, h]
  · simp [interp, h]

theorem posn_iff (x : B A) : DVPosn x ↔ ∃ g r, tg x = Tg.ps g r := by
  show RelMap dvPosn ![x] ↔ _
  rw [relMap_B]
  rcases h : tg x with k | ⟨g, r⟩
  · simp [interp, h]
  · simp [interp, h]

/-- The lexicographic order of positions, in `A`. -/
def lexA (g : Fin 8) (r : Fin 4) (w : Fin 2 → A) (g' : Fin 8) (r' : Fin 4) (w' : Fin 2 → A) : Prop :=
  g < g' ∨ (g = g' ∧ (w 0 < w' 0 ∨ (w 0 = w' 0 ∧ (w 1 < w' 1 ∨ (w 1 = w' 1 ∧ r ≤ r')))))

theorem realize_leF2 (g : Fin 8) (r : Fin 4) (g' : Fin 8) (r' : Fin 4) (v : Fin 2 × Fin 2 → A) :
    (leF2 g r g' r').Realize v ↔ lexA g r (fun i => v (0, i)) g' r' (fun i => v (1, i)) := by
  unfold leF2 lexA
  by_cases h1 : g < g'
  · simp [h1]
  · by_cases h2 : g' < g
    · simp only [h1, h2, if_false, if_true, Formula.realize_bot, false_or, false_iff]
      rintro ⟨rfl, -⟩; exact lt_irrefl _ h2
    · have : g = g' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst this
      by_cases h3 : r ≤ r' <;> simp [h1, h3]

theorem le_iff (x y : B A) : DVLe x y ↔
    ∃ g r g' r', tg x = Tg.ps g r ∧ tg y = Tg.ps g' r' ∧ lexA g r (cw x) g' r' (cw y) := by
  show RelMap dvLe ![x, y] ↔ _
  rw [relMap_B]
  rcases hx : tg x with k | ⟨g, r⟩ <;> rcases hy : tg y with k' | ⟨g', r'⟩
  · simp [interp, hx, hy]
  · simp [interp, hx, hy]
  · simp [interp, hx, hy]
  · simp only [interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, Tg.ps.injEq]
    rw [realize_leF2]
    constructor
    · intro h; exact ⟨g, r, g', r', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨g1, r1, g1', r1', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩; exact h

/-- The bits of the items, semantically. -/
def bitS (k : IK) (w : Fin 2 → A) (g : Fin 8) (r : Fin 4) (w' : Fin 2 → A) : Prop :=
  match k with
  | .mk0 => g = 2 ∧ r = 3 ∧ w' 0 = w 0 ∧ ∀ a, w' 1 ≤ a
  | .mk1 => (g = 2 ∧ r = 3 ∧ w' 0 = w 0 ∧ ∀ a, w' 1 ≤ a) ∨ (g = 0 ∧ r = 0 ∧ (∀ a, w' 0 ≤ a) ∧ ∀ a, w' 1 ≤ a)
  | .dm => (g = 2 ∧ r = 3 ∧ w' 0 = w 1 ∧ ∀ a, w' 1 ≤ a) ∨ (g = 1 ∧ r = 2 ∧ w' 0 = w 0 ∧ w' 1 = w 1)
  | .pd0 => g = 3 ∧ r = 3 ∧ w' 0 = w 0 ∧ ∀ a, w' 1 ≤ a
  | .pd1 => (g = 3 ∧ r = 3 ∧ w' 0 = w 0 ∧ ∀ a, w' 1 ≤ a) ∨ (g = 0 ∧ r = 0 ∧ (∀ a, w' 0 ≤ a) ∧ ∀ a, w' 1 ≤ a)
  | .r0 => False
  | .rs => g = 1 ∧ r = 1 ∧ w' 0 = w 0 ∧ ∀ a, w' 1 ≤ a
  | .z1 => g = 4 ∧ r = 3 ∧ (∀ a, w' 0 ≤ a) ∧ ∀ a, w' 1 ≤ a
  | .z2 => g = 5 ∧ r = 3 ∧ (∀ a, w' 0 ≤ a) ∧ ∀ a, w' 1 ≤ a

theorem realize_bitF2 (k : IK) (g : Fin 8) (r : Fin 4) (v : Fin 2 × Fin 2 → A) :
    (bitF2 k g r).Realize v ↔ bitS k (fun i => v (0, i)) g r (fun i => v (1, i)) := by
  cases k <;> simp only [bitF2, bitS] <;> (try split_ifs) <;> simp_all

theorem bit_iff (x y : B A) : DVBit x y ↔
    ∃ k g r, tg x = Tg.it k ∧ tg y = Tg.ps g r ∧ bitS k (cw x) g r (cw y) := by
  show RelMap dvBit ![x, y] ↔ _
  rw [relMap_B]
  rcases hx : tg x with k | ⟨g, r⟩ <;> rcases hy : tg y with k' | ⟨g', r'⟩
  · simp [interp, hx, hy]
  · simp only [interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy]
    rw [realize_bitF2]
    constructor
    · intro h; exact ⟨k, g', r', rfl, rfl, h⟩
    · rintro ⟨k1, g1, r1, h1, h2, h⟩; cases h1; simp only [Tg.ps.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; exact h
  · simp [interp, hx, hy]
  · simp [interp, hx, hy]

/-- The numerator, semantically. -/
def numS (g : Fin 8) (r : Fin 4) (w : Fin 2 → A) : Prop :=
  (g = 0 ∧ r = 0 ∧ (∀ a, w 0 ≤ a) ∧ ∀ a, w 1 ≤ a) ∨
  (g = 1 ∧ r = 1 ∧ SSElem (w 0) ∧ ∀ a, w 1 ≤ a) ∨
  (g = 1 ∧ r = 2 ∧ SSElem (w 0) ∧ SSFam (w 1) ∧ SSMem (w 0) (w 1)) ∨
  ((g = 2 ∨ g = 3) ∧ r = 3 ∧ SSFam (w 0) ∧ ∀ a, w 1 ≤ a) ∨
  ((g = 4 ∨ g = 5) ∧ r = 3 ∧ (∀ a, w 0 ≤ a) ∧ ∀ a, w 1 ≤ a)

theorem realize_numF (g : Fin 8) (r : Fin 4) (v : Fin 1 × Fin 2 → A) :
    (numF g r).Realize v ↔ numS g r (fun i => v (0, i)) := by
  unfold numF numS
  split_ifs <;> simp_all <;> (try tauto) <;> (try omega)

theorem num_iff (x : B A) : DVNum x ↔ ∃ g r, tg x = Tg.ps g r ∧ numS g r (cw x) := by
  show RelMap dvNum ![x] ↔ _
  rw [relMap_B]
  rcases hx : tg x with k | ⟨g, r⟩
  · simp [interp, hx]
  · simp only [interp, Matrix.cons_val_zero, hx]
    rw [realize_numF]
    constructor
    · intro h; exact ⟨g, r, rfl, h⟩
    · rintro ⟨g1, r1, h1, h⟩; simp only [Tg.ps.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; exact h

theorem den_iff (x : B A) : DVDen x ↔ ∃ g r, tg x = Tg.ps g r ∧ g = 0 ∧ r = 0 ∧ (∀ a, cw x 0 ≤ a) ∧ ∀ a, cw x 1 ≤ a := by
  show RelMap dvDen ![x] ↔ _
  rw [relMap_B]
  rcases hx : tg x with k | ⟨g, r⟩
  · simp [interp, hx]
  · simp only [interp, Matrix.cons_val_zero, hx, denF]
    split_ifs with h
    · simp [h]
    · simp; intro h1 h2; exact absurd ⟨h1, h2⟩ h

/-- The marks, semantically. -/
def markS (g : Fin 8) (r : Fin 4) (w : Fin 2 → A) : Prop :=
  (g = 6 ∧ r ≠ 3 ∧ SSFam (w 0) ∧ w 1 = w 0) ∨ (g = 6 ∧ r = 3 ∧ SSElem (w 0) ∧ w 1 = w 0) ∨
  (g = 7 ∧ r = 0 ∧ SSElem (w 0) ∧ SSFam (w 1) ∧ SSMem (w 0) (w 1)) ∨
  (g = 7 ∧ r ≠ 0 ∧ (∀ a, w 0 ≤ a) ∧ ∀ a, w 1 ≤ a)

theorem realize_markF (g : Fin 8) (r : Fin 4) (v : Fin 1 × Fin 2 → A) :
    (markF g r).Realize v ↔ markS g r (fun i => v (0, i)) := by
  unfold markF markS
  split_ifs <;> simp_all <;> (try tauto) <;> (try omega)

theorem mark_iff (x : B A) : DVMark x ↔ ∃ g r, tg x = Tg.ps g r ∧ markS g r (cw x) := by
  show RelMap dvMark ![x] ↔ _
  rw [relMap_B]
  rcases hx : tg x with k | ⟨g, r⟩
  · simp [interp, hx]
  · simp only [interp, Matrix.cons_val_zero, hx]
    rw [realize_markF]
    constructor
    · intro h; exact ⟨g, r, rfl, h⟩
    · rintro ⟨g1, r1, h1, h⟩; simp only [Tg.ps.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; exact h

theorem dom_iff (x : B A) : (domF (tg x)).Realize (cw x) := x.2

end Sem

end Proof.Red
