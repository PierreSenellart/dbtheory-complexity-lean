import Proof.Dict
import DescriptiveComplexity.OrderWalk

/-!
# First-order formulas over the ordered vocabulary

Small combinators for formulas of `(L q).sum Language.order`, with their realization
lemmas, and the formulas speaking about time points and positions.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

/-- The ordered vocabulary. -/
abbrev Lq (q : Param) : Language := (L q).sum Language.order

variable {q : Param}

section Combinators

variable {α : Type}

/-- A unary relation of `L q`. -/
noncomputable def r1F (r : Rel q 1) (x : α) : (Lq q).Formula α :=
  Relations.formula₁ ((LHom.sumInl : L q →ᴸ Lq q).onRelation (asRel r)) (Term.var x)

/-- A binary relation of `L q`. -/
noncomputable def r2F (r : Rel q 2) (x y : α) : (Lq q).Formula α :=
  Relations.formula₂ ((LHom.sumInl : L q →ᴸ Lq q).onRelation (asRel r)) (Term.var x)
    (Term.var y)

/-- Equality. -/
noncomputable def eqF (x y : α) : (Lq q).Formula α := Term.equal (Term.var x) (Term.var y)

/-- Existential quantification of the variable `none`. -/
noncomputable def ex1 (φ : (Lq q).Formula (Option α)) : (Lq q).Formula α :=
  Formula.iExs (Fin 1) (φ.relabel fun o => o.elim (Sum.inr 0) Sum.inl)

/-- Universal quantification of the variable `none`. -/
noncomputable def all1 (φ : (Lq q).Formula (Option α)) : (Lq q).Formula α :=
  Formula.iAlls (Fin 1) (φ.relabel fun o => o.elim (Sum.inr 0) Sum.inl)

/-- A static condition. -/
noncomputable def ifF (P : Prop) [Decidable P] (φ : (Lq q).Formula α) : (Lq q).Formula α :=
  if P then φ else ⊥

variable {A : Type} [(L q).Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_r1F (r : Rel q 1) (x : α) :
    (r1F r x).Realize v ↔ Rel1 (q := q) r (v x) := by
  rw [r1F, Formula.realize_rel₁]; rfl

@[simp] theorem realize_r2F (r : Rel q 2) (x y : α) :
    (r2F r x y).Realize v ↔ Rel2 (q := q) r (v x) (v y) := by
  rw [r2F, Formula.realize_rel₂]; rfl

@[simp] theorem realize_eqF (x y : α) : (eqF (q := q) x y).Realize v ↔ v x = v y := by
  rw [eqF, Formula.realize_equal]; rfl

theorem elim_comp (a : A) (i : Fin 1 → A) (hi : i 0 = a) :
    (Sum.elim v i ∘ fun o : Option α => o.elim (Sum.inr 0) Sum.inl) = fun o => o.elim a v := by
  funext o; cases o
  · exact hi
  · rfl

@[simp] theorem realize_ex1 (φ : (Lq q).Formula (Option α)) :
    (ex1 φ).Realize v ↔ ∃ a : A, φ.Realize fun o => o.elim a v := by
  rw [ex1, Formula.realize_iExs]
  simp only [Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i 0, by rwa [elim_comp (i 0) i rfl] at h⟩
  · rintro ⟨a, h⟩
    exact ⟨fun _ => a, by rwa [elim_comp a _ rfl]⟩

@[simp] theorem realize_all1 (φ : (Lq q).Formula (Option α)) :
    (all1 φ).Realize v ↔ ∀ a : A, φ.Realize fun o => o.elim a v := by
  rw [all1, Formula.realize_iAlls]
  simp only [Formula.realize_relabel]
  constructor
  · intro h a
    have := h (fun _ => a)
    rwa [elim_comp a _ rfl] at this
  · intro h i
    rw [elim_comp (i 0) i rfl]
    exact h (i 0)

@[simp] theorem realize_ifF (P : Prop) [Decidable P] (φ : (Lq q).Formula α) :
    (ifF P φ).Realize v ↔ P ∧ φ.Realize v := by
  unfold ifF
  split_ifs with h <;> simp [h]

@[simp] theorem elim_none (a : A) : (fun o : Option α => o.elim a v) none = a := rfl
@[simp] theorem elim_some (a : A) (x : α) : (fun o : Option α => o.elim a v) (some x) = v x := rfl

end Combinators

/-! ## Time points -/

section Time

variable {α : Type}

/-- `y` is the time point right after the time point `x`. -/
noncomputable def tmSuccF (x y : α) : (Lq q).Formula α :=
  r1F .tm x ⊓ r1F .tm y ⊓ r2F .tmLt x y ⊓
    all1 (∼ (r2F .tmLt (some x) none ⊓ r2F .tmLt none (some y)))

/-- `y` is the time point `k` steps after the time point `x`. -/
noncomputable def distN : ℕ → {α : Type} → α → α → (Lq q).Formula α
  | 0, _, x, y => r1F .tm x ⊓ eqF x y
  | k + 1, _, x, y => ex1 (distN k (some x) none ⊓ tmSuccF none (some y))

/-- `index y = index x + m`, for time points `x` and `y`. -/
noncomputable def distF (m : ℤ) (x y : α) : (Lq q).Formula α :=
  if 0 ≤ m then distN m.toNat x y else distN (-m).toNat y x

/-- `x` is the first time point. -/
noncomputable def firstF (x : α) : (Lq q).Formula α :=
  r1F .tm x ⊓ all1 (∼ (r2F .tmLt none (some x)))

/-- `x` is the last time point. -/
noncomputable def lastF (x : α) : (Lq q).Formula α :=
  r1F .tm x ⊓ all1 (∼ (r2F .tmLt (some x) none))

/-- `index y > index x + m`, for time points `x` and `y`. -/
noncomputable def gtF (m : ℤ) (x y : α) : (Lq q).Formula α :=
  r1F .tm y ⊓ (ex1 (distF m (some x) none ⊓ r2F .tmLt none (some y)) ⊔
    ifF (m < 0) (∼ (ex1 (distF m (some x) none))))

/-- `index y < index x + m`, for time points `x` and `y`. -/
noncomputable def ltF' (m : ℤ) (x y : α) : (Lq q).Formula α :=
  r1F .tm y ⊓ (ex1 (distF m (some x) none ⊓ r2F .tmLt (some y) none) ⊔
    ifF (0 < m) (∼ (ex1 (distF m (some x) none))))

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] (hW : WF q A) {v : α → A}

/-- The index of a time point, as an integer. -/
noncomputable abbrev tix (t : A) : ℤ := (tmIndex q A t : ℤ)

include hW

theorem realize_tmSuccF (x y : α) : (tmSuccF (q := q) x y).Realize v ↔
    Rel1 (q := q) .tm (v x) ∧ Rel1 (q := q) .tm (v y) ∧ tmIndex q A (v y) = tmIndex q A (v x) + 1 := by
  simp only [tmSuccF, Formula.realize_inf, realize_r1F, realize_r2F, realize_all1,
    Formula.realize_not, elim_none, elim_some]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hno⟩
    exact ⟨hx, hy, (hW.tmOrd.rk_succ_iff hx hy).mpr ⟨hxy, fun z hz => hno z hz⟩⟩
  · rintro ⟨hx, hy, he⟩
    obtain ⟨hxy, hno⟩ := (hW.tmOrd.rk_succ_iff hx hy).mp he
    exact ⟨⟨⟨hx, hy⟩, hxy⟩, fun z hz => hno z hz⟩

theorem realize_distN (k : ℕ) {α : Type} (x y : α) (v : α → A) : (distN (q := q) k x y).Realize v ↔
    Rel1 (q := q) .tm (v x) ∧ Rel1 (q := q) .tm (v y) ∧ tmIndex q A (v y) = tmIndex q A (v x) + k := by
  induction k generalizing α with
  | zero =>
    simp only [distN, Formula.realize_inf, realize_r1F, realize_eqF, add_zero]
    constructor
    · rintro ⟨h, he⟩; rw [← he]; exact ⟨h, h, rfl⟩
    · rintro ⟨h, h', he⟩; exact ⟨h, hW.tmOrd.rk_inj h h' he.symm⟩
  | succ k ih =>
    simp only [distN, realize_ex1, Formula.realize_inf, ih, realize_tmSuccF hW, elim_none, elim_some]
    constructor
    · rintro ⟨z, ⟨hx, hz, h1⟩, -, hy, h2⟩
      exact ⟨hx, hy, by omega⟩
    · rintro ⟨hx, hy, he⟩
      have hlt := hW.tmOrd.rk_lt_cnt hy
      obtain ⟨z, hz, hzr⟩ := hW.tmOrd.exists_rk (i := tmIndex q A (v x) + k) (by
        change tmIndex q A (v y) < _ at hlt; omega)
      exact ⟨z, ⟨hx, hz, hzr⟩, hz, hy, by change tmIndex q A z = _ at hzr; omega⟩

theorem realize_distF (m : ℤ) (x y : α) : (distF (q := q) m x y).Realize v ↔
    Rel1 (q := q) .tm (v x) ∧ Rel1 (q := q) .tm (v y) ∧ tix (q := q) (v y) = tix (q := q) (v x) + m := by
  unfold distF
  simp only [tix]
  split_ifs with hm
  · rw [realize_distN hW]
    refine and_congr_right' (and_congr_right' ?_)
    omega
  · rw [realize_distN hW]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by omega⟩

theorem realize_firstF (x : α) : (firstF (q := q) x).Realize v ↔
    Rel1 (q := q) .tm (v x) ∧ tmIndex q A (v x) = 0 := by
  simp only [firstF, Formula.realize_inf, realize_r1F, realize_all1, Formula.realize_not,
    realize_r2F, elim_none, elim_some]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.tmOrd.rk_zero_iff h).mpr h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.tmOrd.rk_zero_iff h).mp h'⟩

theorem realize_lastF (x : α) : (lastF (q := q) x).Realize v ↔
    Rel1 (q := q) .tm (v x) ∧ tmIndex q A (v x) + 1 = tmCount q A := by
  simp only [lastF, Formula.realize_inf, realize_r1F, realize_all1, Formula.realize_not,
    realize_r2F, elim_none, elim_some]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.tmOrd.rk_last_iff h).mpr h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.tmOrd.rk_last_iff h).mp h'⟩

theorem tm_lt_iff {x y : A} (hx : Rel1 (q := q) .tm x) (hy : Rel1 (q := q) .tm y) :
    Rel2 (q := q) .tmLt x y ↔ tix (q := q) x < tix (q := q) y := by
  rw [← hW.tmOrd.rk_lt_iff hx hy]
  exact Nat.cast_lt.symm

theorem exists_tm_of {i : ℤ} (h0 : 0 ≤ i) (h1 : i < tmCount q A) :
    ∃ t : A, Rel1 (q := q) .tm t ∧ tix (q := q) t = i := by
  obtain ⟨t, ht, hr⟩ := hW.tmOrd.exists_rk (i := i.toNat) (by change _ < tmCount q A; omega)
  exact ⟨t, ht, by change ((tmIndex q A t : ℕ) : ℤ) = i; rw [show tmIndex q A t = i.toNat from hr]; omega⟩

theorem tix_lt {t : A} (ht : Rel1 (q := q) .tm t) : tix (q := q) t < tmCount q A := by
  have := hW.tmOrd.rk_lt_cnt ht
  change tmIndex q A t < tmCount q A at this
  change (tmIndex q A t : ℤ) < _
  omega

omit hW in
theorem tix_nonneg (t : A) : 0 ≤ tix (q := q) t := by simp [tix]

theorem realize_gtF (m : ℤ) (x y : α) (hx : Rel1 (q := q) .tm (v x)) :
    (gtF (q := q) m x y).Realize v ↔
      Rel1 (q := q) .tm (v y) ∧ tix (q := q) (v x) + m < tix (q := q) (v y) := by
  simp only [gtF, Formula.realize_inf, Formula.realize_sup, realize_r1F, realize_ex1,
    realize_distF hW, realize_r2F, realize_ifF, Formula.realize_not, elim_none, elim_some]
  refine and_congr_right fun hy => ?_
  have hx0 := tix_nonneg (q := q) (v x)
  have hy0 := tix_nonneg (q := q) (v y)
  have hxn := tix_lt hW hx
  have hyn := tix_lt hW hy
  constructor
  · rintro (⟨s, ⟨-, hs, he⟩, hlt⟩ | ⟨hm, hno⟩)
    · rw [tm_lt_iff hW hs hy] at hlt; omega
    · by_contra hle
      push Not at hle
      obtain ⟨s, hs, he⟩ := exists_tm_of hW (i := tix (q := q) (v x) + m) (by omega) (by omega)
      exact hno ⟨s, hx, hs, he⟩
  · intro h
    by_cases hex : ∃ s : A, Rel1 (q := q) .tm s ∧ tix (q := q) s = tix (q := q) (v x) + m
    · obtain ⟨s, hs, he⟩ := hex
      exact Or.inl ⟨s, ⟨hx, hs, he⟩, (tm_lt_iff hW hs hy).mpr (by omega)⟩
    · refine Or.inr ⟨?_, fun ⟨s, _, hs, he⟩ => hex ⟨s, hs, he⟩⟩
      by_contra hm
      push Not at hm
      exact hex (exists_tm_of hW (i := tix (q := q) (v x) + m) (by omega) (by omega))

theorem realize_ltF' (m : ℤ) (x y : α) (hx : Rel1 (q := q) .tm (v x)) :
    (ltF' (q := q) m x y).Realize v ↔
      Rel1 (q := q) .tm (v y) ∧ tix (q := q) (v y) < tix (q := q) (v x) + m := by
  simp only [ltF', Formula.realize_inf, Formula.realize_sup, realize_r1F, realize_ex1,
    realize_distF hW, realize_r2F, realize_ifF, Formula.realize_not, elim_none, elim_some]
  refine and_congr_right fun hy => ?_
  have hx0 := tix_nonneg (q := q) (v x)
  have hy0 := tix_nonneg (q := q) (v y)
  have hxn := tix_lt hW hx
  have hyn := tix_lt hW hy
  constructor
  · rintro (⟨s, ⟨-, hs, he⟩, hlt⟩ | ⟨hm, hno⟩)
    · rw [tm_lt_iff hW hy hs] at hlt; omega
    · by_contra hle
      push Not at hle
      obtain ⟨s, hs, he⟩ := exists_tm_of hW (i := tix (q := q) (v x) + m) (by omega) (by omega)
      exact hno ⟨s, hx, hs, he⟩
  · intro h
    by_cases hex : ∃ s : A, Rel1 (q := q) .tm s ∧ tix (q := q) s = tix (q := q) (v x) + m
    · obtain ⟨s, hs, he⟩ := hex
      exact Or.inl ⟨s, ⟨hx, hs, he⟩, (tm_lt_iff hW hy hs).mpr (by omega)⟩
    · refine Or.inr ⟨?_, fun ⟨s, _, hs, he⟩ => hex ⟨s, hs, he⟩⟩
      by_contra hm
      push Not at hm
      exact hex (exists_tm_of hW (i := tix (q := q) (v x) + m) (by omega) (by omega))

end Time

end Proof
