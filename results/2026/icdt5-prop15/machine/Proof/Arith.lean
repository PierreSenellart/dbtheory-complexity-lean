import Mathlib

/-!
# Binomial coefficients and factorials are Diophantine

Following M. Davis, *Hilbert's tenth problem is unsolvable* (1973), Section 3, using
Mathlib's `Dioph.pow_dioph` (Matiyasevich's theorem).
-/

open Dioph

namespace H10

/-- Sum of base-`u` digits is below the next power. -/
theorem sum_digits_lt (c : ℕ → ℕ) (u : ℕ) (hc : ∀ i, c i < u) :
    ∀ k, ∑ i ∈ Finset.range k, c i * u ^ i < u ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := sum_digits_lt c u hc k
    have h1 := hc k
    have : c k * u ^ k + u ^ k ≤ u ^ k * u := by
      have : (c k + 1) * u ^ k ≤ u * u ^ k := Nat.mul_le_mul_right _ h1
      nlinarith
    omega

/-- Binomial coefficients as base-`u` digits of `(u+1)^n`. -/
theorem choose_eq_digit (n k : ℕ) :
    n.choose k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set u := 2 ^ n + 1 with hu
  have hcu : ∀ i, n.choose i < u := fun i => by
    have := Nat.choose_le_two_pow n i; omega
  have hpow : (2 ^ n + 2) ^ n = ∑ i ∈ Finset.range (k + (n + 2)), n.choose i * u ^ i := by
    have e1 : (2 ^ n + 2) ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i * u ^ i := by
      rw [show 2 ^ n + 2 = u + 1 by omega, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [e1]
    have hz : ∀ m, n + 1 ≤ m → ∑ i ∈ Finset.range m, n.choose i * u ^ i =
        ∑ i ∈ Finset.range (n + 1), n.choose i * u ^ i := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_eq_zero_of_lt (by omega)]; simp
    exact (hz _ (by omega)).symm
  rw [hpow, Finset.sum_range_add, Finset.sum_range_succ']
  have hH : ∑ x ∈ Finset.range (n + 1), n.choose (k + (x + 1)) * u ^ (k + (x + 1)) =
      u ^ k * (u * ∑ x ∈ Finset.range (n + 1), n.choose (k + (x + 1)) * u ^ x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hH]
  simp only [add_zero]
  have hL := sum_digits_lt (fun i => n.choose i) u hcu k
  have hupos : 0 < u ^ k := by positivity
  rw [show ∑ i ∈ Finset.range k, n.choose i * u ^ i +
      (u ^ k * (u * ∑ x ∈ Finset.range (n + 1), n.choose (k + (x + 1)) * u ^ x) +
        n.choose k * u ^ k) =
      ∑ i ∈ Finset.range k, n.choose i * u ^ i +
      u ^ k * (n.choose k + u * ∑ x ∈ Finset.range (n + 1), n.choose (k + (x + 1)) * u ^ x)
      by ring]
  rw [Nat.add_mul_div_left _ _ hupos, Nat.div_eq_of_lt hL, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hcu k)]

theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h2 : DiophFn fun v : α → ℕ => 2 ^ f v := pow_dioph (const_dioph 2) df
  have : DiophFn fun v => ((2 ^ f v + 2) ^ f v / (2 ^ f v + 1) ^ g v) % (2 ^ f v + 1) :=
    mod_dioph (div_dioph (pow_dioph (add_dioph h2 (const_dioph 2)) df)
      (pow_dioph (add_dioph h2 (const_dioph 1)) dg)) (add_dioph h2 (const_dioph 1))
  convert this using 2 with v
  exact choose_eq_digit _ _


theorem descFactorial_lower (r : ℕ) : ∀ n, n ≤ r →
    r ^ n * r ≤ r * r.descFactorial n + r ^ n * (n * n)
  | 0, _ => by simp
  | n + 1, h => by
    have ih := descFactorial_lower r n (by omega)
    rw [Nat.descFactorial_succ]
    obtain ⟨s, rfl⟩ : ∃ s, r = n + s := ⟨r - n, by omega⟩
    rw [show n + s - n = s by omega]
    rw [pow_succ]
    set D := (n + s).descFactorial n
    set P := (n + s) ^ n
    have h1 : s * (P * (n + s)) ≤ s * ((n + s) * D + P * (n * n)) := Nat.mul_le_mul_left _ ih
    have hpoly : s * (n * n) + (n + s) * n ≤ (n + s) * ((n + 1) * (n + 1)) := by nlinarith
    have h2 := Nat.mul_le_mul_left P hpoly
    nlinarith

theorem factorial_eq_div (n : ℕ) :
    n.factorial = ((n + 1) ^ (n + 3)) ^ n / ((n + 1) ^ (n + 3)).choose n := by
  set r := (n + 1) ^ (n + 3) with hr
  have hfac : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hbig : (n.factorial + 1) * (n * n) < r := by
    have h1 : n ^ n * (n * n) + n * n < (n + 1) ^ (n + 3) := by
      have a1 : n ^ (n + 2) < (n + 1) ^ (n + 2) := Nat.pow_lt_pow_left (by omega) (by omega)
      have a2 : n * n ≤ (n + 1) ^ (n + 2) * n := by
        have : n ≤ (n + 1) ^ (n + 2) := by
          calc n ≤ n + 1 := by omega
            _ ≤ (n + 1) ^ (n + 2) := Nat.le_self_pow (by omega) _
        exact Nat.mul_le_mul_right _ this
      have e1 : n ^ (n + 2) = n ^ n * (n * n) := by ring
      have e2 : (n + 1) ^ (n + 3) = (n + 1) ^ (n + 2) * n + (n + 1) ^ (n + 2) := by ring
      omega
    have : (n.factorial + 1) * (n * n) ≤ n ^ n * (n * n) + n * n := by
      have := Nat.mul_le_mul_right (n * n) (Nat.succ_le_succ hfac); nlinarith
    omega
  have hnr : n ≤ r := by
    have : n ≤ n + 1 := by omega
    exact this.trans (Nat.le_self_pow (by omega) _)
  have hD := descFactorial_lower r n hnr
  have hDeq := Nat.descFactorial_eq_factorial_mul_choose r n
  have hrpos : 0 < r := by positivity
  have hfpos : 0 < n.factorial := Nat.factorial_pos n
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · have := Nat.descFactorial_le_pow r n
    rw [hDeq] at this; linarith
  · -- n! * r^n < (n! + 1) * D, D = n! * C
    have key : n.factorial * r ^ n < (n.factorial + 1) * r.descFactorial n := by
      have hP : 0 < r ^ n := by positivity
      -- multiply by r
      have : n.factorial * r ^ n * r < (n.factorial + 1) * r.descFactorial n * r := by
        have e : (n.factorial + 1) * r.descFactorial n * r =
          (n.factorial + 1) * (r * r.descFactorial n) := by ring
        rw [e]
        have h3 : (n.factorial + 1) * (r ^ n * r) ≤
            (n.factorial + 1) * (r * r.descFactorial n) + (n.factorial + 1) * (r ^ n * (n * n)) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hD
        have h4 : (n.factorial + 1) * (r ^ n * (n * n)) < r ^ n * r := by
          rw [show (n.factorial + 1) * (r ^ n * (n * n)) = r ^ n * ((n.factorial + 1) * (n * n)) by ring]
          exact Nat.mul_lt_mul_of_pos_left hbig hP
        nlinarith
      exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
    rw [hDeq] at key
    have : n.factorial * r ^ n < n.factorial * ((n.factorial + 1) * r.choose n) := by
      calc n.factorial * r ^ n < (n.factorial + 1) * (n.factorial * r.choose n) := key
        _ = n.factorial * ((n.factorial + 1) * r.choose n) := by ring
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)

theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have dr : DiophFn fun v => (f v + 1) ^ (f v + 3) :=
    pow_dioph (add_dioph df (const_dioph 1)) (add_dioph df (const_dioph 3))
  have : DiophFn fun v => ((f v + 1) ^ (f v + 3)) ^ f v / ((f v + 1) ^ (f v + 3)).choose (f v) :=
    div_dioph (pow_dioph dr df) (choose_dioph dr df)
  convert this using 2 with v
  exact factorial_eq_div _

/-- The product `∏_{k=1}^{B} (1 + k t)`. -/
def apProd (B t : ℕ) : ℕ := ∏ k ∈ Finset.range B, (1 + (k + 1) * t)

/-- Davis's closed form for `apProd`, valid for `t ≥ 1`. -/
def apProdFormula (B t : ℕ) : ℕ :=
  (t ^ B * B.factorial * ((t * (1 + B * t) ^ B + 1 - (1 + B * t) ^ B) + B).choose B) %
    (t * (1 + B * t) ^ B + 1)

theorem apProd_eq_formula (B t : ℕ) (ht : 1 ≤ t) : apProd B t = apProdFormula B t := by
  unfold apProdFormula
  set X := (1 + B * t) ^ B with hX
  set N := t * X + 1 with hN
  set q := N - X with hq
  have hXN : X ≤ N := by
    have : X ≤ t * X := Nat.le_mul_of_pos_left X ht
    omega
  have hlt : apProd B t < N := by
    have : apProd B t ≤ X := by
      unfold apProd
      have := Finset.prod_le_pow_card (Finset.range B) (fun k => 1 + (k + 1) * t) (1 + B * t)
        (fun k hk => by
          simp only [Finset.mem_range] at hk
          have : (k + 1) * t ≤ B * t := Nat.mul_le_mul_right _ hk
          omega)
      simpa using this
    have : X ≤ t * X := Nat.le_mul_of_pos_left X ht
    omega
  have hprod : t ^ B * B.factorial * (q + B).choose B =
      ∏ k ∈ Finset.range B, (t * q + (k + 1) * t) := by
    have : ∏ k ∈ Finset.range B, (t * q + (k + 1) * t) =
        ∏ k ∈ Finset.range B, (t * (q + 1 + k)) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
    ring
  rw [hprod, ← Nat.mod_eq_of_lt hlt]
  apply Nat.ModEq.symm
  unfold apProd
  apply Nat.ModEq.prod
  intro k _
  have htq : t * q ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [hq, Nat.cast_mul, Nat.cast_sub hXN, hN]
    have h0 : ((t * X + 1 : ℕ) : ZMod (t * X + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0 ⊢
    linear_combination (-1 : ZMod (t * X + 1)) * h0 + (t : ZMod (t * X + 1)) * h0
  exact Nat.ModEq.add_right _ htq

theorem apProdFormula_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => apProdFormula (f v) (g v) := by
  unfold apProdFormula
  have dX : DiophFn fun v => (1 + f v * g v) ^ f v :=
    pow_dioph (add_dioph (const_dioph 1) (mul_dioph df dg)) df
  have dN : DiophFn fun v => g v * (1 + f v * g v) ^ f v + 1 :=
    add_dioph (mul_dioph dg dX) (const_dioph 1)
  exact mod_dioph (mul_dioph (mul_dioph (pow_dioph dg df) (factorial_dioph df))
    (choose_dioph (add_dioph (sub_dioph dN dX) df) df)) dN

/-! ### Pairing and the β function -/

theorem graph_dioph {α : Type} {h : (α → ℕ) → ℕ}
    (d : Dioph {v : Option α → ℕ | h (v ∘ some) = v none}) : DiophFn h := d

theorem pair_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) := by
  have df' : DiophFn fun v : Option α → ℕ => f (v ∘ some) := reindex_diophFn some df
  have dg' : DiophFn fun v : Option α → ℕ => g (v ∘ some) := reindex_diophFn some dg
  have dn : DiophFn fun v : Option α → ℕ => v none := proj_dioph none
  apply graph_dioph
  refine Dioph.ext (Dioph.union
    (Dioph.inter (lt_dioph df' dg') (eq_dioph (add_dioph (mul_dioph dg' dg') df') dn))
    (Dioph.inter (le_dioph dg' df')
      (eq_dioph (add_dioph (add_dioph (mul_dioph df' df') df') dg') dn))) ?_
  intro v
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.pair]
  split_ifs with h <;> constructor <;> intro hh <;> omega

theorem unpair_fst_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.1 := by
  have df' : DiophFn fun v : Option (Option α) → ℕ => f (v ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some) df
  have d : Dioph {w : Option (Option α) → ℕ |
      Nat.pair (w (some none)) (w none) = f (w ∘ some ∘ some)} :=
    eq_dioph (pair_dioph (proj_dioph _) (proj_dioph _)) df'
  apply graph_dioph
  refine Dioph.ext (ex1_dioph d) fun v => ?_
  simp only [Set.mem_ofPred_eq, Option.elim']
  constructor
  · rintro ⟨b, hb⟩
    have : (fun x => Option.elim' b v (some x)) = v := rfl
    simp only [Function.comp_def, Option.elim'] at hb ⊢
    rw [← hb, Nat.unpair_pair]
  · intro h
    refine ⟨(f (v ∘ some)).unpair.2, ?_⟩
    simp only [Function.comp_def, Option.elim'] at h ⊢
    rw [← h, Nat.pair_unpair]

theorem unpair_snd_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.2 := by
  have df' : DiophFn fun v : Option (Option α) → ℕ => f (v ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some) df
  have d : Dioph {w : Option (Option α) → ℕ |
      Nat.pair (w none) (w (some none)) = f (w ∘ some ∘ some)} :=
    eq_dioph (pair_dioph (proj_dioph _) (proj_dioph _)) df'
  apply graph_dioph
  refine Dioph.ext (ex1_dioph d) fun v => ?_
  simp only [Set.mem_ofPred_eq, Option.elim']
  constructor
  · rintro ⟨b, hb⟩
    simp only [Function.comp_def, Option.elim'] at hb ⊢
    rw [← hb, Nat.unpair_pair]
  · intro h
    refine ⟨(f (v ∘ some)).unpair.1, ?_⟩
    simp only [Function.comp_def, Option.elim'] at h ⊢
    rw [← h, Nat.pair_unpair]

theorem beta_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) := by
  unfold Nat.beta
  exact mod_dioph (unpair_fst_dioph df)
    (add_dioph (mul_dioph (add_dioph dg (const_dioph 1)) (unpair_snd_dioph df)) (const_dioph 1))

end H10
