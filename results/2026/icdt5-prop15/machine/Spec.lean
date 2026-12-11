import Problem

/-!
# Statement of Proposition 15 (Hanisch and Krötzsch, ICDT 2026)

Entailment `F ⊨ G` of filter formulas over the filter predicates `x = y + z`, `x = y · z`
and `x = n` (`n ∈ ℕ`) is undecidable.

Instances are coded as natural numbers by a bijection `Problem.Instance ≃ ℕ` built from
`Nat.pair`, which gives a `Denumerable` instance and hence the `Primcodable` instance
`Spec.primcodable` (Mathlib's `Primcodable.ofDenumerable`). Undecidability is stated with
Mathlib's `ComputablePred` at this coding.
-/

namespace Spec

open Problem

/-! ### Filter atoms -/

/-- Filter atoms as a sum of their argument tuples:
`add i j l ↦ inl (i, j, l)`, `mul i j l ↦ inr (inl (i, j, l))`, `eqNat n i ↦ inr (inr (n, i))`. -/
def atomEquiv : FilterAtom ≃ (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ)) where
  toFun
    | .add i j l => .inl (i, j, l)
    | .mul i j l => .inr (.inl (i, j, l))
    | .eqNat n i => .inr (.inr (n, i))
  invFun
    | .inl (i, j, l) => .add i j l
    | .inr (.inl (i, j, l)) => .mul i j l
    | .inr (.inr (n, i)) => .eqNat n i
  left_inv a := by cases a <;> rfl
  right_inv s := by rcases s with ⟨i, j, l⟩ | ⟨i, j, l⟩ | ⟨n, i⟩ <;> rfl

/-- Filter atoms are coded through `atomEquiv` and Mathlib's coding of sums and products. -/
instance denumerableFilterAtom : Denumerable FilterAtom := Denumerable.ofEquiv _ atomEquiv

/-! ### Filter formulas -/

/-- The code of a filter formula:
`⊤ ↦ 0`, `⊥ ↦ 1`, `atom a ↦ 3 · code(a) + 2`, `F ∧ G ↦ 3 · ⟪F, G⟫ + 3`,
`F ∨ G ↦ 3 · ⟪F, G⟫ + 4`, where `⟪·, ·⟫` is `Nat.pair`. -/
def formulaToNat : Formula → ℕ
  | .top => 0
  | .bot => 1
  | .atom a => 3 * Encodable.encode a + 2
  | .and F G => 3 * Nat.pair (formulaToNat F) (formulaToNat G) + 3
  | .or F G => 3 * Nat.pair (formulaToNat F) (formulaToNat G) + 4

theorem unpair_fst_div_three_lt (m : ℕ) : (m / 3).unpair.1 < m + 2 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans ((Nat.div_le_self _ _).trans (by omega)))

theorem unpair_snd_div_three_lt (m : ℕ) : (m / 3).unpair.2 < m + 2 :=
  Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans ((Nat.div_le_self _ _).trans (by omega)))

/-- The filter formula with a given code (inverse of `formulaToNat`). -/
def formulaOfNat : ℕ → Formula
  | 0 => .top
  | 1 => .bot
  | m + 2 =>
    have := unpair_fst_div_three_lt m
    have := unpair_snd_div_three_lt m
    if m % 3 = 0 then .atom (Denumerable.ofNat FilterAtom (m / 3))
    else if m % 3 = 1 then .and (formulaOfNat (m / 3).unpair.1) (formulaOfNat (m / 3).unpair.2)
    else .or (formulaOfNat (m / 3).unpair.1) (formulaOfNat (m / 3).unpair.2)

theorem formulaOfNat_add_two (m : ℕ) : formulaOfNat (m + 2) =
    if m % 3 = 0 then .atom (Denumerable.ofNat FilterAtom (m / 3))
    else if m % 3 = 1 then .and (formulaOfNat (m / 3).unpair.1) (formulaOfNat (m / 3).unpair.2)
    else .or (formulaOfNat (m / 3).unpair.1) (formulaOfNat (m / 3).unpair.2) := by
  rw [formulaOfNat]

theorem formulaOfNat_formulaToNat : ∀ F : Formula, formulaOfNat (formulaToNat F) = F
  | .top => by rw [formulaToNat, formulaOfNat]
  | .bot => by rw [formulaToNat, formulaOfNat]
  | .atom a => by
    rw [formulaToNat, formulaOfNat_add_two]
    have h1 : (3 * Encodable.encode a) % 3 = 0 := by omega
    have h2 : (3 * Encodable.encode a) / 3 = Encodable.encode a := by omega
    rw [ite_eq_left h1, h2, Denumerable.ofNat_encode]
  | .and F G => by
    rw [formulaToNat, show 3 * Nat.pair (formulaToNat F) (formulaToNat G) + 3 =
      (3 * Nat.pair (formulaToNat F) (formulaToNat G) + 1) + 2 by omega, formulaOfNat_add_two]
    have h1 : (3 * Nat.pair (formulaToNat F) (formulaToNat G) + 1) % 3 = 1 := by omega
    have h2 : (3 * Nat.pair (formulaToNat F) (formulaToNat G) + 1) / 3 =
      Nat.pair (formulaToNat F) (formulaToNat G) := by omega
    rw [ite_eq_right (by omega), ite_eq_left h1, h2, Nat.unpair_pair, formulaOfNat_formulaToNat F,
      formulaOfNat_formulaToNat G]
  | .or F G => by
    rw [formulaToNat, show 3 * Nat.pair (formulaToNat F) (formulaToNat G) + 4 =
      (3 * Nat.pair (formulaToNat F) (formulaToNat G) + 2) + 2 by omega, formulaOfNat_add_two]
    have h2 : (3 * Nat.pair (formulaToNat F) (formulaToNat G) + 2) / 3 =
      Nat.pair (formulaToNat F) (formulaToNat G) := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h2, Nat.unpair_pair, formulaOfNat_formulaToNat F,
      formulaOfNat_formulaToNat G]

theorem formulaToNat_formulaOfNat : ∀ n : ℕ, formulaToNat (formulaOfNat n) = n
  | 0 => by rw [formulaOfNat, formulaToNat]
  | 1 => by rw [formulaOfNat, formulaToNat]
  | m + 2 => by
    have := unpair_fst_div_three_lt m
    have := unpair_snd_div_three_lt m
    have ih1 := formulaToNat_formulaOfNat (m / 3).unpair.1
    have ih2 := formulaToNat_formulaOfNat (m / 3).unpair.2
    have hm : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
    have hp := Nat.pair_unpair (m / 3)
    rw [formulaOfNat_add_two]
    split_ifs with c0 c1
    · rw [formulaToNat, Denumerable.encode_ofNat]; omega
    · rw [formulaToNat, ih1, ih2, hp]; omega
    · rw [formulaToNat, ih1, ih2, hp]; omega

/-- Filter formulas are in bijection with `ℕ` through `formulaToNat` and `formulaOfNat`. -/
instance denumerableFormula : Denumerable Formula :=
  Denumerable.mk' ⟨formulaToNat, formulaOfNat, formulaOfNat_formulaToNat,
    formulaToNat_formulaOfNat⟩

/-! ### Instances -/

/-- An instance `(k, F, G)` as a triple. -/
def instanceEquiv : Instance ≃ ℕ × Formula × Formula where
  toFun x := (x.k, x.F, x.G)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instances are coded as the triple `(k, F, G)` with Mathlib's coding of products
(`Nat.pair`). -/
instance denumerableInstance : Denumerable Instance := Denumerable.ofEquiv _ instanceEquiv

/-- The coding of instances as natural numbers: the bijection `denumerableInstance`. -/
instance primcodable : Primcodable Instance := Primcodable.ofDenumerable Instance

end Spec

/-- Proposition 15: entailment of filter formulas over `x = y + z`, `x = y · z` and `x = n`
(`n ∈ ℕ`) is not decidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
