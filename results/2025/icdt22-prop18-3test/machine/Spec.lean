import Problem

/-!
# Coding of the instances of the testability problem

`Spec.primcodable` codes the instances of `Problem` (database schema, access schema, RA
expression) as natural numbers. The coding is a bijection `Problem.Instance ≃ ℕ`
(a `Denumerable` instance), built from:

* `Spec.Expr.toNat` / `Spec.Expr.ofNat`: a bijective coding of RA expressions, in which the
  constructor is the code modulo `8` and its arguments are paired (`Nat.pair`) in the code
  divided by `8`;
* Mathlib's `Denumerable` codings of `ℕ`, of lists, of pairs, and of `Finset ℕ`
  (`Denumerable.finset`);
* the equivalence `Spec.instanceEquiv` between an instance and the triple of its fields.

`MainStatement` states that testability of RA expressions is undecidable for this coding.
-/

namespace Spec

open Problem

namespace Expr

/-- The code of an expression. With `p` the pairing of the arguments, the code is `8 * p + t`,
where `t` is the index of the constructor (`db`, `ext`, `const`, `union`, `diff`, `prod`,
`select`, `proj` have index `0, …, 7`). Lists of natural numbers are coded by `Encodable.encode`
(Mathlib's bijective coding of `List ℕ`). -/
def toNat : Problem.Expr → ℕ
  | .db r => 8 * r
  | .ext l => 8 * l + 1
  | .const a => 8 * Encodable.encode a + 2
  | .union e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 3
  | .diff e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 4
  | .prod e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 5
  | .select i j e => 8 * Nat.pair i (Nat.pair j (toNat e)) + 6
  | .proj s e => 8 * Nat.pair (Encodable.encode s) (toNat e) + 7

theorem div_eight_lt {n : ℕ} (h : n % 8 ≠ 0) : n / 8 < n := by omega

/-- The expression with a given code (inverse of `toNat`). -/
def ofNat (n : ℕ) : Problem.Expr :=
  if h : n % 8 = 0 then .db (n / 8)
  else
    have h0 : n / 8 < n := div_eight_lt h
    have h1 : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h0
    have h2 : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h0
    have h3 : (n / 8).unpair.2.unpair.2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) h2
    if n % 8 = 1 then .ext (n / 8)
    else if n % 8 = 2 then .const (Denumerable.ofNat (List ℕ) (n / 8))
    else if n % 8 = 3 then .union (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 4 then .diff (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 5 then .prod (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 6 then
      .select (n / 8).unpair.1 (n / 8).unpair.2.unpair.1 (ofNat (n / 8).unpair.2.unpair.2)
    else .proj (Denumerable.ofNat (List ℕ) (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
termination_by n

private theorem div_eight (p t : ℕ) (ht : t < 8) : (8 * p + t) / 8 = p := by omega

theorem ofNat_toNat : ∀ e : Problem.Expr, ofNat (toNat e) = e
  | .db r => by
    rw [toNat, ofNat]; simp
  | .ext l => by
    rw [toNat, ofNat]; simp (disch := omega) [div_eight]
  | .const a => by
    rw [toNat, ofNat]; simp (disch := omega) [div_eight]
  | .union e₁ e₂ => by
    rw [toNat, ofNat]
    simp (disch := omega) [div_eight, ofNat_toNat e₁, ofNat_toNat e₂]
  | .diff e₁ e₂ => by
    rw [toNat, ofNat]
    simp (disch := omega) [div_eight, ofNat_toNat e₁, ofNat_toNat e₂]
  | .prod e₁ e₂ => by
    rw [toNat, ofNat]
    simp (disch := omega) [div_eight, ofNat_toNat e₁, ofNat_toNat e₂]
  | .select i j e => by
    rw [toNat, ofNat]
    simp (disch := omega) [div_eight, ofNat_toNat e]
  | .proj s e => by
    rw [toNat, ofNat]
    simp (disch := omega) [div_eight, ofNat_toNat e]

theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
    have h8 : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [ofNat]
    by_cases h : n % 8 = 0
    · simp only [h, ↓reduceDIte, toNat]; omega
    have h0 : n / 8 < n := div_eight_lt h
    have h1 : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h0
    have h2 : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h0
    have h3 : (n / 8).unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h2
    simp only [h, ↓reduceDIte]
    split_ifs with c1 c2 c3 c4 c5 c6
    · simp only [toNat]; omega
    · simp only [toNat, Denumerable.encode_ofNat]; omega
    · simp only [toNat, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
    · simp only [toNat, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
    · simp only [toNat, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
    · simp only [toNat, ih _ h3, Nat.pair_unpair]; omega
    · simp only [toNat, ih _ h2, Denumerable.encode_ofNat, Nat.pair_unpair]; omega

/-- RA expressions are in bijection with `ℕ` through `toNat` and `ofNat`. -/
def equivNat : Problem.Expr ≃ ℕ where
  toFun := toNat
  invFun := ofNat
  left_inv := ofNat_toNat
  right_inv := toNat_ofNat

end Expr

/-- The bijective coding of RA expressions. -/
instance exprDenumerable : Denumerable Problem.Expr := Denumerable.mk' Expr.equivNat

/-- An instance is the triple of its database schema, its access schema, and its expression. -/
def instanceEquiv :
    Problem.Instance ≃ List ℕ × List (ℕ × List (Finset ℕ × Finset ℕ)) × Problem.Expr where
  toFun x := (x.dbSchema, x.accessSchema, x.expr)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijective coding of instances: the coding of the triple `instanceEquiv x`, with
Mathlib's `Denumerable` codings of products, lists, `ℕ`, and `Finset ℕ`, and with
`exprDenumerable` for the expression. -/
instance instanceDenumerable : Denumerable Problem.Instance :=
  Denumerable.ofEquiv _ instanceEquiv

/-- The coding of instances as natural numbers. -/
@[instance_reducible]
def primcodable : Primcodable Problem.Instance := Primcodable.ofDenumerable Problem.Instance

end Spec

/-- Testability of RA expressions (Proposition 18, item 3) is undecidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
