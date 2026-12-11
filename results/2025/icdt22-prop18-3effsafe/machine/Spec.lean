import Problem

/-!
# Coding of the instances of the effective-safety problem

`Spec.primcodable` codes the instances `Problem.Instance` as natural numbers. The coding is a
bijection `Problem.Instance ≃ ℕ` (a `Denumerable` instance), built from Mathlib's `Denumerable`
instances for `ℕ`, products, lists and finite sets, and from an explicit bijection `Expr ≃ ℕ`
for expressions (`Spec.Expr.toNat`, `Spec.Expr.ofNat`). `MainStatement` states that the
yes-instances `Problem.IsYes` form an undecidable set under this coding.
-/

namespace Spec

open Problem

/-! ### Access patterns and external predicate declarations -/

/-- An access pattern `I⇝O` is the pair `(I, O)` of finite sets of positions. -/
def AccessPattern.equivProd : AccessPattern ≃ Finset ℕ × Finset ℕ where
  toFun p := (p.inp, p.out)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Access patterns are coded through the pair `(I, O)`, with Mathlib's coding of finite sets
of natural numbers. -/
instance AccessPattern.denumerable : Denumerable AccessPattern :=
  Denumerable.ofEquiv _ AccessPattern.equivProd

/-- A declaration of an external predicate is the pair of its arity and its list of access
patterns. -/
def ExtPred.equivProd : ExtPred ≃ ℕ × List AccessPattern where
  toFun p := (p.arity, p.patterns)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- External predicate declarations are coded through the pair (arity, list of patterns). -/
instance ExtPred.denumerable : Denumerable ExtPred :=
  Denumerable.ofEquiv _ ExtPred.equivProd

/-! ### Expressions -/

/-- The code of an expression: an expression built by the constructor with index
`k ∈ {0, …, 7}` (in the order `rel, ext, const, union, diff, prod, sel, proj`) from a payload
coded by `p` has code `8 * p + k`. Payloads are combined with `Nat.pair`; constant tuples and
projection lists are coded by `Encodable.encode`. -/
def Expr.toNat : Expr → ℕ
  | .rel r => 8 * r
  | .ext l => 8 * l + 1
  | .const a => 8 * Encodable.encode a + 2
  | .union e₁ e₂ => 8 * Nat.pair (Expr.toNat e₁) (Expr.toNat e₂) + 3
  | .diff e₁ e₂ => 8 * Nat.pair (Expr.toNat e₁) (Expr.toNat e₂) + 4
  | .prod e₁ e₂ => 8 * Nat.pair (Expr.toNat e₁) (Expr.toNat e₂) + 5
  | .sel i j e => 8 * Nat.pair i (Nat.pair j (Expr.toNat e)) + 6
  | .proj s e => 8 * Nat.pair (Encodable.encode s) (Expr.toNat e) + 7

private theorem div_eight_lt {n : ℕ} (h : n % 8 ≠ 0) : n / 8 < n := by omega

/-- The expression with a given code (the inverse of `Spec.Expr.toNat`). -/
def Expr.ofNat (n : ℕ) : Expr :=
  if h0 : n % 8 = 0 then .rel (n / 8)
  else if n % 8 = 1 then .ext (n / 8)
  else if n % 8 = 2 then .const (Denumerable.ofNat (List ℕ) (n / 8))
  else if n % 8 = 3 then .union (Expr.ofNat (n / 8).unpair.1) (Expr.ofNat (n / 8).unpair.2)
  else if n % 8 = 4 then .diff (Expr.ofNat (n / 8).unpair.1) (Expr.ofNat (n / 8).unpair.2)
  else if n % 8 = 5 then .prod (Expr.ofNat (n / 8).unpair.1) (Expr.ofNat (n / 8).unpair.2)
  else if n % 8 = 6 then
    .sel (n / 8).unpair.1 (n / 8).unpair.2.unpair.1 (Expr.ofNat (n / 8).unpair.2.unpair.2)
  else .proj (Denumerable.ofNat (List ℕ) (n / 8).unpair.1) (Expr.ofNat (n / 8).unpair.2)
termination_by n
decreasing_by
  all_goals first
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (div_eight_lt h0)
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (div_eight_lt h0)
    | exact lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
        (div_eight_lt h0)

private theorem Expr.ofNat_code (p k : ℕ) (hk : k < 8) :
    Expr.ofNat (8 * p + k) =
      if k = 0 then .rel p
      else if k = 1 then .ext p
      else if k = 2 then .const (Denumerable.ofNat (List ℕ) p)
      else if k = 3 then .union (Expr.ofNat p.unpair.1) (Expr.ofNat p.unpair.2)
      else if k = 4 then .diff (Expr.ofNat p.unpair.1) (Expr.ofNat p.unpair.2)
      else if k = 5 then .prod (Expr.ofNat p.unpair.1) (Expr.ofNat p.unpair.2)
      else if k = 6 then .sel p.unpair.1 p.unpair.2.unpair.1 (Expr.ofNat p.unpair.2.unpair.2)
      else .proj (Denumerable.ofNat (List ℕ) p.unpair.1) (Expr.ofNat p.unpair.2) := by
  rw [Expr.ofNat]
  have h1 : (8 * p + k) % 8 = k := by omega
  have h2 : (8 * p + k) / 8 = p := by omega
  simp only [h1, h2, dite_eq_ite]

theorem Expr.ofNat_toNat : ∀ e : Expr, Expr.ofNat (Expr.toNat e) = e
  | .rel r => by
    rw [Expr.toNat, show 8 * r = 8 * r + 0 from rfl, Expr.ofNat_code _ 0 (by omega)]; simp
  | .ext l => by rw [Expr.toNat, Expr.ofNat_code _ 1 (by omega)]; simp
  | .const a => by rw [Expr.toNat, Expr.ofNat_code _ 2 (by omega)]; simp
  | .union e₁ e₂ => by
    rw [Expr.toNat, Expr.ofNat_code _ 3 (by omega)]
    simp [Expr.ofNat_toNat e₁, Expr.ofNat_toNat e₂]
  | .diff e₁ e₂ => by
    rw [Expr.toNat, Expr.ofNat_code _ 4 (by omega)]
    simp [Expr.ofNat_toNat e₁, Expr.ofNat_toNat e₂]
  | .prod e₁ e₂ => by
    rw [Expr.toNat, Expr.ofNat_code _ 5 (by omega)]
    simp [Expr.ofNat_toNat e₁, Expr.ofNat_toNat e₂]
  | .sel i j e => by
    rw [Expr.toNat, Expr.ofNat_code _ 6 (by omega)]
    simp [Expr.ofNat_toNat e]
  | .proj s e => by
    rw [Expr.toNat, Expr.ofNat_code _ 7 (by omega)]
    simp [Expr.ofNat_toNat e]

theorem Expr.toNat_ofNat (n : ℕ) : Expr.toNat (Expr.ofNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hm : 8 * (n / 8) + n % 8 = n := Nat.div_add_mod n 8
    have hp := Nat.pair_unpair (n / 8)
    have hp2 := Nat.pair_unpair (n / 8).unpair.2
    rw [Expr.ofNat]
    split_ifs with c0 c1 c2 c3 c4 c5 c6
    · rw [Expr.toNat]; omega
    · rw [Expr.toNat]; omega
    · rw [Expr.toNat, Denumerable.encode_ofNat]; omega
    all_goals
      have hlt : n / 8 < n := div_eight_lt c0
      have l1 : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have l2 : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      have l3 : (n / 8).unpair.2.unpair.2 < n :=
        lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)) hlt
    · rw [Expr.toNat, ih _ l1, ih _ l2, hp]; omega
    · rw [Expr.toNat, ih _ l1, ih _ l2, hp]; omega
    · rw [Expr.toNat, ih _ l1, ih _ l2, hp]; omega
    · rw [Expr.toNat, ih _ l3, hp2, hp]; omega
    · rw [Expr.toNat, Denumerable.encode_ofNat, ih _ l2, hp]; omega

/-- Expressions are coded by the bijection `Spec.Expr.toNat`, with inverse `Spec.Expr.ofNat`. -/
instance Expr.denumerable : Denumerable Expr :=
  Denumerable.mk' ⟨Expr.toNat, Expr.ofNat, Expr.ofNat_toNat, Expr.toNat_ofNat⟩

/-! ### Instances -/

/-- An instance is the triple (database schema, access schema, expression). -/
def Instance.equivProd : Instance ≃ List ℕ × List ExtPred × Expr where
  toFun x := (x.dbSchema, x.accSchema, x.expr)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instances are coded through the triple (database schema, access schema, expression). -/
instance Instance.denumerable : Denumerable Instance :=
  Denumerable.ofEquiv _ Instance.equivProd

/-- The coding of instances as natural numbers: the bijection `Spec.Instance.denumerable`. -/
@[instance_reducible] def primcodable : Primcodable Problem.Instance :=
  Primcodable.ofDenumerable Problem.Instance

end Spec

/-- Proposition 18, item 3 (effective safety): it is undecidable whether an RA expression is
effectively safe. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
