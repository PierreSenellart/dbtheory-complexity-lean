import Problem

/-!
# Coding of the instances of the safety problem for RA expressions

This file fixes a coding of `Problem.Instance` as natural numbers, given as a `Primcodable`
instance, and states Proposition 18, item 3 (safety part) of "Queries with External
Predicates" as `MainStatement`: membership in `Problem.IsYes` is not a computable predicate
for this coding.

The coding is a bijection between `Problem.Instance` and `ℕ`:
* an expression `e : Problem.Expr` is coded by `Spec.Expr.toNat e = 8 * p + i`, where `i < 8`
  is the index of the outermost constructor and `p` codes its arguments with `Nat.pair` and
  Mathlib's codings of `List ℕ`;
* an instance is coded through the equivalence `Spec.Instance.equivProd` with the product
  `List ℕ × List (ℕ × Finset AccessPattern) × Expr`, using Mathlib's `Denumerable` instances
  for products, lists and finite sets (`Denumerable.finset` for `Finset`).
-/

namespace Spec

open Problem

namespace Expr

/-! ## Coding of expressions -/

/-- The code of an expression. The constructor indices are
`db = 0`, `ext = 1`, `const = 2`, `union = 3`, `diff = 4`, `prod = 5`, `select = 6`,
`proj = 7`; an expression with constructor index `i` and argument code `p` has code
`8 * p + i`. The argument codes are:
* `db R`, `ext L`: the name `R`, resp. `L`;
* `const α`: the code `Encodable.encode α` of the list `α : List ℕ`;
* `union e₁ e₂`, `diff e₁ e₂`, `prod e₁ e₂`: `Nat.pair (toNat e₁) (toNat e₂)`;
* `select i j e`: `Nat.pair (Nat.pair i j) (toNat e)`;
* `proj s e`: `Nat.pair (Encodable.encode s) (toNat e)`. -/
def toNat : Problem.Expr → ℕ
  | .db R => 8 * R
  | .ext L => 8 * L + 1
  | .const α => 8 * Encodable.encode α + 2
  | .union e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 3
  | .diff e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 4
  | .prod e₁ e₂ => 8 * Nat.pair (toNat e₁) (toNat e₂) + 5
  | .select i j e => 8 * Nat.pair (Nat.pair i j) (toNat e) + 6
  | .proj s e => 8 * Nat.pair (Encodable.encode s) (toNat e) + 7

/-- The expression with a given code (inverse of `toNat`). -/
def ofNat (n : ℕ) : Problem.Expr :=
  if h0 : n % 8 = 0 then .db (n / 8)
  else if n % 8 = 1 then .ext (n / 8)
  else if n % 8 = 2 then .const (Denumerable.ofNat (List ℕ) (n / 8))
  else
    have h : n / 8 < n := by omega
    have h₁ : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have h₂ : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    if n % 8 = 3 then .union (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 4 then .diff (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 5 then .prod (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 6 then
      .select (n / 8).unpair.1.unpair.1 (n / 8).unpair.1.unpair.2 (ofNat (n / 8).unpair.2)
    else .proj (Denumerable.ofNat (List ℕ) (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
termination_by n

theorem ofNat_eight_mul_add (p i : ℕ) (hi : i < 8) :
    ofNat (8 * p + i) =
    if i = 0 then .db p
    else if i = 1 then .ext p
    else if i = 2 then .const (Denumerable.ofNat (List ℕ) p)
    else if i = 3 then .union (ofNat p.unpair.1) (ofNat p.unpair.2)
    else if i = 4 then .diff (ofNat p.unpair.1) (ofNat p.unpair.2)
    else if i = 5 then .prod (ofNat p.unpair.1) (ofNat p.unpair.2)
    else if i = 6 then .select p.unpair.1.unpair.1 p.unpair.1.unpair.2 (ofNat p.unpair.2)
    else .proj (Denumerable.ofNat (List ℕ) p.unpair.1) (ofNat p.unpair.2) := by
  have h1 : (8 * p + i) % 8 = i := by omega
  have h2 : (8 * p + i) / 8 = p := by omega
  rw [ofNat]
  simp only [h1, h2]
  rfl

theorem ofNat_toNat : ∀ e : Problem.Expr, ofNat (toNat e) = e
  | .db R => by
    rw [toNat, show 8 * R = 8 * R + 0 from rfl, ofNat_eight_mul_add _ _ (by omega)]; simp
  | .ext L => by rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp
  | .const α => by rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp
  | .union e₁ e₂ => by
    rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp [ofNat_toNat e₁, ofNat_toNat e₂]
  | .diff e₁ e₂ => by
    rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp [ofNat_toNat e₁, ofNat_toNat e₂]
  | .prod e₁ e₂ => by
    rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp [ofNat_toNat e₁, ofNat_toNat e₂]
  | .select i j e => by
    rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp [ofNat_toNat e]
  | .proj s e => by
    rw [toNat, ofNat_eight_mul_add _ _ (by omega)]; simp [ofNat_toNat e]

theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hm : 8 * (n / 8) + n % 8 = n := Nat.div_add_mod n 8
    have hp := Nat.pair_unpair (n / 8)
    have hq := Nat.pair_unpair (n / 8).unpair.1
    rw [ofNat]
    split_ifs with c0 c1 c2 c3 c4 c5 c6
    · simp only [toNat]; omega
    · simp only [toNat]; omega
    · simp only [toNat, Denumerable.encode_ofNat]; omega
    all_goals
      have h : n / 8 < n := by omega
      have h₁ : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
      have h₂ : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
      simp only [toNat, ih _ h₁, ih _ h₂, Denumerable.encode_ofNat, hp, hq]
      omega

/-- `toNat` and `ofNat` form a bijection between expressions and `ℕ`. -/
def equivNat : Problem.Expr ≃ ℕ := ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

end Expr

/-- Expressions are coded by `Spec.Expr.toNat`. -/
instance denumerableExpr : Denumerable Problem.Expr := Denumerable.mk' Expr.equivNat

theorem encode_expr (e : Problem.Expr) : Encodable.encode e = Expr.toNat e := rfl

/-! ## Coding of instances -/

/-- An instance is its database schema, its access schema and its expression. -/
def Instance.equivProd :
    Problem.Instance ≃ List ℕ × List (ℕ × Finset AccessPattern) × Problem.Expr where
  toFun x := (x.dbSchema, x.accessSchema, x.expr)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instances are coded through `Instance.equivProd`, with Mathlib's `Denumerable` instances
for `ℕ`, products, lists and finite sets (`Denumerable.finset`), and `denumerableExpr` for
expressions. -/
instance denumerableInstance : Denumerable Problem.Instance :=
  Denumerable.ofEquiv _ Instance.equivProd

/-- The coding of instances used to state undecidability: the `Primcodable` structure of the
bijection `denumerableInstance` between `Problem.Instance` and `ℕ`. -/
instance primcodable : Primcodable Problem.Instance := Primcodable.ofDenumerable _

/-! ## The coding is the standard one

The constructors of expressions and instances, and the fields of instances, are primitive
recursive for this coding. -/

section Primrec

open Encodable

private theorem primrec_code (c : ℕ) {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => 8 * f a + c :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) hf) (Primrec.const c)

theorem primrec_db : Primrec Problem.Expr.db :=
  Primrec.encode_iff.1 <| (primrec_code 0 Primrec.id).of_eq fun _ => rfl

theorem primrec_ext : Primrec Problem.Expr.ext :=
  Primrec.encode_iff.1 <| (primrec_code 1 Primrec.id).of_eq fun _ => rfl

theorem primrec_const : Primrec Problem.Expr.const :=
  Primrec.encode_iff.1 <| (primrec_code 2 Primrec.encode).of_eq fun _ => rfl

theorem primrec₂_union : Primrec₂ Problem.Expr.union :=
  Primrec₂.encode_iff.1 <| (primrec_code 3 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec₂_diff : Primrec₂ Problem.Expr.diff :=
  Primrec₂.encode_iff.1 <| (primrec_code 4 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec₂_prod : Primrec₂ Problem.Expr.prod :=
  Primrec₂.encode_iff.1 <| (primrec_code 5 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec_select :
    Primrec fun x : (ℕ × ℕ) × Problem.Expr => Problem.Expr.select x.1.1 x.1.2 x.2 :=
  Primrec.encode_iff.1 <| (primrec_code 6 (Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec₂_proj : Primrec₂ Problem.Expr.proj :=
  Primrec₂.encode_iff.1 <| (primrec_code 7 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec_equivProd : Primrec Instance.equivProd :=
  Primrec.encode_iff.1 <| (Primrec.encode (α := Problem.Instance)).of_eq fun _ => rfl

theorem primrec_equivProd_symm : Primrec Instance.equivProd.symm :=
  Primrec.encode_iff.1 <|
    (Primrec.encode (α := List ℕ × List (ℕ × Finset AccessPattern) × Problem.Expr)).of_eq
      fun _ => rfl

theorem primrec_dbSchema : Primrec Problem.Instance.dbSchema :=
  (Primrec.fst.comp primrec_equivProd).of_eq fun _ => rfl

theorem primrec_accessSchema : Primrec Problem.Instance.accessSchema :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_equivProd)).of_eq fun _ => rfl

theorem primrec_expr : Primrec Problem.Instance.expr :=
  (Primrec.snd.comp (Primrec.snd.comp primrec_equivProd)).of_eq fun _ => rfl

end Primrec

end Spec

/-- Proposition 18, item 3 (safety): it is undecidable whether an RA expression is safe. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
