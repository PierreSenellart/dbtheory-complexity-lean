import Problem

/-!
# Statement of Corollary 4.3, item 3: `MA^RA_dec` is undecidable

Comer and Tannen, *The Complexity of Finding Missing Answer Repairs*, Corollary 4.3 item 3.

Undecidability is stated in Mathlib's vocabulary: `ComputablePred p` for a predicate `p` on a
type with a `Primcodable` coding as natural numbers. This file gives the coding
`Spec.primcodable` of the inputs `Problem.Instance` and the statement `MainStatement`.

The coding is a bijection between `Problem.Instance` and `ℕ` (a `Denumerable` structure),
built from Mathlib's standard codings and an explicit `Nat.pair` coding of relational algebra
expressions:

* natural numbers code themselves;
* pairs are coded by `Nat.pair` (Mathlib's `Denumerable` instance for products);
* lists are coded by Mathlib's `Denumerable (List α)` instance;
* finite sets (the database instance) are coded by Mathlib's `Denumerable (Finset α)` instance:
  the codes of the elements, sorted increasingly, are stored as the list of their successive
  differences;
* an expression `RAExpr` is coded by `8 * p + t`, where `t < 8` is the index of its
  constructor and `p` pairs its arguments (`Spec.RAExpr.toNat`);
* an input `⟨Σ, Q, I, a⟩` is coded as the code of the nested pair `(Σ, (Q, (I, a)))`.
-/

namespace Spec

open Problem

namespace RAExpr

open Problem.RAExpr

/-- The code of a relational algebra expression. The constructor with index `t`
(in the order `rel, const, selEq, selConst, proj, prod, union, diff`, from `0` to `7`) and
arguments paired into `p` has code `8 * p + t`:

* `rel R ↦ 8 * R`,
* `const c ↦ 8 * c + 1`,
* `selEq i j q ↦ 8 * ⟪i, ⟪j, q⟫⟫ + 2`,
* `selConst i c q ↦ 8 * ⟪i, ⟪c, q⟫⟫ + 3`,
* `proj is q ↦ 8 * ⟪encode is, q⟫ + 4`,
* `prod q₁ q₂ ↦ 8 * ⟪q₁, q₂⟫ + 5`, `union ↦ … + 6`, `diff ↦ … + 7`,

where `⟪x, y⟫ = Nat.pair x y` and subexpressions are replaced by their codes. -/
def toNat : Problem.RAExpr → ℕ
  | rel R => 8 * R
  | const c => 8 * c + 1
  | selEq i j q => 8 * Nat.pair i (Nat.pair j (toNat q)) + 2
  | selConst i c q => 8 * Nat.pair i (Nat.pair c (toNat q)) + 3
  | proj is q => 8 * Nat.pair (Encodable.encode is) (toNat q) + 4
  | prod q₁ q₂ => 8 * Nat.pair (toNat q₁) (toNat q₂) + 5
  | union q₁ q₂ => 8 * Nat.pair (toNat q₁) (toNat q₂) + 6
  | diff q₁ q₂ => 8 * Nat.pair (toNat q₁) (toNat q₂) + 7

/-- The expression with a given code: the inverse of `toNat`. -/
def ofNat (n : ℕ) : Problem.RAExpr :=
  if h0 : n % 8 = 0 then rel (n / 8)
  else if h1 : n % 8 = 1 then const (n / 8)
  else
    have hp : n / 8 < n := Nat.div_lt_self (by omega) (by norm_num)
    have h1 : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hp
    have h2 : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hp
    have h22 : (n / 8).unpair.2.unpair.2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) h2
    if n % 8 = 2 then
      selEq (n / 8).unpair.1 (n / 8).unpair.2.unpair.1 (ofNat (n / 8).unpair.2.unpair.2)
    else if n % 8 = 3 then
      selConst (n / 8).unpair.1 (n / 8).unpair.2.unpair.1 (ofNat (n / 8).unpair.2.unpair.2)
    else if n % 8 = 4 then
      proj (Denumerable.ofNat (List ℕ) (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 5 then prod (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else if n % 8 = 6 then union (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
    else diff (ofNat (n / 8).unpair.1) (ofNat (n / 8).unpair.2)
termination_by n

private theorem div_eight (p j : ℕ) (hj : j < 8) : (8 * p + j) / 8 = p := by omega

theorem ofNat_toNat : ∀ q : Problem.RAExpr, ofNat (toNat q) = q
  | rel R => by rw [toNat, ofNat]; simp
  | const c => by rw [toNat, ofNat]; simp [div_eight]
  | selEq i j q => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q]
  | selConst i c q => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q]
  | proj is q => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q]
  | prod q₁ q₂ => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q₁, ofNat_toNat q₂]
  | union q₁ q₂ => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q₁, ofNat_toNat q₂]
  | diff q₁ q₂ => by
    rw [toNat, ofNat]; simp [div_eight, ofNat_toNat q₁, ofNat_toNat q₂]

theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdiv := Nat.div_add_mod n 8
    have hlt := Nat.mod_lt n (show 8 > 0 by norm_num)
    rw [ofNat]
    by_cases h0 : n % 8 = 0
    · simp [h0, toNat]; omega
    by_cases h1 : n % 8 = 1
    · simp [h1, toNat]; omega
    have hp : n / 8 < n := Nat.div_lt_self (by omega) (by norm_num)
    have hl : (n / 8).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hp
    have hr : (n / 8).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hp
    have hrr : (n / 8).unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hr
    simp only [h0, h1, ↓reduceDIte]
    by_cases h2 : n % 8 = 2
    · simp [h2, toNat, ih _ hrr]; omega
    by_cases h3 : n % 8 = 3
    · simp [h3, toNat, ih _ hrr]; omega
    by_cases h4 : n % 8 = 4
    · simp [h4, toNat, ih _ hr]; omega
    by_cases h5 : n % 8 = 5
    · simp [h5, toNat, ih _ hl, ih _ hr]; omega
    by_cases h6 : n % 8 = 6
    · simp [h6, toNat, ih _ hl, ih _ hr]; omega
    · have h7 : n % 8 = 7 := by omega
      simp [h7, toNat, ih _ hl, ih _ hr]; omega

/-- The bijection between relational algebra expressions and natural numbers. -/
def equivNat : Problem.RAExpr ≃ ℕ := ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

/-- Relational algebra expressions are coded bijectively by `toNat`. -/
instance denumerable : Denumerable Problem.RAExpr := Denumerable.mk' equivNat

theorem encode_eq_toNat (q : Problem.RAExpr) : Encodable.encode q = toNat q := rfl

/-! The constructors of `RAExpr` are primitive recursive for this coding. -/

theorem primrec_rel : Primrec Problem.RAExpr.rel :=
  ((Primrec.ofNat Problem.RAExpr).comp
    (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id)).of_eq
    fun R => ofNat_toNat (Problem.RAExpr.rel R)

theorem primrec_const : Primrec Problem.RAExpr.const :=
  ((Primrec.ofNat Problem.RAExpr).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id)
      (Primrec.const 1))).of_eq
    fun c => ofNat_toNat (Problem.RAExpr.const c)

theorem primrec_selEq :
    Primrec fun x : ℕ × ℕ × Problem.RAExpr => Problem.RAExpr.selEq x.1 x.2.1 x.2.2 :=
  ((Primrec.ofNat Problem.RAExpr).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8)
        (Primrec₂.natPair.comp Primrec.fst
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.const 2))).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.selEq x.1 x.2.1 x.2.2)

theorem primrec_selConst :
    Primrec fun x : ℕ × ℕ × Problem.RAExpr => Problem.RAExpr.selConst x.1 x.2.1 x.2.2 :=
  ((Primrec.ofNat Problem.RAExpr).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8)
        (Primrec₂.natPair.comp Primrec.fst
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.const 3))).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.selConst x.1 x.2.1 x.2.2)

theorem primrec_proj : Primrec₂ Problem.RAExpr.proj :=
  ((Primrec.ofNat Problem.RAExpr).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4))).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.proj x.1 x.2)

/-- The code of a binary constructor with index `t`. -/
private theorem primrec_binary (t : ℕ) :
    Primrec fun x : Problem.RAExpr × Problem.RAExpr =>
      8 * Nat.pair (Encodable.encode x.1) (Encodable.encode x.2) + t :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 8)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)))
    (Primrec.const t)

theorem primrec_prod : Primrec₂ Problem.RAExpr.prod :=
  ((Primrec.ofNat Problem.RAExpr).comp (primrec_binary 5)).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.prod x.1 x.2)

theorem primrec_union : Primrec₂ Problem.RAExpr.union :=
  ((Primrec.ofNat Problem.RAExpr).comp (primrec_binary 6)).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.union x.1 x.2)

theorem primrec_diff : Primrec₂ Problem.RAExpr.diff :=
  ((Primrec.ofNat Problem.RAExpr).comp (primrec_binary 7)).of_eq
    fun x => ofNat_toNat (Problem.RAExpr.diff x.1 x.2)

end RAExpr

/-- An input `⟨Σ, Q, I, a⟩` as the nested tuple `(Σ, (Q, (I, a)))`. -/
def instanceEquiv :
    Problem.Instance ≃ Schema × Problem.RAExpr × Database × List Const where
  toFun x := (x.schema, x.query, x.db, x.tuple)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijective coding of inputs as natural numbers: the code of `⟨Σ, Q, I, a⟩` is the code
of `(Σ, (Q, (I, a)))`, with the schema and the tuple coded as lists of numbers, the query by
`Spec.RAExpr.toNat` and the database by Mathlib's coding of finite sets of facts (each fact
`(R, t)` coded as `Nat.pair R (encode t)`). -/
@[instance_reducible]
def denumerable : Denumerable Problem.Instance := Denumerable.ofEquiv _ instanceEquiv

/-- The coding of `MA^RA_dec` inputs as natural numbers (the `Primcodable` structure induced by
the bijection `Spec.denumerable`). -/
@[instance_reducible]
def primcodable : Primcodable Problem.Instance :=
  @Primcodable.ofDenumerable _ denumerable

/-- The code of an input is the code of the tuple `(Σ, (Q, (I, a)))` (for the `Denumerable`
coding of tuples; Mathlib's `Finset.encodable` is a different coding of finite sets). -/
theorem encode_eq (x : Problem.Instance) :
    @Encodable.encode _ primcodable.toEncodable x =
      @Encodable.encode (Schema × Problem.RAExpr × Database × List Const)
        Primcodable.toEncodable (instanceEquiv x) := rfl

/-- Building an input from its components, and taking it apart, are primitive recursive for
this coding. -/
theorem primrec_instanceEquiv : @Primrec _ _ primcodable _ instanceEquiv :=
  (@Primrec.encode_iff _ _ primcodable _ _).1 (@Primrec.encode _ primcodable)

theorem primrec_instanceEquiv_symm : @Primrec _ _ _ primcodable instanceEquiv.symm :=
  (@Primrec.encode_iff _ _ _ primcodable _).1
    (Primrec.encode.of_eq fun y => (encode_eq (instanceEquiv.symm y)).symm)

end Spec

/-- Corollary 4.3, item 3: `MA^RA_dec` is undecidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
