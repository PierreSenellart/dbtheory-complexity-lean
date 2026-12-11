import Mathlib

/-!
# Testability of RA expressions with external predicates

Decision problem: given an access schema `E`, a database schema `S`, and an `E`-expression of
relational algebra over `S` (Section 3 of the paper), decide whether the expression is
*testable* (Definition 14): whether membership of a tuple in its output is uniformly computable
(Definition 9), from the database and the tuple, by one deterministic algorithm that may call
the access-pattern oracles of the external predicates.

Conventions:
* the countably infinite set of values `V` is `ℕ`;
* a `k`-ary tuple is a list of length `k`; positions are `1, …, k`;
* the database predicates of the schema `S` are `R₀, …, R_{n-1}`, and the external predicates of
  the access schema `E` are `L₀, …, L_{m-1}`;
* algorithms are oracle partial recursive codes (`OCode`), working on natural numbers that encode
  their inputs and outputs via `Encodable`.
-/

namespace Problem

/-! ## Syntax -/

/-- RA expressions with external predicates (unnamed perspective):
`E ::= R | L | α | E ∪ E | E − E | E × E | σ_{i=j}(E) | π_s(E)`. -/
inductive Expr : Type
  /-- database predicate `R_r` of the database schema -/
  | db (r : ℕ)
  /-- external predicate `L_l` of the access schema -/
  | ext (l : ℕ)
  /-- constant tuple `α ∈ V*`, denoting the singleton relation `{α}` -/
  | const (a : List ℕ)
  | union (e₁ e₂ : Expr)
  | diff (e₁ e₂ : Expr)
  | prod (e₁ e₂ : Expr)
  /-- selection `σ_{i=j}` (positions are `1`-based) -/
  | select (i j : ℕ) (e : Expr)
  /-- projection `π_s`, `s ∈ ℕ*` a list of positions, possibly with repetitions -/
  | proj (s : List ℕ) (e : Expr)
  deriving DecidableEq

/-- An access pattern `I ⇝ O` (sets of `1`-based positions). -/
abbrev AccessPattern : Type := Finset ℕ × Finset ℕ

/-- An instance: a database schema `S` (the list of arities of `R₀, R₁, …`), an access schema `E`
(for each external predicate `L₀, L₁, …`, its arity and the list of its access patterns `E(L)`),
and an RA expression. -/
structure Instance : Type where
  dbSchema : List ℕ
  accessSchema : List (ℕ × List AccessPattern)
  expr : Expr
  deriving DecidableEq

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := max 1 n.size

/-- Number of symbols of an expression, each number counted by its binary length. -/
def Expr.size : Expr → ℕ
  | .db r => 1 + bits r
  | .ext l => 1 + bits l
  | .const a => 1 + (a.map bits).sum
  | .union e₁ e₂ => 1 + e₁.size + e₂.size
  | .diff e₁ e₂ => 1 + e₁.size + e₂.size
  | .prod e₁ e₂ => 1 + e₁.size + e₂.size
  | .select i j e => 1 + bits i + bits j + e.size
  | .proj s e => 1 + (s.map bits).sum + e.size

/-- Size of an access pattern `I ⇝ O`. -/
def patternSize (p : AccessPattern) : ℕ :=
  1 + p.1.sum bits + p.2.sum bits

/-- Size of an instance: size of the database schema, of the access schema, and of the
expression. -/
def size (x : Instance) : ℕ :=
  (x.dbSchema.map (fun k => 1 + bits k)).sum +
  (x.accessSchema.map (fun le => 1 + bits le.1 + (le.2.map patternSize).sum)).sum +
  x.expr.size

/-! ## Well-formedness -/

/-- Arity of an expression, or `none` if it is not a well-formed `E`-expression over `S`
(unknown predicate, arity mismatch in `∪`/`−`, or a position outside `1, …, ar(E)`). -/
def Expr.arity (x : Instance) : Expr → Option ℕ
  | .db r => x.dbSchema[r]?
  | .ext l => (x.accessSchema[l]?).map Prod.fst
  | .const a => some a.length
  | .union e₁ e₂ => do
      let k₁ ← e₁.arity x
      let k₂ ← e₂.arity x
      if k₁ = k₂ then some k₁ else none
  | .diff e₁ e₂ => do
      let k₁ ← e₁.arity x
      let k₂ ← e₂.arity x
      if k₁ = k₂ then some k₁ else none
  | .prod e₁ e₂ => do
      let k₁ ← e₁.arity x
      let k₂ ← e₂.arity x
      some (k₁ + k₂)
  | .select i j e => do
      let k ← e.arity x
      if 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k then some k else none
  | .proj s e => do
      let k ← e.arity x
      if ∀ p ∈ s, 1 ≤ p ∧ p ≤ k then some s.length else none

/-- The set `[k] = {1, …, k}` of positions of a `k`-ary tuple. -/
def positions (k : ℕ) : Finset ℕ := Finset.Icc 1 k

/-- Every access pattern of the access schema is a `k`-ary access pattern, where `k` is the arity
of its external predicate. -/
def AccessSchemaWF (x : Instance) : Prop :=
  ∀ le ∈ x.accessSchema, ∀ p ∈ le.2, p.1 ⊆ positions le.1 ∧ p.2 ⊆ positions le.1

/-- The access patterns available for the external predicate `L_l`: those of `E(L_l)` together
with the trivial pattern `[ar(L_l)] ⇝ ∅` (Remark 3). -/
def availablePatterns (x : Instance) (l : ℕ) : List AccessPattern :=
  match x.accessSchema[l]? with
  | some (k, ps) => (positions k, ∅) :: ps
  | none => []

/-! ## Access patterns and interpretations -/

/-- Restriction of a tuple `t` to a set `P` of positions, as the list of its values at the
positions of `P` in increasing order (a `P`-tuple). -/
def restrict (t : List ℕ) (P : Finset ℕ) : List ℕ :=
  (P.sort (· ≤ ·)).map (fun p => t.getD (p - 1) 0)

/-- `Access^{I⇝O}_R(α)`: the `O`-tuples `β` such that some tuple of `R` extends both the
`I`-tuple `α` and `β` (Definition 1). -/
def access (R : Set (List ℕ)) (I O : Finset ℕ) (α : List ℕ) : Set (List ℕ) :=
  {β | ∃ γ ∈ R, restrict γ I = α ∧ restrict γ O = β}

open Classical in
/-- The oracle function `Access^{I⇝O}_R` on encodings: an encoded `I`-tuple is mapped to the
encoding of the finite set of `O`-tuples it returns (inputs that are not encodings, or for which
the set is infinite, are mapped to `0`). -/
noncomputable def accessOracle (R : Set (List ℕ)) (I O : Finset ℕ) (n : ℕ) : ℕ :=
  match Encodable.decode (α := List ℕ) n with
  | some α =>
      if h : (access R I O α).Finite then Encodable.encode h.toFinset else 0
  | none => 0

/-- Relation `R` supports `I ⇝ O`: `Access^{I⇝O}_R(α)` is finite for every `I`-tuple `α`, and the
function `Access^{I⇝O}_R` is computable (Definition 1). -/
def Supports (R : Set (List ℕ)) (I O : Finset ℕ) : Prop :=
  (∀ α : List ℕ, α.length = I.card → (access R I O α).Finite) ∧
  Computable (accessOracle R I O)

/-- `λ` is an `E`-interpretation (Definition 5): for each external predicate `L_l` of the access
schema, `λ(L_l)` is a relation of arity `ar(L_l)` supporting every access pattern available for
`L_l`. -/
def IsInterp (x : Instance) (lam : ℕ → Set (List ℕ)) : Prop :=
  ∀ l : ℕ, ∀ le ∈ x.accessSchema[l]?,
    (∀ t ∈ lam l, t.length = le.1) ∧
    ∀ p ∈ availablePatterns x l, Supports (lam l) p.1 p.2

/-- A database over `S`, given as one finite list of tuples per database predicate (the list
represents the finite relation formed by its elements), where every tuple has the arity of its
predicate. -/
def IsDatabase (x : Instance) (D : List (List (List ℕ))) : Prop :=
  D.length = x.dbSchema.length ∧
  ∀ r : ℕ, ∀ k ∈ x.dbSchema[r]?, ∀ t ∈ D.getD r [], t.length = k

/-! ## Semantics -/

/-- The semantics `⟦E⟧(λ, D)` of an expression (set of tuples, as lists). -/
def Expr.sem (lam : ℕ → Set (List ℕ)) (D : List (List (List ℕ))) : Expr → Set (List ℕ)
  | .db r => {t | t ∈ D.getD r []}
  | .ext l => lam l
  | .const a => {a}
  | .union e₁ e₂ => e₁.sem lam D ∪ e₂.sem lam D
  | .diff e₁ e₂ => e₁.sem lam D \ e₂.sem lam D
  | .prod e₁ e₂ => {t | ∃ t₁ ∈ e₁.sem lam D, ∃ t₂ ∈ e₂.sem lam D, t = t₁ ++ t₂}
  | .select i j e => {t | t ∈ e.sem lam D ∧ t.getD (i - 1) 0 = t.getD (j - 1) 0}
  | .proj s e => {t | ∃ u ∈ e.sem lam D, t = s.map (fun p => u.getD (p - 1) 0)}

/-! ## Algorithms with oracles -/

/-- Codes of partial recursive functions relative to oracles: those of
`Nat.Partrec.Code`, plus a call to the oracle `L_l^{I⇝O}`. -/
inductive OCode : Type
  | zero
  | succ
  | left
  | right
  /-- call of the oracle named `L_l^{I⇝O}` -/
  | oracle (l : ℕ) (I O : Finset ℕ)
  | pair (cf cg : OCode)
  | comp (cf cg : OCode)
  | prec (cf cg : OCode)
  | rfind' (cf : OCode)

/-- Evaluation of an oracle code, given the interpretation `Ω` of the oracle names
(as in `Nat.Partrec.Code.eval`). -/
def OCode.eval (Ω : ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) : OCode → ℕ →. ℕ
  | .zero => pure 0
  | .succ => fun n => Part.some n.succ
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle l I O => Ω l I O
  | .pair cf cg => fun n => Nat.pair <$> cf.eval Ω n <*> cg.eval Ω n
  | .comp cf cg => fun n => cg.eval Ω n >>= cf.eval Ω
  | .prec cf cg =>
      Nat.unpaired fun a n =>
        n.rec (cf.eval Ω a) fun y IH => do
          let i ← IH
          cg.eval Ω (Nat.pair a (Nat.pair y i))
  | .rfind' cf =>
      Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun m => m = 0) <$> cf.eval Ω (Nat.pair a (n + m))).map (· + m)

open Classical in
/-- The oracles of an `E`-algorithm under the interpretation `λ` (Definition 9): the oracle
`L_l^{I⇝O}` exists for each external predicate `L_l` of the access schema and each access pattern
`I ⇝ O` available for it, and is interpreted as `Access^{I⇝O}_{λ(L_l)}`; other oracle names are
undefined everywhere. -/
noncomputable def oracles (x : Instance) (lam : ℕ → Set (List ℕ)) :
    ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ :=
  fun l I O n =>
    if (I, O) ∈ availablePatterns x l then Part.some (accessOracle (lam l) I O n) else Part.none

open Classical in
/-- The expression `x.expr`, of arity `k`, is testable (Definition 14): the function
`⟦E⟧^{[k]⇝∅}`, i.e. `(λ, D, α) ↦ [α ∈ ⟦E⟧(λ, D)]`, is uniformly computable: a single algorithm
with oracles computes it from the encoding of `(D, α)` for every `E`-interpretation `λ`, every
database `D` over `S`, and every `k`-ary tuple `α` (output `1` for the set `{()}`, `0` for `∅`). -/
def Testable (x : Instance) (k : ℕ) : Prop :=
  ∃ c : OCode, ∀ lam : ℕ → Set (List ℕ), IsInterp x lam →
    ∀ D : List (List (List ℕ)), IsDatabase x D →
    ∀ α : List ℕ, α.length = k →
      c.eval (oracles x lam) (Encodable.encode (D, α)) =
        Part.some (if α ∈ x.expr.sem lam D then 1 else 0)

/-- Yes-instances: the access schema and the expression are well formed, and the expression is
testable. -/
def IsYes (x : Instance) : Prop :=
  AccessSchemaWF x ∧ ∃ k, x.expr.arity x = some k ∧ Testable x k

end Problem
