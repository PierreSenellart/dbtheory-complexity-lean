import Mathlib

/-!
# The missing answer repair decision problem `MA^RA_dec`

Comer and Tannen, *The Complexity of Finding Missing Answer Repairs*,
Definitions 3.1 and 3.2, for the class `L = RA` of relational algebra queries
(Corollary 4.3, item 3).

Input: a query `Q` of the relational algebra, a database instance `I`, and a tuple `a`
with `len(a) = arity(Q)`.
Question: is there a repair `U` with respect to `⟨Q, I, a⟩`? That is, an update
`U = (Ins, Del)` with `Ins ⊆ Facts(Dom) \ I` and `Del ⊆ I` finite, such that
`a ∈ Q(I_U)` where `I_U = (I ∪ Ins) \ Del`.

Constants (the set `Dom`) are natural numbers. The EDB schema `Σ` (variable `S` below) is a finite list of
arities: relation symbol `R` (a natural number `R < Σ.length`) has arity `Σ[R]`.
The relational algebra is the unnamed (positional) algebra of Abiteboul, Hull and
Vianu, *Foundations of Databases*, Section 4.4 and Chapter 5: relation symbols,
constant singletons `{⟨c⟩}`, selections `σ_{i=j}` and `σ_{i=c}`, projections
`π_{i₁,…,iₖ}`, cartesian product, union and difference. Positions are 0-based.
-/

namespace Problem

/-- Constants of the domain `Dom`. -/
abbrev Const := ℕ

/-- A schema: the list of arities of the EDB relation symbols `0, 1, …, length - 1`. -/
abbrev Schema := List ℕ

/-- A fact `R(c₁, …, cₖ)`, represented as the relation symbol `R` and the tuple
`[c₁, …, cₖ]`. -/
abbrev Fact := ℕ × List Const

/-- A database instance: a finite set of facts. -/
abbrev Database := Finset Fact

/-- `f` is a fact over the schema `Σ`: its relation symbol belongs to `Σ` and its
tuple has the arity of that symbol. -/
def IsFact (S : Schema) (f : Fact) : Prop :=
  f.1 < S.length ∧ f.2.length = S.getD f.1 0

/-- `I` is an instance over the schema `Σ`: a finite set of facts over `Σ`. -/
def IsDatabase (S : Schema) (I : Database) : Prop :=
  ∀ f ∈ I, IsFact S f

/-- Expressions of the (unnamed) relational algebra. -/
inductive RAExpr where
  /-- The EDB relation symbol with the given index in the schema. -/
  | rel (R : ℕ)
  /-- The constant query `{⟨c⟩}` (a unary relation containing one tuple). -/
  | const (c : Const)
  /-- Selection `σ_{i = j}(q)`: tuples whose `i`-th and `j`-th entries coincide. -/
  | selEq (i j : ℕ) (q : RAExpr)
  /-- Selection `σ_{i = c}(q)`: tuples whose `i`-th entry is the constant `c`. -/
  | selConst (i : ℕ) (c : Const) (q : RAExpr)
  /-- Projection `π_{i₁,…,iₖ}(q)` (positions may be repeated or reordered). -/
  | proj (is : List ℕ) (q : RAExpr)
  /-- Cartesian product `q₁ × q₂`. -/
  | prod (q₁ q₂ : RAExpr)
  /-- Union `q₁ ∪ q₂`. -/
  | union (q₁ q₂ : RAExpr)
  /-- Difference `q₁ − q₂`. -/
  | diff (q₁ q₂ : RAExpr)
  deriving DecidableEq, Repr

namespace RAExpr

/-- The arity (output width) of an expression over the schema `Σ`. -/
def arity (S : Schema) : RAExpr → ℕ
  | rel R => S.getD R 0
  | const _ => 1
  | selEq _ _ q => arity S q
  | selConst _ _ q => arity S q
  | proj is _ => is.length
  | prod q₁ q₂ => arity S q₁ + arity S q₂
  | union q₁ _ => arity S q₁
  | diff q₁ _ => arity S q₁

/-- Well-typedness of an expression over the schema `Σ`: relation symbols belong to
`Σ`, selection and projection positions are within the arity of their argument, and
the two arguments of a union or a difference have the same arity. -/
def WellTyped (S : Schema) : RAExpr → Prop
  | rel R => R < S.length
  | const _ => True
  | selEq i j q => WellTyped S q ∧ i < arity S q ∧ j < arity S q
  | selConst i _ q => WellTyped S q ∧ i < arity S q
  | proj is q => WellTyped S q ∧ ∀ i ∈ is, i < arity S q
  | prod q₁ q₂ => WellTyped S q₁ ∧ WellTyped S q₂
  | union q₁ q₂ => WellTyped S q₁ ∧ WellTyped S q₂ ∧ arity S q₁ = arity S q₂
  | diff q₁ q₂ => WellTyped S q₁ ∧ WellTyped S q₂ ∧ arity S q₁ = arity S q₂

/-- The answer `Q(I)` of an expression on a database instance `I`: a finite set of
tuples. -/
def eval (I : Database) : RAExpr → Finset (List Const)
  | rel R => (I.filter (fun f => f.1 = R)).image Prod.snd
  | const c => {[c]}
  | selEq i j q => (eval I q).filter (fun t => t.getD i 0 = t.getD j 0)
  | selConst i c q => (eval I q).filter (fun t => t.getD i 0 = c)
  | proj is q => (eval I q).image (fun t => is.map (fun i => t.getD i 0))
  | prod q₁ q₂ => (eval I q₁ ×ˢ eval I q₂).image (fun p => p.1 ++ p.2)
  | union q₁ q₂ => eval I q₁ ∪ eval I q₂
  | diff q₁ q₂ => eval I q₁ \ eval I q₂

end RAExpr

/-- An update `U = (Ins, Del)`: finite sets of facts to be inserted and deleted
(Definition 3.1). -/
structure Update where
  ins : Finset Fact
  del : Finset Fact

namespace Update

/-- `U` is an update for the instance `I` over the schema `Σ`:
`Ins ⊆ Facts(Dom) \ I` and `Del ⊆ I`. -/
def IsUpdateFor (S : Schema) (I : Database) (U : Update) : Prop :=
  (∀ f ∈ U.ins, IsFact S f ∧ f ∉ I) ∧ U.del ⊆ I

/-- The updated instance `I_U = (I ∪ Ins) \ Del`. -/
def apply (U : Update) (I : Database) : Database :=
  (I ∪ U.ins) \ U.del

end Update

/-- `U` is a repair with respect to `⟨Q, I, a⟩` (Definition 3.1): an update for `I`
with `a ∈ Q(I_U)`. -/
def IsRepair (S : Schema) (Q : RAExpr) (I : Database) (a : List Const) (U : Update) :
    Prop :=
  U.IsUpdateFor S I ∧ a ∈ RAExpr.eval (U.apply I) Q

/-- An input `⟨Q, I, a⟩` of `MA^RA_dec`, together with the EDB schema `Σ` it is over. -/
structure Instance where
  /-- The EDB schema `Σ`, as the list of arities of its relation symbols. -/
  schema : Schema
  /-- The relational algebra query `Q`. -/
  query : RAExpr
  /-- The database instance `I`. -/
  db : Database
  /-- The tuple `a`. -/
  tuple : List Const

/-- Number of bits of the binary representation of a natural number (at least 1). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a list of numbers: one unit for the list plus the bit length of each entry. -/
def listSize (l : List ℕ) : ℕ := 1 + (l.map bitLength).sum

/-- Size of a relational algebra expression: one unit per node plus the bit length of
every relation symbol, position and constant occurring in it. -/
def RAExpr.size : RAExpr → ℕ
  | rel R => 1 + bitLength R
  | const c => 1 + bitLength c
  | selEq i j q => 1 + bitLength i + bitLength j + RAExpr.size q
  | selConst i c q => 1 + bitLength i + bitLength c + RAExpr.size q
  | proj is q => 1 + listSize is + RAExpr.size q
  | prod q₁ q₂ => 1 + RAExpr.size q₁ + RAExpr.size q₂
  | union q₁ q₂ => 1 + RAExpr.size q₁ + RAExpr.size q₂
  | diff q₁ q₂ => 1 + RAExpr.size q₁ + RAExpr.size q₂

/-- Size of a database instance: for each fact, the bit length of its relation symbol
plus the size of its tuple. -/
def databaseSize (I : Database) : ℕ :=
  1 + I.sum (fun f => bitLength f.1 + listSize f.2)

/-- Size of an input: sizes of the schema, the query, the instance and the tuple. -/
def size (x : Instance) : ℕ :=
  listSize x.schema + x.query.size + databaseSize x.db + listSize x.tuple

/-- Yes-instances of `MA^RA_dec`: the query is a well-typed relational algebra query
over the schema, the instance is a finite set of facts over the schema, the tuple has
length `arity(Q)`, and a repair with respect to `⟨Q, I, a⟩` exists. -/
def IsYes (x : Instance) : Prop :=
  RAExpr.WellTyped x.schema x.query ∧
  IsDatabase x.schema x.db ∧
  x.tuple.length = RAExpr.arity x.schema x.query ∧
  ∃ U : Update, IsRepair x.schema x.query x.db x.tuple U

end Problem
