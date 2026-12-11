import Mathlib

/-!
# The missing answer decision problem `MA^L_dec` for `L ∈ {Datalog, sp-Datalog}`

Formalization of Definition 3.2 (item 1) of Comer and Tannen, "The Complexity of Finding
Missing Answer Repairs", for the query classes of Section 2: `Datalog` and semi-positive
Datalog (`sp-Datalog`). The input is a triple `⟨Q, I, a⟩`. The query class `L` and the finite
schema `Σ` of extensional predicates (fixed throughout the paper) form the fixed part.

Constants (`Dom`) and variables (`Var`) are both modeled by `ℕ`.
-/

namespace Problem

/-- The two query classes considered in Corollary 4.3, item 2. -/
inductive QueryLang : Type
  | datalog
  | spDatalog
  deriving DecidableEq, Repr

/-- The fixed EDB schema `Σ`: the `i`-th entry is the arity of the extensional relation
symbol `R_i`. -/
abbrev Schema : Type := List ℕ

/-- The fixed part of the input: the query class `L` and the fixed EDB schema `Σ`. -/
structure Param : Type where
  lang : QueryLang
  schema : Schema

/-- A term: a variable (from `Var = ℕ`) or a constant (from `Dom = ℕ`). -/
inductive Term : Type
  | var (x : ℕ)
  | const (c : ℕ)
  deriving DecidableEq, Repr

/-- An intensional relation symbol from the infinite IDB schema `S`; it carries its arity,
so that `S` contains infinitely many symbols of each arity. -/
structure IdbSym : Type where
  name : ℕ
  arity : ℕ
  deriving DecidableEq, Repr

/-- A body literal of a (semi-positive) Datalog rule:
* `edb R ts` : positive extensional atom `R(ts)` (`R` is an index into `Σ`);
* `idb S ts` : positive intensional atom `S(ts)`;
* `eq s t`   : equality atom `s = t`;
* `negEdb R ts` : negated extensional atom `¬R(ts)` (sp-Datalog only);
* `neq s t`  : inequality atom `s ≠ t` (sp-Datalog only). -/
inductive Literal : Type
  | edb (R : ℕ) (ts : List Term)
  | idb (S : IdbSym) (ts : List Term)
  | eq (s t : Term)
  | negEdb (R : ℕ) (ts : List Term)
  | neq (s t : Term)
  deriving DecidableEq, Repr

/-- A rule `S(x) :- α₁, …, αₙ`; the head is an intensional atom whose arguments are
variables. -/
structure Rule : Type where
  headSym : IdbSym
  headVars : List ℕ
  body : List Literal
  deriving DecidableEq, Repr

/-- A (semi-positive) Datalog program: a finite sequence of rules and a designated
answer predicate `ans_P`. -/
structure Program : Type where
  rules : List Rule
  ans : IdbSym
  deriving DecidableEq, Repr

/-- A fact `R(c₁, …, c_k)`: an index `R` into `Σ` and a tuple of constants. -/
abbrev Fact : Type := ℕ × List ℕ

/-- The measured part of the input: a query `Q`, an instance `I` (a finite set of facts,
given as a list) and a tuple `a` of constants. -/
structure Instance : Type where
  query : Program
  inst : List Fact
  tuple : List ℕ

/-! ### Syntax: well-formedness -/

/-- Variables of a term. -/
def Term.vars : Term → List ℕ
  | .var x => [x]
  | .const _ => []

/-- Variables of a literal. -/
def Literal.vars : Literal → List ℕ
  | .edb _ ts => ts.flatMap Term.vars
  | .idb _ ts => ts.flatMap Term.vars
  | .eq s t => s.vars ++ t.vars
  | .negEdb _ ts => ts.flatMap Term.vars
  | .neq s t => s.vars ++ t.vars

/-- A literal is a positive literal (an atom: relational or equality). -/
def Literal.IsPositive : Literal → Prop
  | .edb _ _ => True
  | .idb _ _ => True
  | .eq _ _ => True
  | .negEdb _ _ => False
  | .neq _ _ => False

/-- The literal is allowed in rule bodies of the query class `L`: Datalog allows positive
literals (relational and equality atoms); sp-Datalog additionally allows negated extensional
atoms and inequality atoms. -/
def Literal.AllowedIn : QueryLang → Literal → Prop
  | .datalog, l => l.IsPositive
  | .spDatalog, _ => True

/-- The literal respects the arities of `Σ` and of the IDB symbols. -/
def Literal.ArityOk (sch : Schema) : Literal → Prop
  | .edb R ts => ∃ k, sch[R]? = some k ∧ ts.length = k
  | .idb S ts => ts.length = S.arity
  | .eq _ _ => True
  | .negEdb R ts => ∃ k, sch[R]? = some k ∧ ts.length = k
  | .neq _ _ => True

/-- IDB symbols occurring in a literal. -/
def Literal.idbSyms : Literal → List IdbSym
  | .idb S _ => [S]
  | _ => []

/-- All variables of a rule (head and body). -/
def Rule.vars (r : Rule) : List ℕ := r.headVars ++ r.body.flatMap Literal.vars

/-- Well-formedness of a rule of a program `P` of class `L` over schema `Σ`:
* the head `S(x)` satisfies `len(x) = arity(S)`;
* every body literal is allowed in `L` and has the right arity;
* `x ⊆ var(body)`;
* safety: every variable of the rule occurs in some positive literal of the body;
* every IDB symbol occurring in the body occurs in the head of some rule of `P`. -/
def Rule.WellFormed (L : QueryLang) (sch : Schema) (P : Program) (r : Rule) : Prop :=
  r.headVars.length = r.headSym.arity ∧
  (∀ l ∈ r.body, l.AllowedIn L ∧ l.ArityOk sch) ∧
  (∀ x ∈ r.headVars, ∃ l ∈ r.body, x ∈ l.vars) ∧
  (∀ x ∈ r.vars, ∃ l ∈ r.body, l.IsPositive ∧ x ∈ l.vars) ∧
  (∀ l ∈ r.body, ∀ S ∈ l.idbSyms, ∃ r' ∈ P.rules, r'.headSym = S)

/-- `P` is a program of class `L` over the EDB schema `Σ`. -/
def Program.WellFormed (L : QueryLang) (sch : Schema) (P : Program) : Prop :=
  ∀ r ∈ P.rules, r.WellFormed L sch P

/-- A fact is an extensional atom over `Σ` without variables (correct arity). -/
def FactWellFormed (sch : Schema) (f : Fact) : Prop :=
  ∃ k, sch[f.1]? = some k ∧ f.2.length = k

/-! ### Semantics -/

/-- Value of a term under a variable assignment `ν : Var → Dom`. -/
def Term.eval (ν : ℕ → ℕ) : Term → ℕ
  | .var x => ν x
  | .const c => c

/-- Satisfaction of the non-intensional literals of a body by the assignment `ν` in the
instance `J`; intensional atoms are handled by `Derives`. -/
def Literal.HoldsExt (J : Set Fact) (ν : ℕ → ℕ) : Literal → Prop
  | .edb R ts => (R, ts.map (Term.eval ν)) ∈ J
  | .idb _ _ => True
  | .eq s t => s.eval ν = t.eval ν
  | .negEdb R ts => (R, ts.map (Term.eval ν)) ∉ J
  | .neq s t => s.eval ν ≠ t.eval ν

/-- The least fixpoint semantics of a (semi-positive) Datalog program `P` on the
extensional instance `J`: `Derives P J S c` holds iff the IDB fact `S(c)` is in the least
model of `P` over `J` (assignments range over all of `Dom`). -/
inductive Derives (P : Program) (J : Set Fact) : IdbSym → List ℕ → Prop
  | rule (r : Rule) (hr : r ∈ P.rules) (ν : ℕ → ℕ)
      (hidb : ∀ S ts, Literal.idb S ts ∈ r.body → Derives P J S (ts.map (Term.eval ν)))
      (hext : ∀ l ∈ r.body, l.HoldsExt J ν) :
      Derives P J r.headSym (r.headVars.map ν)

/-- `a ∈ Q(J)`: the tuple `a` is in the answer of `P` on `J`, i.e. `ans_P(a)` is derived. -/
def InAnswer (P : Program) (J : Set Fact) (a : List ℕ) : Prop :=
  Derives P J P.ans a

/-! ### Updates and repairs (Definition 3.1) -/

/-- An update `U = (Ins, Del)` given by two finite sets of facts. -/
structure Update : Type where
  ins : Finset Fact
  del : Finset Fact

/-- `U` is an update for the instance `I` over schema `Σ`: `Ins ⊆ Facts(Dom) \ I` and
`Del ⊆ I`. -/
def Update.IsUpdateFor (sch : Schema) (I : Finset Fact) (U : Update) : Prop :=
  (∀ f ∈ U.ins, FactWellFormed sch f ∧ f ∉ I) ∧ U.del ⊆ I

/-- The updated instance `I_U = (I ∪ Ins) \ Del`. -/
def Update.apply (I : Finset Fact) (U : Update) : Finset Fact :=
  (I ∪ U.ins) \ U.del

/-- `U` is a repair with respect to `⟨Q, I, a⟩`: an update for `I` with `a ∈ Q(I_U)`. -/
def Update.IsRepair (sch : Schema) (Q : Program) (I : Finset Fact) (a : List ℕ)
    (U : Update) : Prop :=
  U.IsUpdateFor sch I ∧ InAnswer Q (↑(U.apply I) : Set Fact) a

/-! ### The decision problem (Definition 3.2, item 1) -/

/-- Yes-instances of `MA^L_dec` over schema `Σ`: the input is well formed (`Q ∈ L` over `Σ`,
`I` is an instance over `Σ`, `len(a) = arity(Q)`) and a repair w.r.t. `⟨Q, I, a⟩` exists. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  x.query.WellFormed p.lang p.schema ∧
  (∀ f ∈ x.inst, FactWellFormed p.schema f) ∧
  x.tuple.length = x.query.ans.arity ∧
  ∃ U : Update, U.IsRepair p.schema x.query x.inst.toFinset x.tuple

/-! ### Size -/

/-- Length of the binary representation of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list given the size of its elements (one unit for the list delimiters). -/
def listSize {α : Type} (f : α → ℕ) (l : List α) : ℕ := 1 + (l.map f).sum

def Term.size : Term → ℕ
  | .var x => 1 + numSize x
  | .const c => 1 + numSize c

def IdbSym.size (S : IdbSym) : ℕ := numSize S.name + numSize S.arity

def Literal.size : Literal → ℕ
  | .edb R ts => 1 + numSize R + listSize Term.size ts
  | .idb S ts => 1 + S.size + listSize Term.size ts
  | .eq s t => 1 + s.size + t.size
  | .negEdb R ts => 1 + numSize R + listSize Term.size ts
  | .neq s t => 1 + s.size + t.size

def Rule.size (r : Rule) : ℕ :=
  r.headSym.size + listSize numSize r.headVars + listSize Literal.size r.body

def Program.size (P : Program) : ℕ :=
  listSize Rule.size P.rules + P.ans.size

def factSize (f : Fact) : ℕ := numSize f.1 + listSize numSize f.2

/-- Size of the input `⟨Q, I, a⟩`: total length of its encoding, each number in binary. -/
def size (x : Instance) : ℕ :=
  x.query.size + listSize factSize x.inst + listSize numSize x.tuple

end Problem
