import Mathlib

/-!
# The problems APPROX(q, Σ, ε) of Corollary 5.2 (first item)

Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated Data*
(PODS 2025), Section 5.

For a closed self-join-free conjunctive query `q` whose atoms carry their key constraints
(one key constraint per relation of `q`), a constant `ε ≥ 1`, and the bag semiring
`N = (ℕ, +, ·, 0, 1)`, APPROX(q, Σ, ε) is the function problem

* INPUT: an `N`-database `𝔇`;
* OUTPUT: the value `q(𝔇')` of `q` on some repair `𝔇'` of `𝔇` such that
  `q(𝔇') / opt ≤ ε`, where `opt = mCA_N(q, Σ, 𝔇) + 1`.

Since several outputs are admissible, the fixed part of the input contains, together with
`q`, `Σ` and `ε`, a function `solver` that returns an admissible output on every database,
and the decision problem asks whether `solver` returns `0` on the input database.
-/

namespace Problem

/-! ## Queries, key constraints, attack graphs -/

/-- A relational atom `R(x̄; ȳ)` of a conjunctive query: the relation symbol `R`, the list
`x̄` of variables at the key positions (the leftmost positions of `R`) and the list `ȳ` of
variables at the non-key positions. Relation symbols and variables are natural numbers.
The key constraint of `R` is part of the atom: the first `x̄.length` attributes of `R`
form a key of `R`. -/
structure Atom where
  rel : ℕ
  key : List ℕ
  nonkey : List ℕ

/-- The variables of an atom, in the order of the positions of the relation. -/
def Atom.vars (a : Atom) : List ℕ := a.key ++ a.nonkey

/-- The arity of the relation symbol of an atom. -/
def Atom.arity (a : Atom) : ℕ := a.key.length + a.nonkey.length

/-- A closed conjunctive query `∃ȳ (R₁(z̄₁) ∧ … ∧ Rₙ(z̄ₙ))`, given by its list of atoms;
every variable occurring in an atom is existentially quantified. Each atom carries the key
constraint of its relation symbol, so a query together with its set `Σ` of key constraints,
one for each relation of the query, is a list of atoms. -/
abbrev Query := List Atom

/-- The atom at position `i` of the query. -/
def Query.atom (q : Query) (i : Fin q.length) : Atom := q.get i

/-- The variables of the query (all of them are bound). -/
def Query.vars (q : Query) : List ℕ := q.flatMap Atom.vars

/-- Self-join-freeness: no relation symbol occurs more than once in the query. -/
def Query.SelfJoinFree (q : Query) : Prop := (q.map Atom.rel).Nodup

/-- Every relation symbol of the schema has a positive arity. -/
def Query.PositiveArities (q : Query) : Prop := ∀ a ∈ q, 0 < a.arity

/-- `Query.InKeyClosure q i x`: the variable `x` belongs to `(var(ȳ))⁺_{Σ(q \ R)}`, the
closure of the set of key variables of the atom `R(ȳ; z̄)` at position `i` with respect to
the set `Σ(q \ R)` of functional dependencies `key(S) → var(S)` induced by the atoms `S` of
`q` other than `R`. The closure is the least set containing `var(ȳ)` and containing
`var(S)` whenever it contains `key(S)`, for every atom `S ≠ R` of `q`. -/
inductive Query.InKeyClosure (q : Query) (i : Fin q.length) : ℕ → Prop
  | base {x : ℕ} : x ∈ (q.atom i).key → Query.InKeyClosure q i x
  | step {j : Fin q.length} {x : ℕ} :
      j ≠ i → (∀ y ∈ (q.atom j).key, Query.InKeyClosure q i y) → x ∈ (q.atom j).vars →
      Query.InKeyClosure q i x

/-- Two variables occur together in some atom of the query. -/
def Query.Cooccur (q : Query) (u v : ℕ) : Prop :=
  ∃ j : Fin q.length, u ∈ (q.atom j).vars ∧ v ∈ (q.atom j).vars

/-- Definition 4.10: the atom `R(ȳ; z̄)` at position `i` attacks the (bound) variable `x` if
there is a non-empty sequence of variables `x₁, …, xₙ` such that `x₁` is a non-key variable
of `R`, `xₙ = x`, consecutive variables occur together in some atom of `q`, and no `xₖ`
belongs to `(var(ȳ))⁺_{Σ(q \ R)}`. The sequence is `x₁ :: rest`. -/
def Query.Attacks (q : Query) (i : Fin q.length) (x : ℕ) : Prop :=
  ∃ (x₁ : ℕ) (rest : List ℕ),
    x₁ ∈ (q.atom i).nonkey ∧
    (x₁ :: rest).getLast? = some x ∧
    (x₁ :: rest).IsChain q.Cooccur ∧
    ∀ v ∈ x₁ :: rest, ¬ q.InKeyClosure i v

/-- Definition 4.11: the attack graph of `q` has the atoms of `q` (their positions) as
vertices, and an edge from an atom `R` to a different atom `R'` if `R` attacks a key
variable of `R'` (all variables of `q` are bound). -/
def Query.AttackEdge (q : Query) (i j : Fin q.length) : Prop :=
  i ≠ j ∧ ∃ x ∈ (q.atom j).key, q.Attacks i x

/-- The attack graph of `q` contains a cycle (a weak or a strong one): some atom reaches
itself by a non-empty directed path. -/
def Query.AttackGraphHasCycle (q : Query) : Prop :=
  ∃ i : Fin q.length, Relation.TransGen q.AttackEdge i i

/-! ## Bag databases, repairs, consistent answers -/

/-- An `N`-database over the bag semiring: to each relation symbol and each tuple of data
values (data values are natural numbers) it assigns an annotation in `ℕ`; the tuple is in
the support when the annotation is non-zero. -/
def NDatabase : Type := ℕ → List ℕ → ℕ

/-- `𝔇' ⊆ 𝔇`: the support of `𝔇'` is included in that of `𝔇`, and `𝔇'` and `𝔇` agree on
the support of `𝔇'`. -/
def NDatabase.Sub (D' D : NDatabase) : Prop :=
  ∀ r t, D' r t ≠ 0 → D r t = D' r t

/-- `𝔇 ⊨_N Σ`: the support of `𝔇` satisfies the key constraints of the atoms of `q`, that
is, two tuples of the support of a relation of `q` that agree on the key positions of the
relation are equal. -/
def NDatabase.SatKeys (q : Query) (D : NDatabase) : Prop :=
  ∀ a ∈ q, ∀ t t' : List ℕ, D a.rel t ≠ 0 → D a.rel t' ≠ 0 →
    t.take a.key.length = t'.take a.key.length → t = t'

/-- Definition 3.3: `𝔇'` is a repair of `𝔇` with respect to the key constraints of `q`:
`𝔇' ⊨_N Σ`, `𝔇' ⊆ 𝔇`, and there is no `𝔇''` with `𝔇' ⊂ 𝔇'' ⊆ 𝔇` and `𝔇'' ⊨_N Σ`. -/
def NDatabase.IsRepair (q : Query) (D D' : NDatabase) : Prop :=
  D'.SatKeys q ∧ D'.Sub D ∧
    ¬ ∃ D'' : NDatabase, D'.Sub D'' ∧ D' ≠ D'' ∧ D''.Sub D ∧ D''.SatKeys q

/-- The active domain: the data values occurring in the support of some relation. -/
def NDatabase.adom (D : NDatabase) : Set ℕ :=
  {c | ∃ r t, D r t ≠ 0 ∧ c ∈ t}

/-- The semiring semantics of the closed conjunctive query `q` on `𝔇` over the bag
semiring: the sum, over all assignments `β` of values of the active domain to the variables
of `q`, of the product over the atoms `R(z̄)` of `q` of `R^𝔇(β(z̄))`. An assignment is
represented by a function `ℕ → ℕ` that is `0` outside the variables of `q`. -/
noncomputable def Query.eval (q : Query) (D : NDatabase) : ℕ :=
  ∑ᶠ (β : ℕ → ℕ) (_ : (∀ x ∈ q.vars, β x ∈ D.adom) ∧ (∀ x, x ∉ q.vars → β x = 0)),
    (q.map (fun a => D a.rel (a.vars.map β))).prod

/-- Definition 3.5: the consistent answers `mCA_N(q, Σ, 𝔇)`, the minimum of `q(𝔇')` over
the repairs `𝔇'` of `𝔇`. -/
noncomputable def Query.mCA (q : Query) (D : NDatabase) : ℕ :=
  sInf {v | ∃ D', D.IsRepair q D' ∧ q.eval D' = v}

/-- The admissible outputs of APPROX(q, Σ, ε) on `𝔇`: the values `q(𝔇')` for the repairs
`𝔇'` of `𝔇` with `q(𝔇') / opt ≤ ε`, where `opt = mCA_N(q, Σ, 𝔇) + 1`. -/
def Query.ApproxOutput (q : Query) (ε : ℝ) (D : NDatabase) (v : ℕ) : Prop :=
  ∃ D', D.IsRepair q D' ∧ q.eval D' = v ∧ (v : ℝ) / ((q.mCA D : ℝ) + 1) ≤ ε

/-! ## Encoding of the input database -/

/-- An annotated fact `R(t)` with annotation `ann ∈ ℕ`. -/
structure Fact where
  rel : ℕ
  args : List ℕ
  ann : ℕ

/-- The measured input: an `N`-database written as the list of its annotated facts. -/
abbrev Instance : Type := List Fact

/-- The `N`-database denoted by a list of annotated facts: the annotation of `R(t)` is the
annotation listed for `R(t)`, and `0` if `R(t)` is not listed (in a well-formed list each
fact is listed at most once, so the sum below has at most one term). -/
def Instance.toDB (D : Instance) : NDatabase := fun r t =>
  ((List.filter (fun f : Fact => f.rel = r ∧ f.args = t) D).map Fact.ann).sum

/-- A list of annotated facts is a well-formed `N`-database over the schema of `q`: each
fact uses a relation symbol of `q` with the arity it has in `q`, no fact is listed twice,
and the active domain is non-empty (some fact has a non-zero annotation). -/
def Instance.WellFormed (q : Query) (D : Instance) : Prop :=
  (∀ f ∈ D, ∃ a ∈ q, a.rel = f.rel ∧ f.args.length = a.arity) ∧
  (List.map (fun f : Fact => (f.rel, f.args)) D).Nodup ∧
  (∃ f ∈ D, f.ann ≠ 0)

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def binLen (n : ℕ) : ℕ := max n.size 1

/-- Size of an annotated fact: binary lengths of the relation symbol, of the data values
and of the annotation, plus one for the delimiter. -/
def Fact.size (f : Fact) : ℕ :=
  1 + binLen f.rel + (f.args.map binLen).sum + binLen f.ann

/-- Size of an instance: the sum of the sizes of its facts. -/
def size (D : Instance) : ℕ := (List.map Fact.size D).sum

/-! ## The fixed part and the yes-instances -/

/-- The fixed part of APPROX(q, Σ, ε) as restricted in Corollary 5.2 (first item): a closed
self-join-free conjunctive query with one key constraint per relation (relations of positive
arity) whose attack graph contains a cycle, a constant `ε ≥ 1`, and a function `solver`
returning, on every well-formed input database, an admissible output of APPROX(q, Σ, ε). -/
structure Param where
  q : Query
  ε : ℝ
  solver : Instance → ℕ
  selfJoinFree : q.SelfJoinFree
  positiveArities : q.PositiveArities
  cyclic : q.AttackGraphHasCycle
  one_le_ε : 1 ≤ ε
  solver_admissible : ∀ D : Instance, D.WellFormed q → q.ApproxOutput ε D.toDB (solver D)

/-- Yes-instances: the input is a well-formed `N`-database over the schema of `q` on which
the fixed solver of APPROX(q, Σ, ε) returns `0`. -/
def IsYes (p : Param) (D : Instance) : Prop :=
  D.WellFormed p.q ∧ p.solver D = 0

end Problem
