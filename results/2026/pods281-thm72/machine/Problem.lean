import Mathlib

/-!
# The problems `CQNext[Σ, V]` for `V ∈ {V_elem, V^w_elem, V_{Q,D}}`, restricted to ACQs and `S = ∅`

Formalization of the decision problems of Theorem 7.2 of the paper on volume-based diversity
of answers to conjunctive queries.

* Data values (the set `D` of the paper) are natural numbers.
* Relation names are natural numbers; a schema is a set of relation names with an arity map.
* Query variables are natural numbers.
-/

namespace Problem

/-! ## Schemas, databases, conjunctive queries -/

/-- A relational schema `Σ = (R, arity)`: the set `R` of relation names (encoded as natural
numbers) and the arity of every relation name. -/
structure Schema where
  rels : Set ℕ
  arity : ℕ → ℕ

/-- A tuple `R(a₁, …, a_k)` of a database: relation name `rel` and data values `vals`. -/
structure Fact where
  rel : ℕ
  vals : List ℕ
  deriving DecidableEq

/-- An atom `R(x̄)` of a CQ: relation name `rel` and a sequence of variables `vars`. -/
structure Atom where
  rel : ℕ
  vars : List ℕ
  deriving DecidableEq

/-- A conjunctive query `Q(x̄) ← R₁(x̄₁), …, R_m(x̄_m)`: the head sequence `x̄` and the body
atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A database (a finite set of tuples), given as a list of tuples. -/
abbrev Database := List Fact

/-- `D` is a database over `Σ`: every tuple uses a relation name of `Σ` with the right arity. -/
def DatabaseOver (σ : Schema) (D : Database) : Prop :=
  ∀ f ∈ D, f.rel ∈ σ.rels ∧ f.vals.length = σ.arity f.rel

/-- The set `X` of variables of a CQ (those occurring in its body). -/
def CQ.vars (q : CQ) : Finset ℕ :=
  ((q.body.map Atom.vars).flatten).toFinset

/-- `Q` is a CQ over `Σ`: every atom uses a relation name of `Σ` with the right arity, and
every head variable occurs in the body. -/
def CQOver (σ : Schema) (q : CQ) : Prop :=
  (∀ a ∈ q.body, a.rel ∈ σ.rels ∧ a.vars.length = σ.arity a.rel) ∧
  (∀ x ∈ q.head, x ∈ q.vars)

/-- `h : X → D` is a homomorphism from `Q` to `D`: `Rᵢ(h(x̄ᵢ)) ∈ D` for every atom. -/
def IsHom (q : CQ) (D : Database) (h : ℕ → ℕ) : Prop :=
  ∀ a ∈ q.body, (⟨a.rel, a.vars.map h⟩ : Fact) ∈ D

/-- The answers `⟦Q⟧(D) = {Q(h(x̄)) | h a homomorphism from Q to D}`; an answer `Q(ā)` is
represented by its sequence of values `ā`. -/
def answers (q : CQ) (D : Database) : Set (List ℕ) :=
  {t | ∃ h, IsHom q D h ∧ t = q.head.map h}

/-! ## Acyclic conjunctive queries (fractional hypertree width 1) -/

/-- The total weights of the fractional edge covers of a set `B` of variables in the hypergraph
of `Q` (one hyperedge per body atom, consisting of its variables): non-negative weights `γᵢ`
on the atoms such that every `x ∈ B` is covered with total weight at least `1`. -/
def coverWeights (q : CQ) (B : Finset ℕ) : Set ℝ :=
  {r | ∃ γ : Fin q.body.length → ℝ, (∀ i, 0 ≤ γ i) ∧
      (∀ x ∈ B, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x ∈ (q.body.get i).vars), γ i) ∧
      r = ∑ i, γ i}

/-- `ρ*(B)`: the minimum weight of a fractional edge cover of `B`. -/
noncomputable def rhoStar (q : CQ) (B : Finset ℕ) : ℝ :=
  sInf (coverWeights q B)

/-- A tree decomposition `(T, χ)` of a CQ `Q` with variable set `X`: a tree `T` on the nodes
`Fin n` and bags `χ(v) ⊆ X`, such that (1) for every variable `x ∈ X` the nodes whose bag
contains `x` induce a connected subtree of `T`, and (2) for every atom `Rᵢ(x̄ᵢ)` some bag
contains all of `x̄ᵢ`. -/
structure TreeDecomp (q : CQ) where
  n : ℕ
  T : SimpleGraph (Fin n)
  isTree : T.IsTree
  bag : Fin n → Finset ℕ
  bag_sub : ∀ v, bag v ⊆ q.vars
  connected : ∀ x ∈ q.vars, (T.induce {v | x ∈ bag v}).Connected
  covers : ∀ a ∈ q.body, ∃ v, ∀ x ∈ a.vars, x ∈ bag v

/-- The fractional hypertree width of a tree decomposition: `max_v ρ*(χ(v))`. -/
noncomputable def TreeDecomp.width {q : CQ} (td : TreeDecomp q) : ℝ :=
  ⨆ v : Fin td.n, rhoStar q (td.bag v)

/-- `fhw(Q)`: the minimum fractional hypertree width over all tree decompositions of `Q`. -/
noncomputable def fhw (q : CQ) : ℝ :=
  sInf {w | ∃ td : TreeDecomp q, td.width = w}

/-- `Q` is an acyclic CQ (ACQ) iff `fhw(Q) = 1`. -/
def IsACQ (q : CQ) : Prop :=
  fhw q = 1

/-! ## Volume assignments and their diversity functions -/

/-- The cases of the result: the three kinds of volume assignment. -/
inductive Case
  | elem
  | elemW
  | qd
  deriving DecidableEq

/-- The volume assignments of the result:
* `elem` is `V_elem = (2^D, μ_count, β_elem)`;
* `elemW w` is `V^w_elem = (2^D, μ_w, β_elem)` for a weight function `w : D → ℝ≥0`;
* `qd` is `V_{Q,D} = (2^D, μ_count, β_{Q,D})`, which depends on the query and database of the
  input. -/
inductive VolumeAssignment
  | elem
  | elemW (w : ℕ → NNReal)
  | qd

/-- `β_elem(R(a₁, …, a_k)) = {a₁, …, a_k}`. -/
def betaElem (t : List ℕ) : Finset ℕ := t.toFinset

/-- `β_{Q,D}(Q(ā)) = {Rᵢ(h(x̄ᵢ)) | 1 ≤ i ≤ m, h a homomorphism from Q to D with h(x̄) = ā}`. -/
def betaQD (q : CQ) (D : Database) (t : List ℕ) : Set Fact :=
  {f | ∃ h, IsHom q D h ∧ q.head.map h = t ∧ ∃ a ∈ q.body, f = ⟨a.rel, a.vars.map h⟩}

/-- The volume-based diversity `δ_V(S) = μ(⋃_{a ∈ S} β(a))` of a finite set `S` of answers of
`Q` over `D`. All balls are finite, so the measures below are finite. -/
noncomputable def delta : VolumeAssignment → CQ → Database → Finset (List ℕ) → ℝ
  | .elem, _, _, S => ((S.biUnion betaElem).card : ℝ)
  | .elemW w, _, _, S => ∑ a ∈ S.biUnion betaElem, (w a : ℝ)
  | .qd, q, D, S => ((⋃ t ∈ S, betaQD q D t).ncard : ℝ)

/-! ## The problems -/

/-- The fixed part: the schema `Σ` and the volume assignment `V`. -/
structure Param where
  schema : Schema
  vol : VolumeAssignment

/-- The kind of volume assignment of a fixed part. -/
def caseOf (p : Param) : Case :=
  match p.vol with
  | .elem => .elem
  | .elemW _ => .elemW
  | .qd => .qd

/-- An input `(D, Q, S)` of `CQNext[Σ, V]` together with the threshold `th` of the decision
version. -/
structure Instance where
  db : List Fact
  query : CQ
  S : List (List ℕ)
  threshold : ℚ

/-- Binary length of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := max 1 n.size

/-- Size of a list of numbers: one unit for the list plus the bit lengths of its entries. -/
def listSize (l : List ℕ) : ℕ := 1 + (l.map bits).sum

/-- Size of an instance: total bit length of all numbers occurring in the database, the query,
the set `S` and the threshold, plus one unit per tuple, atom and list. -/
def size (I : Instance) : ℕ :=
  (I.db.map (fun f => 1 + bits f.rel + listSize f.vals)).sum +
  listSize I.query.head +
  (I.query.body.map (fun a => 1 + bits a.rel + listSize a.vars)).sum +
  (I.S.map listSize).sum +
  bits I.threshold.num.natAbs + bits I.threshold.den + 1

/-- Yes-instances of the decision version of `CQNext[Σ, V]` restricted to ACQs and `S = ∅`:
`D` is a database over `Σ`, `Q` is an ACQ over `Σ`, `S ⊆ ⟦Q⟧(D)` with `S = ∅`, and some
answer `t ∈ ⟦Q⟧(D)` satisfies `δ_V(S ∪ {t}) ≥ th`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  DatabaseOver p.schema I.db ∧
  CQOver p.schema I.query ∧
  IsACQ I.query ∧
  (∀ s ∈ I.S, s ∈ answers I.query I.db) ∧
  I.S = [] ∧
  ∃ t ∈ answers I.query I.db,
    (I.threshold : ℝ) ≤ delta p.vol I.query I.db (I.S.toFinset ∪ {t})

end Problem
