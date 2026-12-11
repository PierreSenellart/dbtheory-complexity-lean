import Mathlib

/-!
# The problems `CQEval[Σ, V, Q]` (decision variant) of Theorem 6.1

Arenas, Merkl, Pichler, Riveros, *Query Answering Under Volume-Based Diversity Functions*.

For a fixed schema `Σ`, a fixed volume assignment `V` (one of `V_elem`, `V_pos`,
`V^w_elem`, `V^w_pos`, `V_{Q,D}`), and a fixed CQ `Q` over `Σ`, the input is a database
`D` over `Σ`, a number `k ≥ 1`, and a threshold `th`; the question is whether some
`k`-subset `S` of `⟦Q⟧(D)` has `δ_V(S) ≥ th`.

Data values (the set `𝔻` of the paper) are natural numbers, and so are variables and
relation names.
-/

namespace Problem

/-! ## Schemas, databases, conjunctive queries -/

/-- A relational schema `Σ = (R, arity)`: a set of relation names (natural numbers)
and the arity of each name (values of `arity` outside `rels` are irrelevant). -/
structure Schema where
  rels : Set ℕ
  arity : ℕ → ℕ

/-- A tuple `R(a₁, …, a_k)`: a relation name together with its list of data values. -/
abbrev Tuple := ℕ × List ℕ

/-- A relational database: a finite set of tuples. -/
abbrev Database := Finset Tuple

/-- A database `D` is over `Σ` if each of its tuples `R(ā)` has `R ∈ R` and
`|ā| = arity(R)`. -/
def Database.IsOver (D : Database) (σ : Schema) : Prop :=
  ∀ t ∈ D, t.1 ∈ σ.rels ∧ t.2.length = σ.arity t.1

/-- A conjunctive query `Q(x̄) ← R₁(x̄₁), …, R_m(x̄_m)`: the head `x̄` is a list of
variables, and the body is the list of atoms `Rᵢ(x̄ᵢ)`. Variables are natural numbers. -/
structure CQ where
  head : List ℕ
  body : List (ℕ × List ℕ)

/-- `Q` is a CQ over `Σ`: every `Rᵢ` is a relation name of `Σ`, `|x̄ᵢ| = arity(Rᵢ)`,
and every variable of the head occurs in the body. -/
def CQ.IsOver (Q : CQ) (σ : Schema) : Prop :=
  (∀ a ∈ Q.body, a.1 ∈ σ.rels ∧ a.2.length = σ.arity a.1) ∧
  (∀ x ∈ Q.head, ∃ a ∈ Q.body, x ∈ a.2)

/-- A homomorphism from `Q` to `D`: a map `h` from variables to data values with
`Rᵢ(h(x̄ᵢ)) ∈ D` for every atom `Rᵢ(x̄ᵢ)` of `Q`. -/
def CQ.IsHom (Q : CQ) (D : Database) (h : ℕ → ℕ) : Prop :=
  ∀ a ∈ Q.body, (a.1, a.2.map h) ∈ D

/-- The answers `⟦Q⟧(D) = {Q(h(x̄)) | h a homomorphism from Q to D}`. An answer
`Q(ā)` is represented by its list of values `ā` (the answer relation name is fixed). -/
def CQ.answers (Q : CQ) (D : Database) : Set (List ℕ) :=
  {ā | ∃ h, Q.IsHom D h ∧ Q.head.map h = ā}

/-! ## The volume assignments of Section 3 -/

/-- The five volume assignments of Theorem 6.1, with the data that fix them:
* `elem`: `V_elem = (2^𝔻, μ_count, β_elem)` (Example 3.1);
* `pos`: `V_pos = (2^{𝔻×ℕ}, μ_count, β_pos)` (Example 3.2);
* `elemW w`: `V^w_elem = (2^𝔻, μ_w, β_elem)` for a weight function `w : 𝔻 → ℝ≥0`
  (Example 3.3);
* `posW w`: `V^w_pos = (2^{𝔻×ℕ}, μ_w, β_pos)` for a weight function `w : 𝔻 × ℕ → ℝ≥0`
  (Example 3.3);
* `provenance`: `V_{Q,D} = (2^D, μ_count, β_{Q,D})` (Example 3.4), built from the query
  of the problem and the input database. -/
inductive VolumeAssignment where
  | elem
  | pos
  | elemW (w : ℕ → NNReal)
  | posW (w : ℕ × ℕ → NNReal)
  | provenance

/-- `β_elem(R(a₁, …, a_k)) = {a₁, …, a_k}`. -/
def ballElem (ā : List ℕ) : Finset ℕ := ā.toFinset

/-- `β_pos(R(a₁, …, a_k)) = {(a₁, 1), …, (a_k, k)}` (positions are numbered from `1`). -/
def ballPos (ā : List ℕ) : Finset (ℕ × ℕ) :=
  ((List.finRange ā.length).map (fun i => (ā.get i, i.val + 1))).toFinset

/-- `β_{Q,D}(Q(ā)) = {Rᵢ(h(x̄ᵢ)) | 1 ≤ i ≤ m, h a homomorphism from Q to D with h(x̄) = ā}`,
the set of tuples of `D` that support the answer `Q(ā)`. -/
def ballProv (Q : CQ) (D : Database) (ā : List ℕ) : Set Tuple :=
  {t | ∃ h, Q.IsHom D h ∧ Q.head.map h = ā ∧ ∃ a ∈ Q.body, t = (a.1, a.2.map h)}

/-- The volume-based diversity `δ_V(S) = μ(⋃_{a ∈ S} β(a))` of a finite set `S` of answers
of `Q` over `D`. All the unions involved are finite, so the counting measure is the
cardinality and the weighted measure `μ_w` is the finite sum of the weights. -/
noncomputable def diversity (V : VolumeAssignment) (Q : CQ) (D : Database)
    (S : Finset (List ℕ)) : ℝ :=
  match V with
  | .elem => ((S.biUnion ballElem).card : ℝ)
  | .pos => ((S.biUnion ballPos).card : ℝ)
  | .elemW w => ∑ a ∈ S.biUnion ballElem, (w a : ℝ)
  | .posW w => ∑ p ∈ S.biUnion ballPos, (w p : ℝ)
  | .provenance => ((⋃ ā ∈ (S : Set (List ℕ)), ballProv Q D ā).ncard : ℝ)

/-! ## The family of problems -/

/-- The cases of Theorem 6.1: the five kinds of volume assignment. -/
inductive Case where
  | elem
  | pos
  | elemW
  | posW
  | provenance
  deriving DecidableEq

/-- The fixed part: a schema `Σ`, a volume assignment `V`, and a CQ `Q` over `Σ`. -/
structure Param where
  schema : Schema
  volume : VolumeAssignment
  query : CQ
  query_isOver : query.IsOver schema

/-- The case of a value of the fixed part: the kind of its volume assignment. -/
def caseOf (p : Param) : Case :=
  match p.volume with
  | .elem => .elem
  | .pos => .pos
  | .elemW _ => .elemW
  | .posW _ => .posW
  | .provenance => .provenance

/-- The measured part of the input: a database `D`, the number `k`, and the threshold
`th` of the decision variant. -/
structure Instance where
  db : Database
  k : ℕ
  th : ℚ

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLen (n : ℕ) : ℕ := max 1 (Nat.digits 2 n).length

/-- Size of a tuple `R(a₁, …, a_k)`: the bit lengths of `R` and of all the `aᵢ`, plus one. -/
def tupleSize (t : Tuple) : ℕ := bitLen t.1 + (t.2.map bitLen).sum + 1

/-- Size of an instance: the total size of the tuples of the database, plus the bit length
of `k`, plus the bit lengths of the numerator (with a sign bit) and denominator of `th`. -/
def size (x : Instance) : ℕ :=
  (∑ t ∈ x.db, tupleSize t) + bitLen x.k + (1 + bitLen x.th.num.natAbs) + bitLen x.th.den

/-- Yes-instances of the decision variant of `CQEval[Σ, V, Q]`: `D` is a database over `Σ`,
`k ≥ 1`, and some `S ⊆ ⟦Q⟧(D)` with `|S| = k` has `δ_V(S) ≥ th`. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  x.db.IsOver p.schema ∧ 1 ≤ x.k ∧
  ∃ S : Finset (List ℕ), (S : Set (List ℕ)) ⊆ p.query.answers x.db ∧ S.card = x.k ∧
    (x.th : ℝ) ≤ diversity p.volume p.query x.db S

end Problem
