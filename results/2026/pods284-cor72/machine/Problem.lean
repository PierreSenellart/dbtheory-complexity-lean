import Mathlib

/-!
# Shapley value of a fact for an aggregate conjunctive query `α ∘ τ^i_id ∘ Q`

Formalization of the family of problems of Corollary 7.2 of Standke and Kimelfeld,
"Tractability Frontiers of the Shapley Value for Aggregate Conjunctive Queries":
the aggregate query `A = α ∘ τ^i_id ∘ Q` is fixed, with `α ∈ {Min, Max, Avg, Qnt_q}`,
`Q` a conjunctive query without self-joins that is not all-hierarchical; the input is a
database `D = Dⁿ ∪ Dˣ` (endogenous and exogenous facts) and a fact `f ∈ Dⁿ`, and the
value is the (rational) Shapley value `Shapley(f, A)[D]`, which `count` returns encoded
as a natural number.
-/

namespace Problem

/-! ## Constants, facts, databases -/

/-- Constants of the domain `Const`. Every constant is a rational number, so that
`τ^i_id` is defined on every tuple. -/
abbrev Const := ℚ

/-- A fact `R(a₁, …, a_k)`: a relation name (a natural number) and a tuple of constants. -/
structure Fact where
  rel : ℕ
  args : List Const
  deriving DecidableEq

/-- A database schema: a list of relation schemas `R/k`, given as pairs `(R, k)`. -/
abbrev Schema := List (ℕ × ℕ)

/-- A schema is well formed when its relation names are pairwise distinct. -/
def Schema.WellFormed (S : Schema) : Prop := (S.map Prod.fst).Nodup

/-- A fact `R(a₁, …, a_k)` is a fact over `S` when `R/k ∈ S`. -/
def Fact.Over (S : Schema) (F : Fact) : Prop := (F.rel, F.args.length) ∈ S

/-! ## Conjunctive queries -/

/-- A term of an atom: a variable (named by a natural number) or a constant. -/
inductive Term where
  | var : ℕ → Term
  | const : Const → Term
  deriving DecidableEq

/-- An atom `R(z₁, …, z_k)` of a conjunctive query. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- A conjunctive query `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)`: the head `x⃗` is a sequence of
variables, the body a list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom

/-- Image of a term under an assignment `h` of constants to variables. -/
def Term.eval (h : ℕ → Const) : Term → Const
  | .var x => h x
  | .const c => c

/-- The fact `R(h(z⃗))` obtained from an atom `R(z⃗)` under an assignment `h`. -/
def Atom.ground (h : ℕ → Const) (a : Atom) : Fact :=
  ⟨a.rel, a.args.map (Term.eval h)⟩

/-- `vars(Q)`: the variables occurring in the head or in some atom of `Q`. -/
def CQ.vars (Q : CQ) : Set ℕ :=
  {x | x ∈ Q.head ∨ ∃ a ∈ Q.body, Term.var x ∈ a.args}

/-- `atoms(Q, x)`: the atoms of `Q` in which the variable `x` occurs. -/
def CQ.atomsOf (Q : CQ) (x : ℕ) : Set Atom :=
  {a | a ∈ Q.body ∧ Term.var x ∈ a.args}

/-- `Q` is hierarchical w.r.t. the set `V` of variables: for all `x, y ∈ V`,
`atoms(Q,x) ⊆ atoms(Q,y)`, or `atoms(Q,y) ⊆ atoms(Q,x)`, or they are disjoint. -/
def CQ.HierarchicalWrt (Q : CQ) (V : Set ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨
      Disjoint (Q.atomsOf x) (Q.atomsOf y)

/-- `Q` is all-hierarchical: hierarchical w.r.t. the whole set `vars(Q)`. -/
def CQ.AllHierarchical (Q : CQ) : Prop := Q.HierarchicalWrt Q.vars

/-- `Q` has no self-joins: no relation name is repeated in the body. -/
def CQ.NoSelfJoins (Q : CQ) : Prop := (Q.body.map Atom.rel).Nodup

/-- `Q` is a CQ over the schema `S`: each atom `R(z⃗)` uses a relation `R/k ∈ S`
with `z⃗` of length `k`. -/
def CQ.Over (S : Schema) (Q : CQ) : Prop :=
  ∀ a ∈ Q.body, (a.rel, a.args.length) ∈ S

/-- Every head variable occurs in some atom of the body (so that `Q(D)` is finite). -/
def CQ.Safe (Q : CQ) : Prop :=
  ∀ x ∈ Q.head, ∃ a ∈ Q.body, Term.var x ∈ a.args

/-- The variables occurring in an atom, in order of occurrence. -/
def Atom.vars (a : Atom) : List ℕ :=
  a.args.filterMap fun
    | .var x => some x
    | .const _ => none

/-- The variables occurring in the body of `Q`, without repetition. -/
def CQ.bodyVars (Q : CQ) : List ℕ := (Q.body.flatMap Atom.vars).dedup

/-- The active domain of a database: the constants occurring in its facts. -/
def adom (D : Finset Fact) : Finset Const := D.biUnion fun F => F.args.toFinset

/-- All lists of values in `A` with the same length as the given list of variables. -/
def valueLists (A : Finset Const) : List ℕ → Finset (List Const)
  | [] => {[]}
  | _ :: xs => (A ×ˢ valueLists A xs).image fun p => p.1 :: p.2

/-- The assignment mapping the `j`-th variable of `xs` to the `j`-th value of `vs`
(and every other variable to `0`). -/
def toAssignment (xs : List ℕ) (vs : List Const) (y : ℕ) : Const :=
  ((xs.zip vs).lookup y).getD 0

/-- `Hom(Q, D)`: the assignments `h` of constants to the body variables of `Q` such that
`R(h(z⃗)) ∈ D` for every atom `R(z⃗)` of `Q`. Every such `h` takes its values in the
active domain of `D`, so it suffices to range over value lists in `adom D`. -/
def CQ.homs (Q : CQ) (D : Finset Fact) : Finset (List Const) :=
  (valueLists (adom D) Q.bodyVars).filter fun vs =>
    ∀ a ∈ Q.body, a.ground (toAssignment Q.bodyVars vs) ∈ D

/-- `Q(D) = {h(x⃗) | h ∈ Hom(Q, D)}` (a set of tuples). Head variables occur in the body
(`CQ.Safe`), so `h(x⃗)` is determined by the values of `h` on the body variables. -/
def CQ.answers (Q : CQ) (D : Finset Fact) : Finset (List Const) :=
  (Q.homs D).image fun vs => Q.head.map (toAssignment Q.bodyVars vs)

/-! ## Aggregation functions -/

/-- The aggregation functions of Corollary 7.2: `Min`, `Max`, `Avg`, and `Qnt_q`. -/
inductive Agg where
  | min : Agg
  | max : Agg
  | avg : Agg
  | qnt : ℚ → Agg

/-- The quantile parameter `q` of `Qnt_q` lies in the open interval `(0, 1)`. -/
def Agg.WellFormed : Agg → Prop
  | .qnt q => 0 < q ∧ q < 1
  | _ => True

/-- Evaluation of an aggregation function on a finite bag of numbers, with value `0`
on the empty bag. For `Qnt_q`, `Qnt_q(B) = ½ (x_⌈q|B|⌉ + x_⌊q|B|+1⌋)`, where `x_i` is the
`i`-th element (1-based) of `B` sorted in increasing order. -/
def Agg.eval : Agg → Multiset ℚ → ℚ
  | .min, B => ((B.sort (· ≤ ·)).head?).getD 0
  | .max, B => ((B.sort (· ≤ ·)).getLast?).getD 0
  | .avg, B => if B.card = 0 then 0 else B.sum / (B.card : ℚ)
  | .qnt q, B =>
      if B.card = 0 then 0 else
        let xs := B.sort (· ≤ ·)
        let n : ℚ := B.card
        ((xs.getD (⌈q * n⌉₊ - 1) 0) + (xs.getD (⌊q * n + 1⌋₊ - 1) 0)) / 2

/-! ## The fixed part: the aggregate query -/

/-- The fixed part of the input: a schema `S` and an AggCQ `A = α ∘ τ^i_id ∘ Q` over `S`
with `α ∈ {Min, Max, Avg, Qnt_q}` (`q ∈ (0,1)`), where `Q` has no self-joins and is not
all-hierarchical. The index `idx` is 0-based: `τ^i_id` with `i = idx + 1`. -/
structure Param where
  schema : Schema
  query : CQ
  idx : ℕ
  agg : Agg
  schema_wf : schema.WellFormed
  query_over : query.Over schema
  query_safe : query.Safe
  idx_lt : idx < query.head.length
  agg_wf : agg.WellFormed
  noSelfJoins : query.NoSelfJoins
  notAllHierarchical : ¬ query.AllHierarchical

/-- The bag `{{τ^i_id(t⃗) | t⃗ ∈ Q(D)}}` (one occurrence per answer tuple). -/
def Param.bag (P : Param) (D : Finset Fact) : Multiset ℚ :=
  (P.query.answers D).val.map fun t => t.getD P.idx 0

/-- `A(D) = α({{τ^i_id(t⃗) | t⃗ ∈ Q(D)}})`. -/
def Param.eval (P : Param) (D : Finset Fact) : ℚ :=
  P.agg.eval (P.bag D)

/-- The Shapley value `Shapley(f, A)[D]` (Equation (1)), for the game whose players are
the endogenous facts `Dⁿ` and whose utility is `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`. -/
def Param.shapley (P : Param) (Dn Dx : Finset Fact) (f : Fact) : ℚ :=
  let ν : Finset Fact → ℚ := fun C => P.eval (C ∪ Dx) - P.eval Dx
  ∑ C ∈ (Dn.erase f).powerset,
    ((C.card.factorial * (Dn.card - C.card - 1).factorial : ℕ) : ℚ) / (Dn.card.factorial : ℚ)
      * (ν (insert f C) - ν C)

/-! ## The measured part: database and fact -/

/-- The measured part of the input: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`,
and the fact `f`. -/
structure Instance where
  endo : List Fact
  exo : List Fact
  fact : Fact

/-- Binary length of a rational number: sign bit, numerator and denominator. -/
def ratSize (v : ℚ) : ℕ := 1 + Nat.size v.num.natAbs + Nat.size v.den

/-- Size of a fact: its relation name and the binary lengths of its constants. -/
def factSize (F : Fact) : ℕ := 1 + Nat.size F.rel + (F.args.map ratSize).sum

/-- Size of an instance: total size of all listed facts. -/
def size (I : Instance) : ℕ :=
  (I.endo.map factSize).sum + (I.exo.map factSize).sum + factSize I.fact

/-- An instance is valid for `P` when all its facts are over the schema, `Dⁿ` and `Dˣ`
are disjoint, and `f ∈ Dⁿ`. -/
def Instance.Valid (P : Param) (I : Instance) : Prop :=
  (∀ F ∈ I.endo ++ I.exo ++ [I.fact], F.Over P.schema) ∧
  (∀ F ∈ I.endo, F ∉ I.exo) ∧
  I.fact ∈ I.endo

instance (P : Param) (I : Instance) : Decidable (I.Valid P) := by
  unfold Instance.Valid Fact.Over; infer_instance

/-! ## Encoding of the rational value as a natural number -/

/-- Injective encoding of an integer: `z ↦ 2z` for `z ≥ 0`, `z ↦ 2|z| - 1` for `z < 0`. -/
def encodeInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1

/-- Injective encoding of a rational `p/q` in lowest terms (`q > 0`) as
`Nat.pair (encodeInt p) q`; its value is never `0`. -/
def encodeRat (v : ℚ) : ℕ := Nat.pair (encodeInt v.num) v.den

/-- The number asked for: the encoding of `Shapley(f, A)[D]` on a valid instance,
and `0` on an invalid one. -/
def count (P : Param) (I : Instance) : ℕ :=
  if I.Valid P then encodeRat (P.shapley I.endo.toFinset I.exo.toFinset I.fact) else 0

end Problem
