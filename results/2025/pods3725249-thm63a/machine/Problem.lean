import Mathlib

/-!
# The counting problem `eval-#ms_ACQ` (constant-free queries)

Bienvenu, Figueira, Lafourcade, *Shapley Revisited: Tractable Responsibility Measures
for Query Answers* (PODS 2025), Theorem 6.3.

Given a relational schema, a Boolean acyclic conjunctive query `q` without constants and a
database `D`, the problem asks for `#ms_q(D)`, the number of minimal supports of `q`
that are subsets of `D`.

Encoding:
* relation names are natural numbers `0, 1, …, k-1`; the schema is the list of their arities;
* constants (in databases) and variables (in queries) are natural numbers;
* an atom / a fact is a pair `(R, t)` of a relation name and a tuple of terms.
-/

namespace Problem

/-- An atom `R(t)`: a relation name `R` and a tuple `t` of terms. In a query the terms are
variables, in a database (where atoms are facts) they are constants. -/
abbrev Atom : Type := ℕ × List ℕ

/-- A relational schema: relation name `i` has arity `schema[i]`. -/
abbrev Schema : Type := List ℕ

/-- A Boolean conjunctive query without constants `∃x (R₁(t₁) ∧ … ∧ Rₘ(tₘ))`, given by the
list of its atoms; all terms are variables and `x` is the set of all of them. -/
abbrev Query : Type := List Atom

/-- A database: a finite set of facts. -/
abbrev Database : Type := Finset Atom

/-- An instance of `eval-#ms_ACQ`: a schema, a constant-free query and a database. -/
structure Instance where
  schema : Schema
  query : Query
  db : Database
  deriving DecidableEq

/-! ## Well-formedness with respect to the schema -/

/-- The atom `R(t)` is an atom over the schema: `R` is a relation name of the schema and
`t` has the arity of `R`. -/
def AtomOver (σ : Schema) (a : Atom) : Prop :=
  σ[a.1]? = some a.2.length

instance (σ : Schema) (a : Atom) : Decidable (AtomOver σ a) := by
  unfold AtomOver; infer_instance

/-- The schema has only relation names of positive arity, and all atoms of the query and
all facts of the database are over the schema. -/
def WellFormed (I : Instance) : Prop :=
  (∀ n ∈ I.schema, 0 < n) ∧ (∀ a ∈ I.query, AtomOver I.schema a) ∧
    (∀ f ∈ I.db, AtomOver I.schema f)

instance (I : Instance) : Decidable (WellFormed I) := by
  unfold WellFormed; infer_instance

/-! ## Semantics: homomorphisms, supports, minimal supports -/

/-- `D ⊨ q` (for a constant-free CQ `q`): there is a homomorphism from `q` to `D`, i.e. a
mapping `h` of the variables to constants such that `R(h(t)) ∈ D` for every atom `R(t)`
of `q`. -/
def Satisfies (q : Query) (D : Database) : Prop :=
  ∃ h : ℕ → ℕ, ∀ a ∈ q, (a.1, a.2.map h) ∈ D

/-- `vars(q)`. -/
def queryVars (q : Query) : Finset ℕ := (q.flatMap Prod.snd).toFinset

/-- `const(D)`. -/
def dbConsts (D : Database) : Finset ℕ := D.biUnion fun f => f.2.toFinset

/-- Extension to all of `ℕ` of a mapping `vars(q) → const(D)` (used only to decide
`Satisfies`; its values outside `vars(q)` are irrelevant). -/
def extendMap {q : Query} {D : Database} (g : queryVars q → dbConsts D) (x : ℕ) : ℕ :=
  if hx : x ∈ queryVars q then (g ⟨x, hx⟩ : ℕ) else 0

theorem satisfies_iff_finite (q : Query) (D : Database) :
    Satisfies q D ↔
      ∃ g : queryVars q → dbConsts D, ∀ a ∈ q, (a.1, a.2.map (extendMap g)) ∈ D := by
  constructor
  · rintro ⟨h, hh⟩
    have key : ∀ x ∈ queryVars q, h x ∈ dbConsts D := by
      intro x hx
      simp only [queryVars, List.mem_toFinset, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [dbConsts, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨_, hh a ha, List.mem_map_of_mem hxa⟩
    refine ⟨fun x => ⟨h x, key x x.2⟩, fun a ha => ?_⟩
    have : a.2.map (extendMap (fun x : queryVars q => (⟨h x, key x x.2⟩ : dbConsts D)))
        = a.2.map h := by
      apply List.map_congr_left
      intro x hx
      have hxq : x ∈ queryVars q := by
        simp only [queryVars, List.mem_toFinset, List.mem_flatMap]
        exact ⟨a, ha, hx⟩
      simp [extendMap, hxq]
    rw [this]; exact hh a ha
  · rintro ⟨g, hg⟩
    exact ⟨extendMap g, hg⟩

instance (q : Query) (D : Database) : Decidable (Satisfies q D) :=
  decidable_of_iff _ (satisfies_iff_finite q D).symm

/-- `S` is a minimal support for `q`: `S ⊨ q` and `S` properly contains no other support
of `q`. -/
def IsMinimalSupport (q : Query) (S : Database) : Prop :=
  Satisfies q S ∧ ∀ S' ⊂ S, ¬ Satisfies q S'

instance (q : Query) (S : Database) : Decidable (IsMinimalSupport q S) :=
  decidable_of_iff (Satisfies q S ∧ ∀ S' ∈ S.ssubsets, ¬ Satisfies q S')
    (by simp [IsMinimalSupport, Finset.mem_ssubsets])

/-- `MS_q(D)`: the set of minimal supports for `q` that are subsets of `D`. -/
def minimalSupports (q : Query) (D : Database) : Finset Database :=
  D.powerset.filter (IsMinimalSupport q)

/-! ## Acyclic conjunctive queries -/

/-- `atoms(q)`. -/
def atoms (q : Query) : Finset Atom := q.toFinset

/-- `vars(α)` for an atom `α`. -/
def atomVars (a : Atom) : Finset ℕ := a.2.toFinset

/-- `G` is a join tree for the set of atoms `A`: `G` is a tree on the vertex set `A` such
that `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the (unique) simple path between
`α` and `α'`. -/
def IsJoinTree (A : Finset Atom) (G : SimpleGraph A) : Prop :=
  G.IsTree ∧
    ∀ (α α' β : A) (p : G.Walk α α'), p.IsPath → β ∈ p.support →
      atomVars α.1 ∩ atomVars α'.1 ⊆ atomVars β.1

/-- `q` is an acyclic CQ (ACQ): there is a tree whose vertices are `atoms(q)` with the
join-tree property. -/
def IsAcyclic (q : Query) : Prop :=
  ∃ G : SimpleGraph (atoms q), IsJoinTree (atoms q) G

/-! ### Decidability of acyclicity -/

section Decide

variable {A : Finset Atom}

theorem isJoinTree_iff_finite (G : SimpleGraph A) [DecidableRel G.Adj] :
    IsJoinTree A G ↔
      (G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card A) ∧
        ∀ (α α' β : A), ∀ n ∈ Finset.range (Fintype.card A),
          ∀ p ∈ G.finsetWalkLength n α α', p.IsPath → β ∈ p.support →
            atomVars α.1 ∩ atomVars α'.1 ⊆ atomVars β.1 := by
  unfold IsJoinTree
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  refine and_congr Iff.rfl ⟨fun h α α' β n _ p _ hp hβ => h α α' β p hp hβ, ?_⟩
  intro h α α' β p hp hβ
  exact h α α' β p.length (Finset.mem_range.2 hp.length_lt) p
    (SimpleGraph.mem_finsetWalkLength_iff.2 rfl) hp hβ

instance (G : SimpleGraph A) [DecidableRel G.Adj] : Decidable (IsJoinTree A G) :=
  decidable_of_iff _ (isJoinTree_iff_finite G).symm

/-- The simple graph on `A` with edge set `E`, with decidable adjacency. -/
def graphOfEdges (E : Finset (Sym2 A)) : SimpleGraph A :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 A))

instance (E : Finset (Sym2 A)) : DecidableRel (graphOfEdges E).Adj := fun v w =>
  decidable_of_iff (s(v, w) ∈ E ∧ v ≠ w) (by simp [graphOfEdges])

theorem exists_joinTree_iff :
    (∃ G : SimpleGraph A, IsJoinTree A G) ↔
      ∃ E : Finset (Sym2 A), IsJoinTree A (graphOfEdges E) := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.edgeFinset, ?_⟩
    have : graphOfEdges G.edgeFinset = G := by
      simp [graphOfEdges, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    rw [this]; exact hG
  · rintro ⟨E, hE⟩
    exact ⟨_, hE⟩

instance (q : Query) : Decidable (IsAcyclic q) :=
  decidable_of_iff _ exists_joinTree_iff.symm

end Decide

/-! ## Size and count -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom / fact `R(t₁, …, tₖ)`: one symbol plus the binary lengths of `R` and
of each `tᵢ`. -/
def atomSize (a : Atom) : ℕ := 1 + bitLength a.1 + (a.2.map bitLength).sum

/-- Size of an instance: the binary lengths of the arities of the schema, plus the sizes
of all atoms of the query and all facts of the database. -/
def size (I : Instance) : ℕ :=
  (I.schema.map bitLength).sum + (I.query.map atomSize).sum + I.db.sum atomSize

/-- `#ms_q(D)`: the number of minimal supports for the ACQ `q` that are subsets of `D`;
it is `0` when the instance is not well formed or the query is not acyclic. -/
def count (I : Instance) : ℕ :=
  if WellFormed I ∧ IsAcyclic I.query then (minimalSupports I.query I.db).card else 0

end Problem
