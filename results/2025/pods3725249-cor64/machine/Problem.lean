import Mathlib

/-!
# The problems `SVC^w_ACQ` (weighted sums of minimal supports for acyclic CQs)

For a fixed weight function `w`, the problem `SVC^w_ACQ` takes as input an acyclic Boolean
conjunctive query `q`, a partitioned database `D = Dn ⊎ Dx` and an endogenous fact `α ∈ Dn`,
and asks for the value

  `Sh_{ξ^w_{q,D}}(α) = φ^w_{q,D}(α) = ∑_{M ∈ MS_q(D), α ∈ M} w(|M|, |D|)`   if `Dx ⊭ q`,
  and `0` otherwise

(Equation (5) and Proposition 13 of the full version). The value is a rational number; `count`
returns the natural number `ratCode` of this value (a bijective encoding of `ℚ` into the positive
natural numbers), and `0` on inputs that are not well-formed.
-/

namespace Problem

/-! ## Weight functions -/

/-- A weight function `w : ℕ × ℕ → ℚ` (in curried form): `w k n` is the weight given to a
minimal support of size `k` in a database of size `n`. -/
def Param : Type := ℕ → ℕ → ℚ

/-! ## Syntax: terms, atoms, facts, queries -/

/-- A term: a variable or a constant. Variables and constants are both named by natural
numbers; the two kinds are kept disjoint by the constructor. -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq

/-- A relational atom `R(t₁, …, tₖ)`: a relation name (a natural number) and a tuple of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- A fact `R(c₁, …, cₖ)`: a relation name and a tuple of constants. -/
structure Fact where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A Boolean conjunctive query `∃ x̄ (α₁ ∧ … ∧ αₘ)`, given by the list of its atoms; all its
variables are existentially quantified. -/
abbrev CQ : Type := List Atom

namespace CQ

/-- `atoms(q)`, the set of atoms of the query. -/
def atoms (q : CQ) : Finset Atom := q.toFinset

end CQ

/-- `vars(α)`, the set of variables of an atom. -/
def Atom.vars (a : Atom) : Finset ℕ :=
  (a.args.filterMap fun t => match t with
    | Term.var x => some x
    | Term.const _ => none).toFinset

/-- `vars(q)`, the set of variables of a query. -/
def CQ.vars (q : CQ) : Finset ℕ := q.atoms.biUnion Atom.vars

/-- `const(S)`, the set of constants occurring in a set of facts. -/
def consts (S : Finset Fact) : Finset ℕ := S.biUnion fun f => f.args.toFinset

/-- The image `R(h(t))` of an atom `R(t)` under a map `h` from variables to constants,
extended by the identity on constants. -/
def Atom.ground (h : ℕ → ℕ) (a : Atom) : Fact :=
  ⟨a.rel, a.args.map fun t => match t with
    | Term.var x => h x
    | Term.const c => c⟩

/-! ## Semantics -/

/-- `S ⊨ q`: there is a homomorphism from `q` to the set of facts `S`, i.e. a map `h` from terms
to constants which is the identity on constants (here: a map on the variables, extended by the
identity on constants) such that `R(h(t)) ∈ S` for every atom `R(t)` of `q`. -/
def Sat (S : Finset Fact) (q : CQ) : Prop :=
  ∃ h : ℕ → ℕ, ∀ a ∈ q.atoms, a.ground h ∈ S

/-- Extension to all variables of a map from the variables of `q` to the constants of `S`
(used only to decide `Sat`). -/
def extendAssignment (S : Finset Fact) (q : CQ) (f : q.vars → consts S) : ℕ → ℕ :=
  fun x => if hx : x ∈ q.vars then (f ⟨x, hx⟩).1 else 0

theorem sat_iff_finite (S : Finset Fact) (q : CQ) :
    Sat S q ↔ ∃ f : q.vars → consts S, ∀ a ∈ q.atoms, a.ground (extendAssignment S q f) ∈ S := by
  constructor
  · rintro ⟨h, hh⟩
    have key : ∀ x ∈ q.vars, h x ∈ consts S := by
      intro x hx
      simp only [CQ.vars, Finset.mem_biUnion] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [Atom.vars, List.mem_toFinset, List.mem_filterMap] at hxa
      obtain ⟨t, ht, htx⟩ := hxa
      cases t with
      | var y =>
        simp only [Option.some.injEq] at htx
        subst htx
        simp only [consts, Finset.mem_biUnion, List.mem_toFinset]
        refine ⟨a.ground h, hh a ha, ?_⟩
        simp only [Atom.ground, List.mem_map]
        exact ⟨Term.var y, ht, rfl⟩
      | const c => simp at htx
    refine ⟨fun x => ⟨h x.1, key x.1 x.2⟩, ?_⟩
    intro a ha
    have : a.ground (extendAssignment S q fun x => ⟨h x.1, key x.1 x.2⟩) = a.ground h := by
      simp only [Atom.ground, Fact.mk.injEq, true_and]
      apply List.map_congr_left
      intro t ht
      cases t with
      | var y =>
        have hy : y ∈ q.vars := by
          simp only [CQ.vars, Finset.mem_biUnion]
          refine ⟨a, ha, ?_⟩
          simp only [Atom.vars, List.mem_toFinset, List.mem_filterMap]
          exact ⟨Term.var y, ht, rfl⟩
        simp [extendAssignment, hy]
      | const c => rfl
    rw [this]
    exact hh a ha
  · rintro ⟨f, hf⟩
    exact ⟨_, hf⟩

instance (S : Finset Fact) (q : CQ) : Decidable (Sat S q) :=
  decidable_of_iff _ (sat_iff_finite S q).symm

/-- `M` is a minimal support for `q`: `M ⊨ q` and no proper subset of `M` satisfies `q`. -/
def IsMinimalSupport (q : CQ) (M : Finset Fact) : Prop :=
  Sat M q ∧ ∀ M' ⊂ M, ¬ Sat M' q

instance (q : CQ) (M : Finset Fact) : Decidable (IsMinimalSupport q M) :=
  @instDecidableAnd _ _ _
    (Finset.decidableForallOfDecidableSSubsets' fun _ _ => inferInstance)

/-- `MS_q(D)`: the set of minimal supports for `q` that are subsets of `D`. -/
def minimalSupports (q : CQ) (D : Finset Fact) : Finset (Finset Fact) :=
  D.powerset.filter (IsMinimalSupport q)

/-! ## Acyclic conjunctive queries -/

/-- The type of the atoms of `q`, used as the vertex type of join trees. -/
abbrev AtomVertex (q : CQ) : Type := {a : Atom // a ∈ q.atoms}

/-- `T` is a join tree for `q`: `T` is a tree whose vertices are the atoms of `q`, and for all
vertices `α, α', β`, if `β` lies on the (unique) simple path between `α` and `α'` in `T`, then
`vars(α) ∩ vars(α') ⊆ vars(β)`. -/
def IsJoinTree (q : CQ) (T : SimpleGraph (AtomVertex q)) : Prop :=
  T.IsTree ∧
    ∀ (α α' β : AtomVertex q) (p : T.Walk α α'), p.IsPath → β ∈ p.support →
      α.1.vars ∩ α'.1.vars ⊆ β.1.vars

/-- An acyclic CQ (ACQ): a CQ admitting a join tree. -/
def IsAcyclic (q : CQ) : Prop :=
  ∃ T : SimpleGraph (AtomVertex q), IsJoinTree q T

section Decidability

variable {V : Type} [Fintype V]

/-- Adjacency of a graph given by a symmetric irreflexive Boolean matrix is decidable. -/
instance mk'DecidableAdj
    (x : {adj : V → V → Bool // (∀ u v, adj u v = adj v u) ∧ (∀ u, ¬ adj u u)}) :
    DecidableRel (SimpleGraph.mk' x).Adj :=
  fun u v => decidable_of_iff (x.1 u v = true) (by simp)

theorem isTree_iff_finite (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

end Decidability

theorem isJoinTree_iff_finite (q : CQ) (T : SimpleGraph (AtomVertex q)) [DecidableRel T.Adj] :
    IsJoinTree q T ↔
      ((T.Connected ∧ T.edgeFinset.card + 1 = Fintype.card (AtomVertex q)) ∧
        ∀ (α α' β : AtomVertex q) (p : T.Path α α'), β ∈ p.1.support →
          α.1.vars ∩ α'.1.vars ⊆ β.1.vars) := by
  unfold IsJoinTree
  rw [isTree_iff_finite]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun α α' β p hβ => h2 α α' β p.1 p.2 hβ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun α α' β p hp hβ => h2 α α' β ⟨p, hp⟩ hβ⟩

theorem isAcyclic_iff_finite (q : CQ) :
    IsAcyclic q ↔
      ∃ x : {adj : AtomVertex q → AtomVertex q → Bool //
          (∀ u v, adj u v = adj v u) ∧ (∀ u, ¬ adj u u)},
        IsJoinTree q (SimpleGraph.mk' x) := by
  constructor
  · rintro ⟨T, hT⟩
    have hmem : T ∈ (Finset.univ : Finset (SimpleGraph (AtomVertex q))) := Finset.mem_univ T
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
    exact ⟨x, hx ▸ hT⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx⟩

instance (q : CQ) : Decidable (IsAcyclic q) :=
  decidable_of_iff
    (∃ x : {adj : AtomVertex q → AtomVertex q → Bool //
          (∀ u v, adj u v = adj v u) ∧ (∀ u, ¬ adj u u)},
      ((SimpleGraph.mk' x).Connected ∧
          (SimpleGraph.mk' x).edgeFinset.card + 1 = Fintype.card (AtomVertex q)) ∧
        ∀ (α α' β : AtomVertex q) (p : (SimpleGraph.mk' x).Path α α'), β ∈ p.1.support →
          α.1.vars ∩ α'.1.vars ⊆ β.1.vars)
    (by
      rw [isAcyclic_iff_finite]
      exact exists_congr fun x => (isJoinTree_iff_finite q (SimpleGraph.mk' x)).symm)

/-! ## Instances -/

/-- An instance of `SVC^w_ACQ`: a Boolean conjunctive query, the endogenous facts `Dn`, the
exogenous facts `Dx`, and the fact `α` whose value is asked for. -/
structure Instance where
  query : CQ
  endo : List Fact
  exo : List Fact
  fact : Fact

namespace Instance

/-- The endogenous part `Dn` of the database. -/
def Dn (I : Instance) : Finset Fact := I.endo.toFinset

/-- The exogenous part `Dx` of the database. -/
def Dx (I : Instance) : Finset Fact := I.exo.toFinset

/-- The database `D = Dn ∪ Dx`. -/
def D (I : Instance) : Finset Fact := I.Dn ∪ I.Dx

/-- All pairs (relation name, number of arguments) occurring in the query and the database. -/
def signature (I : Instance) : List (ℕ × ℕ) :=
  I.query.map (fun a => (a.rel, a.args.length)) ++
    (I.endo ++ I.exo ++ [I.fact]).map (fun f => (f.rel, f.args.length))

/-- Well-formedness of an instance:
* the query and the facts are over a common schema: each relation name is used with a single
  arity, and this arity is positive;
* `Dn` and `Dx` are disjoint (they partition `D`);
* `α ∈ Dn`;
* the query is an acyclic CQ. -/
def WellFormed (I : Instance) : Prop :=
  (∀ p ∈ I.signature, ∀ p' ∈ I.signature, p.1 = p'.1 → p.2 = p'.2) ∧
  (∀ p ∈ I.signature, 0 < p.2) ∧
  Disjoint I.Dn I.Dx ∧
  I.fact ∈ I.Dn ∧
  IsAcyclic I.query

instance (I : Instance) : Decidable I.WellFormed := by
  unfold WellFormed; infer_instance

/-- The WSMS value `φ^w_{q,D}(α) = Sh_{ξ^w_{q,D}}(α)`:
`∑_{M ∈ MS_q(D), α ∈ M} w(|M|, |D|)` if `Dx ⊭ q`, and `0` otherwise. -/
def value (w : Param) (I : Instance) : ℚ :=
  if Sat I.Dx I.query then 0
  else ∑ M ∈ (minimalSupports I.query I.D).filter (fun M => I.fact ∈ M), w M.card I.D.card

end Instance

/-! ## Encoding of the rational value as a natural number -/

/-- Bijection `ℤ → ℕ`: `z ↦ 2z` for `z ≥ 0` and `z ↦ 2|z| - 1` for `z < 0`. -/
def intCode (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1

/-- Injective encoding of a rational number `x = num/den` (in lowest terms, `den > 0`) as the
natural number `pair(intCode(num), den)` (Cantor-style pairing `Nat.pair`). Its values are
positive. -/
def ratCode (x : ℚ) : ℕ := Nat.pair (intCode x.num) x.den

/-! ## Size and count -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a term: a tag bit plus the binary length of its name. -/
def Term.size : Term → ℕ
  | Term.var x => 1 + bitLength x
  | Term.const c => 1 + bitLength c

/-- Size of an atom. -/
def Atom.size (a : Atom) : ℕ := 1 + bitLength a.rel + (a.args.map Term.size).sum

/-- Size of a fact. -/
def Fact.size (f : Fact) : ℕ := 1 + bitLength f.rel + (f.args.map bitLength).sum

/-- Size of an instance: total size of the query atoms, of the endogenous and exogenous facts,
and of the distinguished fact. -/
def size (I : Instance) : ℕ :=
  (I.query.map Atom.size).sum + (I.endo.map Fact.size).sum + (I.exo.map Fact.size).sum +
    I.fact.size

/-- `count w I`: the code `ratCode` of the value `Sh_{ξ^w_{q,D}}(α)` of `SVC^w_ACQ` on `I`,
or `0` if `I` is not well-formed. -/
def count (w : Param) (I : Instance) : ℕ :=
  if I.WellFormed then ratCode (I.value w) else 0

/-! ## Counting minimal supports

Added by the experimenters on 2026-11-20, for the hypothesis that the weight function is
reversible (see Problem.NOTES.md); nothing above is changed. -/

/-- An input of `eval-#ms_ACQ`: a Boolean conjunctive query and a database. -/
structure MSInstance where
  query : CQ
  db : List Fact

/-- Size of an input of `eval-#ms_ACQ`: total size of the query atoms and of the facts. -/
def msSize (J : MSInstance) : ℕ :=
  (J.query.map Atom.size).sum + (J.db.map Fact.size).sum

/-- All pairs (relation name, number of arguments) occurring in the query and the database. -/
def MSInstance.signature (J : MSInstance) : List (ℕ × ℕ) :=
  J.query.map (fun a => (a.rel, a.args.length)) ++ J.db.map (fun f => (f.rel, f.args.length))

/-- Well-formedness, as for `Instance.WellFormed`: a common schema with positive arities, and
an acyclic query. -/
def MSInstance.WellFormed (J : MSInstance) : Prop :=
  (∀ p ∈ J.signature, ∀ p' ∈ J.signature, p.1 = p'.1 → p.2 = p'.2) ∧
  (∀ p ∈ J.signature, 0 < p.2) ∧
  IsAcyclic J.query

instance (J : MSInstance) : Decidable J.WellFormed := by
  unfold MSInstance.WellFormed; infer_instance

/-- `#ms_q(D)`: the number of minimal supports for the query that are subsets of the database,
and `0` on an input that is not well-formed. It does not depend on the weight function, which is
an argument only so that the problem is indexed like `count`. -/
def msCount (_w : Param) (J : MSInstance) : ℕ :=
  if J.WellFormed then (minimalSupports J.query J.db.toFinset).card else 0

end Problem
