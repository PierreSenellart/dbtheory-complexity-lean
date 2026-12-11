import Mathlib

/-!
# APPROX(q, Σ, ε) over bag databases, as a family of decision problems

Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated Data*
(PODS 2025), Section 5, Corollary 5.2 (second item).

The fixed part consists of a closed self-join-free conjunctive query `q`, a set `Σ`
of key constraints (one for each relation of `q`), a constant `ε ≥ 1`, such that the
attack graph of `q` contains a strong cycle, together with a function `solve` that
returns an admissible output of APPROX(q, Σ, ε) on every N-database. The measured
part is an N-database (bag database). The question is whether `solve` returns `0`
on the input database.
-/

namespace Problem

/-! ## Conjunctive queries and key constraints -/

/-- A relational atom `R(z₁, …, zₙ)`: a relation symbol and a tuple of variables
(variables and relation symbols are natural numbers). -/
structure Atom where
  rel : ℕ
  args : List ℕ

/-- A closed conjunctive query `∃ y⃗ (R₁(z⃗₁) ∧ … ∧ Rₖ(z⃗ₖ))`, given by its list of atoms;
every variable occurring in an atom is existentially quantified. -/
abbrev Query := List Atom

/-- A set of key constraints with the key attributes in the leftmost positions:
`keys R` is the number of key positions of relation `R`. -/
abbrev KeySpec := ℕ → ℕ

/-- The variables of `q`, without repetition (all of them are bound in `q`). -/
def Query.vars (q : Query) : List ℕ := (q.flatMap Atom.args).dedup

/-- Self-join-freeness: no relation symbol occurs more than once in `q`. -/
def Query.SelfJoinFree (q : Query) : Prop := (q.map Atom.rel).Nodup

/-- `Σ` gives one key constraint for each relation of `q`: for an atom of arity `n`,
the key consists of the first `k` attributes with `1 ≤ k ≤ n`. -/
def KeysValid (keys : KeySpec) (q : Query) : Prop :=
  ∀ a ∈ q, 1 ≤ keys a.rel ∧ keys a.rel ≤ a.args.length

/-- The key variables `key(R) = var(y⃗)` of an atom `R(y⃗; z⃗)`. -/
def keyVars (keys : KeySpec) (a : Atom) : List ℕ := a.args.take (keys a.rel)

/-- The non-key variables `var(z⃗)` of an atom `R(y⃗; z⃗)`. -/
def nonKeyVars (keys : KeySpec) (a : Atom) : List ℕ := a.args.drop (keys a.rel)

/-- The functional dependency `key(R) → var(R)` induced by an atom. -/
def atomFD (keys : KeySpec) (a : Atom) : List ℕ × List ℕ := (keyVars keys a, a.args)

/-- The closure of a set `X` of variables with respect to a set `Λ` of functional
dependencies `(lhs, rhs)`: `x` is in the closure iff `Λ ⊨ X → x`. -/
inductive InClosure (Λ : List (List ℕ × List ℕ)) (X : List ℕ) : ℕ → Prop
  | base {x : ℕ} : x ∈ X → InClosure Λ X x
  | step {l r : List ℕ} {x : ℕ} :
      (l, r) ∈ Λ → (∀ y ∈ l, InClosure Λ X y) → x ∈ r → InClosure Λ X x

/-- `Σ(q \ F)`: the functional dependencies induced by the atoms of `q` other than the
`i`-th atom `F`. -/
def fdsWithout (keys : KeySpec) (q : Query) (i : ℕ) : List (List ℕ × List ℕ) :=
  (q.eraseIdx i).map (atomFD keys)

/-- `Σ(q)` (written `K(q)` in Koutris–Wijsen): the functional dependencies induced by all
atoms of `q`. -/
def fdsAll (keys : KeySpec) (q : Query) : List (List ℕ × List ℕ) :=
  q.map (atomFD keys)

/-- Definition 4.10: the `i`-th atom `F = R(y⃗; z⃗)` of `q` attacks the (bound) variable `x`
if there is a non-empty sequence `x₁, …, xₙ` of variables bound in `q` with
`x₁ ∈ var(z⃗)`, `xₙ = x`, consecutive variables occurring together in some atom of `q`,
and no `xᵢ` in the closure of `var(y⃗)` with respect to `Σ(q \ F)`. -/
def Attacks (keys : KeySpec) (q : Query) (i : Fin q.length) (x : ℕ) : Prop :=
  ∃ (x₁ : ℕ) (rest : List ℕ),
    x₁ ∈ nonKeyVars keys q[i] ∧
    (x₁ :: rest).getLast (List.cons_ne_nil x₁ rest) = x ∧
    (∀ (k : ℕ) (h : k + 1 < (x₁ :: rest).length),
      ∃ a ∈ q, (x₁ :: rest)[k] ∈ a.args ∧ (x₁ :: rest)[k + 1] ∈ a.args) ∧
    (∀ v ∈ x₁ :: rest,
      v ∈ q.vars ∧ ¬ InClosure (fdsWithout keys q i) (keyVars keys q[i]) v)

/-- Definition 4.11: there is an edge from the `i`-th atom to a different `j`-th atom in the
attack graph of `q` if the `i`-th atom attacks a key variable of the `j`-th atom. -/
def AttackEdge (keys : KeySpec) (q : Query) (i j : Fin q.length) : Prop :=
  i ≠ j ∧ ∃ x ∈ keyVars keys q[j], Attacks keys q i x

/-- Koutris–Wijsen: an attack `F ⇝ G` is weak if `Σ(q) ⊨ key(F) → key(G)`, and strong
otherwise. -/
def StrongAttack (keys : KeySpec) (q : Query) (i j : Fin q.length) : Prop :=
  AttackEdge keys q i j ∧
    ¬ ∀ y ∈ keyVars keys q[j], InClosure (fdsAll keys q) (keyVars keys q[i]) y

/-- The attack graph of `q` contains a strong cycle: a directed cycle containing at least
one strong attack, i.e. a strong attack `F ⇝ G` such that `F` is reachable from `G` in the
attack graph. -/
def HasStrongCycle (keys : KeySpec) (q : Query) : Prop :=
  ∃ i j : Fin q.length, StrongAttack keys q i j ∧ Relation.ReflTransGen (AttackEdge keys q) j i

/-! ## Bag databases (N-databases) -/

/-- An N-database, given as a finite list of annotated facts `(R, t, n)`, meaning
`R(t) = n`; every tuple not listed has annotation `0`. -/
structure Instance where
  facts : List (ℕ × List ℕ × ℕ)

/-- An N-database seen as the family of its N-relations: `toDB D R t = R^D(t)`. -/
abbrev BagDB := ℕ → List ℕ → ℕ

/-- The N-relations of an instance. -/
def Instance.toDB (D : Instance) : BagDB := fun R t =>
  ((D.facts.map fun f => ((f.1, f.2.1), f.2.2)).lookup (R, t)).getD 0

/-- An instance is a well-formed N-database over the schema of `q`: every fact is over a
relation symbol of `q` with the arity of its atom, no tuple of a relation is annotated twice,
and the active domain is non-empty (some fact has a non-zero annotation). -/
def Valid (q : Query) (D : Instance) : Prop :=
  (∀ f ∈ D.facts, ∃ a ∈ q, a.rel = f.1 ∧ f.2.1.length = a.args.length) ∧
  (D.facts.map fun f => (f.1, f.2.1)).Nodup ∧
  ∃ f ∈ D.facts, f.2.2 ≠ 0

/-- `D' ⊆ D`: `Supp(R^{D'}) ⊆ Supp(R^D)` and `R^{D'}(a) = R^D(a)` on the support of `R^{D'}`,
for every relation symbol `R`. -/
def SubDB (D' D : BagDB) : Prop :=
  ∀ R t, D' R t ≠ 0 → D R t ≠ 0 ∧ D' R t = D R t

/-- `D' ⊨_N Σ`: the support of `D'` satisfies the key constraint of every relation of `q`. -/
def SatisfiesKeys (keys : KeySpec) (q : Query) (D' : BagDB) : Prop :=
  ∀ a ∈ q, ∀ t t' : List ℕ, t.length = a.args.length → t'.length = a.args.length →
    D' a.rel t ≠ 0 → D' a.rel t' ≠ 0 → t.take (keys a.rel) = t'.take (keys a.rel) → t = t'

/-- Definition 3.3: `D'` is a repair of `D` with respect to `Σ`. -/
def IsRepair (keys : KeySpec) (q : Query) (D D' : BagDB) : Prop :=
  SatisfiesKeys keys q D' ∧ SubDB D' D ∧
    ¬ ∃ D'' : BagDB, SubDB D' D'' ∧ D' ≠ D'' ∧ SubDB D'' D ∧ SatisfiesKeys keys q D''

/-- The active domain of a sub-database `D'` of the instance `D`: the values occurring in a
tuple of the support of `D'`. -/
def activeDomain (D : Instance) (D' : BagDB) : Finset ℕ :=
  ((D.facts.filter fun f => D' f.1 f.2.1 ≠ 0).flatMap fun f => f.2.1).toFinset

/-- The assignment of the variables of `q` given by a tuple `a` indexed by the positions of
the variables in `q.vars`. -/
def assign (vs : List ℕ) (a : Fin vs.length → ℕ) (x : ℕ) : ℕ :=
  if h : vs.idxOf x < vs.length then a ⟨vs.idxOf x, h⟩ else 0

/-- Semantics of the closed CQ `q` on an N-database with active domain `adom`:
`q(D) = ∑_{a⃗ ∈ adom^{|y⃗|}} R₁^D(β(z⃗₁)) · … · Rₖ^D(β(z⃗ₖ))` with `β = (a⃗ / y⃗)`. -/
def evalQuery (q : Query) (adom : Finset ℕ) (D : BagDB) : ℕ :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin q.vars.length => adom),
    (q.map fun b => D b.rel (b.args.map (assign q.vars a))).prod

/-- The value `q(D')` of `q` on a sub-database `D'` of the instance `D`. -/
def valueOn (q : Query) (D : Instance) (D' : BagDB) : ℕ :=
  evalQuery q (activeDomain D D') D'

/-- Definition 3.5 over the bag semiring: `mCA_N(q, Σ, D) = min_{D' ∈ Rep(D, Σ)} q(D')`. -/
noncomputable def mCA (keys : KeySpec) (q : Query) (D : Instance) : ℕ :=
  sInf {v | ∃ D' : BagDB, IsRepair keys q D.toDB D' ∧ v = valueOn q D D'}

/-- Admissible outputs of APPROX(q, Σ, ε) on `D`: a value `q(D')` for some repair `D'` of `D`
with `q(D') / opt ≤ ε`, where `opt = mCA_N(q, Σ, D) + 1`. -/
def Admissible (keys : KeySpec) (q : Query) (ε : ℝ) (D : Instance) (v : ℕ) : Prop :=
  ∃ D' : BagDB, IsRepair keys q D.toDB D' ∧ v = valueOn q D D' ∧
    (v : ℝ) / ((mCA keys q D : ℝ) + 1) ≤ ε

/-! ## The decision problems -/

/-- The fixed part: a closed self-join-free CQ `q`, its key constraints `Σ` (one per
relation of `q`), a constant `ε ≥ 1`, the attack graph of `q` containing a strong cycle,
and a function `solve` returning an admissible output of APPROX(q, Σ, ε) on every
N-database. -/
structure Param where
  q : Query
  keys : KeySpec
  ε : ℝ
  selfJoinFree : q.SelfJoinFree
  keysValid : KeysValid keys q
  one_le_ε : 1 ≤ ε
  strongCycle : HasStrongCycle keys q
  solve : Instance → ℕ
  solve_admissible : ∀ D : Instance, Valid q D → Admissible keys q ε D (solve D)

/-- Size of an instance: the binary length of a natural number `n` is `max 1 (Nat.size n)`;
each fact `(R, t, n)` contributes one plus the lengths of `R`, of the entries of `t`, and
of `n`. -/
def numLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance (see `numLen`). -/
def size (D : Instance) : ℕ :=
  (D.facts.map fun f => 1 + numLen f.1 + (f.2.1.map numLen).sum + numLen f.2.2).sum

/-- Yes-instances: the instance is a well-formed N-database over the schema of `q`
(with non-empty active domain) and the fixed solver of APPROX(q, Σ, ε) returns `0` on it. -/
def IsYes (P : Param) (D : Instance) : Prop :=
  Valid P.q D ∧ P.solve D = 0

end Problem
