import Mathlib

/-!
# The problem `SVC_q^R` (Bienvenu, Figueira, Lafourcade, "Shapley Revisited", Proposition 7.3)

For a fixed Boolean conjunctive query `q`, the problem `SVC_q^R` takes as input a partitioned
database `D = Dn ⊎ Dx` and an endogenous fact `α ∈ Dn`, and asks for the Shapley value
`Sh(Dn, ξ^R_{q,Dx}, α)`, where `ξ^R_{q,Dx}(S)` is the size of the smallest `Γ ⊆ S` such that
`(S \ Γ) ∪ Dx ⊭ q`.

The Shapley value is the rational number `N / |Dn|!`, where `N` is the natural number
`count p I` defined below.
-/

namespace Problem

/-! ## Syntax: terms, atoms, facts, conjunctive queries -/

/-- A term of a query: a variable or a constant. Variables and constants are both encoded by
natural numbers, in two disjoint namespaces. -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq, Repr

/-- The variable named by a term, if it is a variable. -/
def Term.varName : Term → Option ℕ
  | .var x => some x
  | .const _ => none

/-- A relational atom `R(t₁, …, t_k)` of a query. The relation symbol is a natural number; its
arity is the length of the argument list. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A fact `R(c₁, …, c_k)`: an atom whose arguments are all constants (natural numbers). -/
structure Fact where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A Boolean conjunctive query `∃ x̄ (A₁ ∧ … ∧ A_m)`, given by its list of atoms; all its
variables are existentially quantified. -/
structure CQ where
  atoms : List Atom
  deriving DecidableEq, Repr

/-- The set `vars(q)` of variables occurring in the query. -/
def CQ.vars (q : CQ) : Finset ℕ :=
  ((q.atoms.flatMap Atom.args).filterMap Term.varName).toFinset

/-- The set `const(D)` of constants occurring in a set of facts. -/
def consts (D : Finset Fact) : Finset ℕ :=
  D.biUnion fun f => f.args.toFinset

/-- The image of a term under a mapping `h` of variables to constants (constants are fixed). -/
def Term.apply (h : ℕ → ℕ) : Term → ℕ
  | .var x => h x
  | .const c => c

/-- The image `R(h(t̄))` of an atom under a mapping `h` of variables to constants. -/
def Atom.apply (h : ℕ → ℕ) (a : Atom) : Fact :=
  ⟨a.rel, a.args.map (Term.apply h)⟩

/-- Extension to all of `ℕ` (by `0`, a value that is never used) of a mapping defined on the
variables of `q`. -/
def extend (q : CQ) (h : (x : ℕ) → x ∈ q.vars → ℕ) : ℕ → ℕ :=
  fun x => if hx : x ∈ q.vars then h x hx else 0

/-- Semantics of a CQ: `D ⊨ q` iff there is a homomorphism from `q` to `D`, i.e. a mapping `h`
from the terms of `q` to the terms of `D`, the identity on constants, such that every atom
`R(t̄)` of `q` is sent to a fact `R(h(t̄))` of `D`. The mapping is given by its restriction to
the variables of `q`, each sent to a constant of `D`. -/
def Models (D : Finset Fact) (q : CQ) : Prop :=
  ∃ h ∈ q.vars.pi (fun _ => consts D), ∀ a ∈ q.atoms, Atom.apply (extend q h) a ∈ D

instance (D : Finset Fact) (q : CQ) : Decidable (Models D q) := by
  unfold Models; infer_instance

/-! ## The wealth function `ξ^R` and the Shapley value -/

/-- The wealth function `ξ^R_{q,Dx}` (analogue of the inconsistency measure `I_R`):
`ξ^R_{q,Dx}(S)` is the size of the smallest `Γ ⊆ S` such that `(S \ Γ) ∪ Dx ⊭ q`.
(When `Dx ⊭ q`, `Γ = S` is always such a set, so the minimum exists; the default value `0` is
used only when `Dx ⊨ q`, a case excluded from the inputs of the problem, see `count`.) -/
def xiR (q : CQ) (Dx S : Finset Fact) : ℕ :=
  WithTop.untopD 0
    ((S.powerset.filter fun Γ => ¬ Models ((S \ Γ) ∪ Dx) q).image Finset.card).min

/-! ## The problem -/

/-- The cases for which the result is claimed: a single case (the claim on `q`). -/
inductive Case where
  | single
  deriving DecidableEq, Repr

/-- The fixed part of the input: the (Boolean) conjunctive query `q`, together with the case. -/
structure Param where
  case : Case
  query : CQ
  deriving DecidableEq, Repr

/-- The case of a value of the fixed part. -/
def caseOf (p : Param) : Case := p.case

/-- The measured part of the input: a partitioned database, given by its endogenous facts `Dn`
and its exogenous facts `Dx`, together with a fact `α` (meant to be endogenous). -/
structure Instance where
  endo : Finset Fact
  exo : Finset Fact
  alpha : Fact

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.digits 2 n).length

/-- Size of a fact: one unit, plus the binary length of its relation symbol and of each of its
constants. -/
def Fact.size (f : Fact) : ℕ := 1 + bitLength f.rel + (f.args.map bitLength).sum

/-- Size of an instance: total size of the facts of `Dn`, of `Dx`, and of `α`. -/
def size (I : Instance) : ℕ :=
  (I.endo.sum Fact.size) + (I.exo.sum Fact.size) + I.alpha.size

/-- The well-formedness conditions on an input: `Dn` and `Dx` are disjoint (they partition the
database), `α ∈ Dn`, and `Dx ⊭ q` (so that `ξ^R_{q,Dx}` is a wealth function, i.e. is defined
everywhere and vanishes on `∅`). -/
def Valid (q : CQ) (I : Instance) : Prop :=
  Disjoint I.endo I.exo ∧ I.alpha ∈ I.endo ∧ ¬ Models I.exo q

instance (q : CQ) (I : Instance) : Decidable (Valid q I) := by
  unfold Valid; infer_instance

/-- `|Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)`, written with the subset form of the Shapley value:
`Σ_{B ⊆ Dn \ {α}} |B|! (|Dn| - |B| - 1)! (ξ^R_{q,Dx}(B ∪ {α}) - ξ^R_{q,Dx}(B))`.
Each marginal contribution `ξ^R(B ∪ {α}) - ξ^R(B)` is `0` or `1`, so this integer is a natural
number and `Int.toNat` does not change it. -/
def scaledShapley (q : CQ) (I : Instance) : ℕ :=
  Int.toNat <| ∑ B ∈ (I.endo.erase I.alpha).powerset,
    ((B.card.factorial * (I.endo.card - B.card - 1).factorial : ℕ) : ℤ) *
      ((xiR q I.exo (insert I.alpha B) : ℤ) - (xiR q I.exo B : ℤ))

/-- The number asked for: `|Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)` on a well-formed input, and `0` on an
input violating the conditions of `Valid`. The Shapley value is `count p I / |Dn|!`. -/
def count (p : Param) (I : Instance) : ℕ :=
  if Valid p.query I then scaledShapley p.query I else 0

end Problem
