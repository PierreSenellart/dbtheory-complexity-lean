import Mathlib

/-!
# CRPQ and UCRPQ minimization over simple regular expressions

Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*
(Corollary 6.4, item 3).

The fixed part (`Param`) selects the problem: minimization for CRPQs or for
UCRPQs.  An instance consists of a finite alphabet, an input query whose
atoms are labelled by simple regular expressions (SREs), and a bound `k`.

* Minimization problem for CRPQs: given `A`, a CRPQ `γ` over `A` and `k ∈ ℕ`,
  is there a CRPQ `δ` over `A` with at most `k` atoms such that `γ ≡ δ`?
* Minimization problem for UCRPQs: given `A`, a UCRPQ `Γ` over `A` and `k ∈ ℕ`,
  is there a UCRPQ `Δ` over `A` whose every CRPQ has at most `k` atoms such
  that `Γ ≡ Δ`?
-/

namespace Problem

/-! ## Input syntax (concrete data) -/

/-- One factor of a simple regular expression, letters given as indices into
the alphabet `{0, …, n-1}`:
* `plus a` is the expression `a⁺`;
* `alt [a₁, …, aₘ]` is the expression `a₁ + ⋯ + aₘ` (with `m ≥ 1`). -/
inductive SREFactor where
  | plus (a : ℕ)
  | alt (as : List ℕ)
  deriving DecidableEq, Repr

/-- A simple regular expression: a (non-empty) concatenation of factors. -/
abbrev SRE := List SREFactor

/-- An atom `x —e→ y` of an input CRPQ: source variable, SRE label, target
variable.  Variables are natural numbers. -/
structure SREAtom where
  src : ℕ
  label : SRE
  tgt : ℕ
  deriving DecidableEq, Repr

/-- An input CRPQ over simple regular expressions: the tuple of output
variables (repetitions allowed) and the list of atoms. -/
structure SRECRPQ where
  outputs : List ℕ
  atoms : List SREAtom
  deriving DecidableEq, Repr

/-- The fixed part of the input: which of the two minimization problems is
considered. -/
inductive Param where
  /-- The minimization problem for CRPQs. -/
  | crpq
  /-- The minimization problem for UCRPQs. -/
  | ucrpq
  deriving DecidableEq, Repr

/-- The measured part of the input.
* `alphabetSize = n` gives the finite alphabet `A = {0, …, n-1}`;
* `query` is the list of disjuncts of the input query (for the CRPQ problem it
  must consist of exactly one CRPQ);
* `k` is the bound on the number of atoms. -/
structure Instance where
  alphabetSize : ℕ
  query : List SRECRPQ
  k : ℕ
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least 1). -/
def bitLen (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Size of an SRE factor: one symbol for the operator plus the letters. -/
def SREFactor.size : SREFactor → ℕ
  | .plus a => 1 + bitLen a
  | .alt as => 1 + (as.map bitLen).sum

/-- Size of an SRE. -/
def sreSize (e : SRE) : ℕ := 1 + (e.map SREFactor.size).sum

/-- Size of an atom. -/
def SREAtom.size (α : SREAtom) : ℕ := 1 + bitLen α.src + sreSize α.label + bitLen α.tgt

/-- Size of an input CRPQ. -/
def SRECRPQ.size (q : SRECRPQ) : ℕ :=
  1 + (q.outputs.map bitLen).sum + (q.atoms.map SREAtom.size).sum

/-- Size of an instance: the alphabet is written out letter by letter, every
variable, letter index and the bound `k` is written in binary. -/
def size (I : Instance) : ℕ :=
  1 + I.alphabetSize + (I.query.map SRECRPQ.size).sum + bitLen I.k

/-! ## Well-formedness of the input -/

/-- A factor is well formed over an alphabet of `n` letters: its letters are
in the alphabet, and a disjunction has at least one letter. -/
def SREFactor.WellFormed (n : ℕ) : SREFactor → Prop
  | .plus a => a < n
  | .alt as => as ≠ [] ∧ ∀ a ∈ as, a < n

/-- An SRE is well formed: a non-empty concatenation of well-formed factors. -/
def SREWellFormed (n : ℕ) (e : SRE) : Prop :=
  e ≠ [] ∧ ∀ f ∈ e, f.WellFormed n

/-- An input CRPQ is well formed over an alphabet of `n` letters. -/
def SRECRPQ.WellFormed (n : ℕ) (q : SRECRPQ) : Prop :=
  ∀ α ∈ q.atoms, SREWellFormed n α.label

/-! ## Semantics -/

/-- A (finite) graph database over the alphabet `Fin n`: nodes `Fin N` and a
set of labelled edges `u —a→ v`. -/
structure Database (n : ℕ) where
  N : ℕ
  edge : Fin N → Fin n → Fin N → Prop

/-- There is a directed path from `u` to `v` in `G` labelled by the word `w`
(the empty word labels the empty path from `u` to `u`). -/
def Database.Path {n : ℕ} (G : Database n) : Fin G.N → List (Fin n) → Fin G.N → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ u', G.edge u a u' ∧ G.Path u' w v

/-- A CRPQ over the alphabet `Fin n` whose atoms are labelled by arbitrary
languages: output variables and atoms `(x, L, y)` meaning `x —L→ y`. -/
structure CRPQ (n : ℕ) where
  outputs : List ℕ
  atoms : List (ℕ × Language (Fin n) × ℕ)

/-- A CRPQ is a CRPQ in the sense of the paper when all its languages are
regular. -/
def CRPQ.IsRegular {n : ℕ} (q : CRPQ n) : Prop :=
  ∀ α ∈ q.atoms, α.2.1.IsRegular

/-- Arity of a CRPQ: length of its tuple of output variables. -/
def CRPQ.arity {n : ℕ} (q : CRPQ n) : ℕ := q.outputs.length

/-- Number of atoms of a CRPQ. -/
def CRPQ.numAtoms {n : ℕ} (q : CRPQ n) : ℕ := q.atoms.length

/-- The tuple `t` of nodes satisfies `q` on `G`: there is a mapping `f` from
the variables of `q` to the nodes of `G` (here a partial map `ℕ → Option`,
defined on every variable of `q`) sending the output tuple onto `t` and such
that for every atom `x —L→ y` there is a path from `f x` to `f y` labelled by
a word of `L`. -/
def CRPQ.Sat {n : ℕ} (q : CRPQ n) (G : Database n) (t : List (Fin G.N)) : Prop :=
  ∃ f : ℕ → Option (Fin G.N),
    q.outputs.map f = t.map some ∧
    ∀ α ∈ q.atoms, ∃ u v, f α.1 = some u ∧ f α.2.2 = some v ∧
      ∃ w ∈ α.2.1, G.Path u w v

/-- A UCRPQ, given as a list of disjuncts. -/
abbrev UCRPQ (n : ℕ) := List (CRPQ n)

/-- All disjuncts of the UCRPQ have arity `r`. -/
def UCRPQ.HasArity {n : ℕ} (Γ : UCRPQ n) (r : ℕ) : Prop :=
  ∀ q ∈ Γ, q.arity = r

/-- Evaluation of a union: union of the evaluations of the disjuncts. -/
def UCRPQ.Sat {n : ℕ} (Γ : UCRPQ n) (G : Database n) (t : List (Fin G.N)) : Prop :=
  ∃ q ∈ Γ, q.Sat G t

/-- Equivalence of two UCRPQs: same answers on every database. -/
def UCRPQ.Equiv {n : ℕ} (Γ Δ : UCRPQ n) : Prop :=
  ∀ (G : Database n) (t : List (Fin G.N)), Γ.Sat G t ↔ Δ.Sat G t

/-- Language of an SRE factor over the alphabet `Fin n`. -/
def SREFactor.lang (n : ℕ) : SREFactor → Language (Fin n)
  | .plus a => {w | w ≠ [] ∧ ∀ c ∈ w, c.val = a}
  | .alt as => {w | ∃ c : Fin n, c.val ∈ as ∧ w = [c]}

/-- Language of an SRE: concatenation of the languages of its factors. -/
def sreLang (n : ℕ) (e : SRE) : Language (Fin n) :=
  (e.map (SREFactor.lang n)).prod

/-- The input CRPQ seen as a CRPQ over `Fin n` with its SRE languages. -/
def SRECRPQ.toCRPQ (n : ℕ) (q : SRECRPQ) : CRPQ n where
  outputs := q.outputs
  atoms := q.atoms.map fun α => (α.src, sreLang n α.label, α.tgt)

/-- The input query of an instance, as a UCRPQ over `Fin n`. -/
def Instance.ucrpq (I : Instance) : UCRPQ I.alphabetSize :=
  I.query.map (SRECRPQ.toCRPQ I.alphabetSize)

/-- The input query is a well-formed UCRPQ over simple regular expressions:
every SRE is well formed over the alphabet, and all disjuncts have arity `r`. -/
def Instance.WellFormed (I : Instance) (r : ℕ) : Prop :=
  (∀ q ∈ I.query, q.WellFormed I.alphabetSize) ∧
  ∀ q ∈ I.query, q.outputs.length = r

/-! ## Yes-instances -/

/-- Yes-instances.
* CRPQ minimization: the input is a single well-formed CRPQ `γ` over SREs and
  there is a CRPQ `δ` over the same alphabet, with regular languages, the same
  arity and at most `k` atoms, such that `γ ≡ δ`.
* UCRPQ minimization: the input is a well-formed UCRPQ `Γ` over SREs of some
  arity `r` and there is a UCRPQ `Δ` over the same alphabet, with regular
  languages and arity `r`, whose every CRPQ has at most `k` atoms, such that
  `Γ ≡ Δ`. -/
def IsYes : Param → Instance → Prop
  | .crpq, I =>
      ∃ γ : SRECRPQ, I.query = [γ] ∧ I.WellFormed γ.outputs.length ∧
        ∃ δ : CRPQ I.alphabetSize, δ.IsRegular ∧ δ.arity = γ.outputs.length ∧
          δ.numAtoms ≤ I.k ∧ UCRPQ.Equiv I.ucrpq [δ]
  | .ucrpq, I =>
      ∃ r : ℕ, I.WellFormed r ∧
        ∃ Δ : UCRPQ I.alphabetSize, Δ.HasArity r ∧ (∀ δ ∈ Δ, δ.IsRegular) ∧
          (∀ δ ∈ Δ, δ.numAtoms ≤ I.k) ∧ UCRPQ.Equiv I.ucrpq Δ

end Problem
