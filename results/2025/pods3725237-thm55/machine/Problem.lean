import Mathlib

/-!
# The minimization problem for UCRPQ(SRE)

Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*, Theorem 5.5 and
footnote 12: the minimization problem for UCRPQs, restricted to input queries whose
languages are given by simple regular expressions (SREs).

Input: a finite alphabet `A`, a UCRPQ `Γ` over `A` all of whose languages are SREs, and
`k ∈ ℕ`.
Question: is there a UCRPQ `Δ` over `A` (with arbitrary regular languages) whose every
CRPQ has at most `k` atoms, such that `Γ ≡ Δ`?

Letters of the alphabet and variables of queries are natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A factor of a simple regular expression: either `a⁺` for a letter `a`, or
`a₁ + ⋯ + aₘ` for letters `a₁, …, aₘ`. -/
inductive SREFactor
  | plus (a : ℕ)
  | alt (as : List ℕ)
  deriving DecidableEq

/-- A simple regular expression: the concatenation of its factors. -/
abbrev SRE := List SREFactor

/-- A CRPQ whose atoms are labelled by language descriptions of type `L`: a tuple of output
variables (repetitions allowed) and a conjunction of atoms `x —ℓ→ y`, given as triples
`(x, ℓ, y)`. -/
structure CRPQ (L : Type) where
  outputs : List ℕ
  atoms : List (ℕ × L × ℕ)

/-- A UCRPQ: a finite union of CRPQs (its disjuncts), together with the common arity of the
tuples of output variables of the disjuncts. -/
structure UCRPQ (L : Type) where
  arity : ℕ
  disjuncts : List (CRPQ L)

/-! ## Languages -/

/-- The language of an SRE factor: `a⁺ = {aⁿ | n ≥ 1}` and `a₁ + ⋯ + aₘ = {a₁, …, aₘ}`. -/
def SREFactor.lang : SREFactor → Language ℕ
  | .plus a => {w | ∃ n, 1 ≤ n ∧ w = List.replicate n a}
  | .alt as => {w | ∃ a ∈ as, w = [a]}

/-- The language of an SRE: the concatenation of the languages of its factors. -/
def SRE.lang (s : SRE) : Language ℕ :=
  (s.map SREFactor.lang).prod

/-- An SRE over the alphabet `A`: at least one factor, every sum `a₁ + ⋯ + aₘ` has
`m ≥ 1`, and every letter occurring belongs to `A`. -/
def SRE.IsOver (A : Finset ℕ) (s : SRE) : Prop :=
  s ≠ [] ∧ ∀ f ∈ s, match f with
    | .plus a => a ∈ A
    | .alt as => as ≠ [] ∧ ∀ a ∈ as, a ∈ A

/-- A regular expression over the alphabet `A`: every letter occurring belongs to `A`. -/
def reIsOver (A : Finset ℕ) : RegularExpression ℕ → Prop
  | .zero => True
  | .epsilon => True
  | .char a => a ∈ A
  | .plus r s => reIsOver A r ∧ reIsOver A s
  | .comp r s => reIsOver A r ∧ reIsOver A s
  | .star r => reIsOver A r

/-! ## Semantics -/

/-- In the graph database with nodes `Fin N` and labelled edges `E`, there is a directed path
from `u` to `v` labelled by the word `w` (the empty path, from `u` to `u`, is labelled by
the empty word). -/
def PathLabel {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) : Fin N → List ℕ → Fin N → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ m, E u a m ∧ PathLabel E m w v

/-- A graph database over `A` with nodes `Fin N`: every edge label is in `A`. -/
def IsGraphOver (A : Finset ℕ) {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) : Prop :=
  ∀ u a v, E u a v → a ∈ A

/-- `x` is a variable of `γ`: an output variable or an endpoint of an atom. -/
def CRPQ.IsVar {L : Type} (γ : CRPQ L) (x : ℕ) : Prop :=
  x ∈ γ.outputs ∨ ∃ t ∈ γ.atoms, t.1 = x ∨ t.2.2 = x

/-- The tuple of nodes `u` satisfies the CRPQ `γ` on the graph database `(Fin N, E)`, where
`lang` gives the language of each atom label: there is a mapping `f` from the variables of
`γ` to the nodes sending the output tuple onto `u`, such that for each atom `x —ℓ→ y` there
is a path from `f x` to `f y` labelled by a word of `lang ℓ`. -/
def CRPQ.Satisfies {L : Type} (lang : L → Language ℕ) (γ : CRPQ L) {N : ℕ}
    (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) : Prop :=
  ∃ f : {x // γ.IsVar x} → Fin N,
    u = γ.outputs.attach.map (fun z => f ⟨z.1, Or.inl z.2⟩) ∧
    ∀ t ∈ γ.atoms.attach,
      ∃ w ∈ lang t.1.2.1,
        PathLabel E (f ⟨t.1.1, Or.inr ⟨t.1, t.2, Or.inl rfl⟩⟩) w
          (f ⟨t.1.2.2, Or.inr ⟨t.1, t.2, Or.inr rfl⟩⟩)

/-- The tuple `u` satisfies the UCRPQ `Γ`: it satisfies one of its disjuncts. -/
def UCRPQ.Satisfies {L : Type} (lang : L → Language ℕ) (Γ : UCRPQ L) {N : ℕ}
    (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) : Prop :=
  ∃ γ ∈ Γ.disjuncts, γ.Satisfies lang E u

/-- Equivalence `Γ ≡ Δ` of two UCRPQs over the alphabet `A` (with language interpretations
`langΓ`, `langΔ`): on every graph database over `A`, they are satisfied by the same tuples. -/
def Equivalent (A : Finset ℕ) {L L' : Type} (langΓ : L → Language ℕ) (Γ : UCRPQ L)
    (langΔ : L' → Language ℕ) (Δ : UCRPQ L') : Prop :=
  ∀ (N : ℕ) (E : Fin N → ℕ → Fin N → Prop), IsGraphOver A E →
    ∀ u : List (Fin N), Γ.Satisfies langΓ E u ↔ Δ.Satisfies langΔ E u

/-- A UCRPQ is well formed over `A` (for the predicate `labelOver` on atom labels): every
disjunct has a tuple of output variables of the declared arity, and every atom label is a
language description over `A`. -/
def UCRPQ.WellFormed {L : Type} (labelOver : L → Prop) (Γ : UCRPQ L) : Prop :=
  ∀ γ ∈ Γ.disjuncts, γ.outputs.length = Γ.arity ∧ ∀ t ∈ γ.atoms, labelOver t.2.1

/-! ## The problem -/

/-- An instance: a finite alphabet `A`, a UCRPQ `Γ` whose atoms are labelled by SREs, and a
bound `k`. -/
structure Instance where
  alphabet : Finset ℕ
  query : UCRPQ SRE
  k : ℕ

/-- Length of the binary representation of a natural number. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an SRE factor. -/
def SREFactor.size : SREFactor → ℕ
  | .plus a => 1 + bits a
  | .alt as => 1 + (as.map bits).sum + as.length

/-- Size of an SRE. -/
def SRE.size (s : SRE) : ℕ := 1 + (s.map SREFactor.size).sum

/-- Size of a CRPQ over SREs. -/
def CRPQ.size (γ : CRPQ SRE) : ℕ :=
  1 + (γ.outputs.map bits).sum +
    (γ.atoms.map (fun t => bits t.1 + SRE.size t.2.1 + bits t.2.2)).sum

/-- Size of an instance: the alphabet, the arity, every CRPQ of the union, and `k`, with
every number counted by the length of its binary representation. -/
def size (I : Instance) : ℕ :=
  (∑ a ∈ I.alphabet, bits a) + I.alphabet.card + bits I.query.arity +
    (I.query.disjuncts.map CRPQ.size).sum + bits I.k

/-- Yes-instances: `Γ` is a well-formed UCRPQ(SRE) over `A`, and there is a well-formed
UCRPQ `Δ` over `A` of the same arity, with languages given by regular expressions, whose
every CRPQ has at most `k` atoms, such that `Γ ≡ Δ`. -/
def IsYes (I : Instance) : Prop :=
  I.query.WellFormed (SRE.IsOver I.alphabet) ∧
  ∃ Δ : UCRPQ (RegularExpression ℕ),
    Δ.arity = I.query.arity ∧
    Δ.WellFormed (reIsOver I.alphabet) ∧
    (∀ δ ∈ Δ.disjuncts, δ.atoms.length ≤ I.k) ∧
    Equivalent I.alphabet SRE.lang I.query RegularExpression.matches' Δ

end Problem
