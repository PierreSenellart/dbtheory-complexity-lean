import Mathlib

/-!
# Minimization of forest-shaped CRPQs and UCRPQs

Decision problems of Corollary 6.4, item 2, of "Minimizing Conjunctive Regular Path
Queries" (Figueira, Morvan, Romero): the CRPQ minimization problem and the UCRPQ
minimization problem, with the input query restricted to be forest-shaped.

* Minimization problem for CRPQs.  Input: a finite alphabet `A`, a CRPQ `γ` over `A`
  and `k ∈ ℕ`.  Question: is there a CRPQ `δ` over `A` with at most `k` atoms such that
  `γ ≡ δ`?
* Minimization problem for UCRPQs.  Input: a finite alphabet `A`, a UCRPQ `Γ` over `A`
  and `k ∈ ℕ`.  Question: is there a UCRPQ `Δ` over `A` whose every CRPQ has at most `k`
  atoms such that `Γ ≡ Δ`?

Letters of the alphabet and query variables are natural numbers; regular languages are
given by regular expressions (`RegularExpression ℕ`).
-/

namespace Problem

/-! ## Encoding sizes -/

/-- Length of the binary representation of a natural number (`0` takes one bit). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a regular expression: one unit per constructor, plus the binary length of
each letter. -/
def regSize : RegularExpression ℕ → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char a => 1 + bits a
  | .plus P Q => 1 + regSize P + regSize Q
  | .comp P Q => 1 + regSize P + regSize Q
  | .star P => 1 + regSize P

/-- The letters occurring in a regular expression. -/
def regLetters : RegularExpression ℕ → List ℕ
  | .zero => []
  | .epsilon => []
  | .char a => [a]
  | .plus P Q => regLetters P ++ regLetters Q
  | .comp P Q => regLetters P ++ regLetters Q
  | .star P => regLetters P

/-! ## CRPQs and UCRPQs -/

/-- A CRPQ atom `x —L→ y`: source variable, regular expression describing `L`, target
variable. -/
structure Atom where
  src : ℕ
  lang : RegularExpression ℕ
  tgt : ℕ

/-- A CRPQ: a tuple of output variables (repetitions allowed) together with a finite
conjunction of atoms (possibly empty). Variables are natural numbers. -/
structure CRPQ where
  out : List ℕ
  atoms : List Atom

/-- A UCRPQ: a finite collection of CRPQs (its disjuncts). -/
abbrev UCRPQ := List CRPQ

/-- Number of atoms `‖γ‖_at` of a CRPQ. -/
def CRPQ.numAtoms (γ : CRPQ) : ℕ := γ.atoms.length

/-- A CRPQ is over the alphabet `A` when every letter of every regular expression
labelling one of its atoms belongs to `A`. -/
def CRPQ.OverAlphabet (A : Finset ℕ) (γ : CRPQ) : Prop :=
  ∀ α ∈ γ.atoms, ∀ a ∈ regLetters α.lang, a ∈ A

/-- A UCRPQ is well formed when all its disjuncts have output tuples of the same arity. -/
def UCRPQ.SameArity (Γ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ.out.length = γ'.out.length

/-! ## Forest-shaped queries -/

/-- The edge `(x, y)` of a directed multigraph joins the vertices `u` and `v`, when its
orientation is ignored. -/
def Joins (e : ℕ × ℕ) (u v : ℕ) : Prop :=
  (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- The edges of the underlying directed multigraph `G_γ` of a CRPQ `γ`: one edge from
`x` to `y` for each atom `x —L→ y` (the languages are forgotten). Its vertices are the
variables of `γ`. -/
def CRPQ.underlyingEdges (γ : CRPQ) : List (ℕ × ℕ) :=
  γ.atoms.map fun α => (α.src, α.tgt)

/-- A directed multigraph, given by its list of edges, has an undirected cycle: there are
`n ≥ 1` pairwise distinct edges `e₀, …, e_{n-1}` and vertices `v₀, …, v_n` with
`v_n = v₀` such that each `e_j` joins `v_j` and `v_{j+1}`, regardless of orientation
(a closed trail; self-loops and pairs of parallel or antiparallel edges are cycles). -/
def HasUndirectedCycle (es : List (ℕ × ℕ)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ e : Fin n → Fin es.length, Function.Injective e ∧
    ∃ v : Fin (n + 1) → ℕ, v 0 = v (Fin.last n) ∧
      ∀ j : Fin n, Joins (es.get (e j)) (v j.castSucc) (v j.succ)

/-- A CRPQ is forest-shaped when its underlying graph has no undirected cycle. -/
def CRPQ.ForestShaped (γ : CRPQ) : Prop :=
  ¬ HasUndirectedCycle γ.underlyingEdges

/-! ## Semantics -/

/-- A graph database over the alphabet `A`: a finite set of nodes `V` and a set of
labelled edges `E ⊆ V × A × V`. -/
structure GraphDB (A : Finset ℕ) where
  V : Type
  finite : Finite V
  E : V → ℕ → V → Prop
  label_mem : ∀ u a v, E u a v → a ∈ A

/-- `PathLabel G u w v`: there is a directed path in `G` from `u` to `v` labelled by the
word `w` (the empty path is labelled by `ε`). -/
inductive PathLabel {A : Finset ℕ} (G : GraphDB A) : G.V → List ℕ → G.V → Prop
  | nil (u : G.V) : PathLabel G u [] u
  | cons {u v t : G.V} {a : ℕ} {w : List ℕ} :
      G.E u a v → PathLabel G v w t → PathLabel G u (a :: w) t

/-- A tuple `ū` of nodes satisfies the CRPQ `γ` on `G`: there is a mapping `f` of the
variables of `γ` to nodes (`f x = none` on non-variables) sending the output tuple to `ū`
and such that for every atom `x —L→ y` there is a path from `f x` to `f y` labelled by a
word of `L`. -/
def CRPQ.Sat {A : Finset ℕ} (γ : CRPQ) (G : GraphDB A) (u : List G.V) : Prop :=
  ∃ f : ℕ → Option G.V,
    List.Forall₂ (fun z n => f z = some n) γ.out u ∧
    ∀ α ∈ γ.atoms, ∃ s t : G.V, f α.src = some s ∧ f α.tgt = some t ∧
      ∃ w ∈ α.lang.matches', PathLabel G s w t

/-- A tuple satisfies a UCRPQ when it satisfies one of its disjuncts. -/
def UCRPQ.Sat {A : Finset ℕ} (Γ : UCRPQ) (G : GraphDB A) (u : List G.V) : Prop :=
  ∃ γ ∈ Γ, γ.Sat G u

/-- Containment `Γ ⫅ Γ'` over `A`: on every graph database, every tuple satisfying `Γ`
satisfies `Γ'`. -/
def UCRPQ.Contained (A : Finset ℕ) (Γ Γ' : UCRPQ) : Prop :=
  ∀ (G : GraphDB A) (u : List G.V), Γ.Sat G u → Γ'.Sat G u

/-- Equivalence `Γ ≡ Γ'` over `A`: containment both ways. -/
def UCRPQ.Equiv (A : Finset ℕ) (Γ Γ' : UCRPQ) : Prop :=
  UCRPQ.Contained A Γ Γ' ∧ UCRPQ.Contained A Γ' Γ

/-- Two UCRPQs have output tuples of the same arity. -/
def UCRPQ.ArityMatch (Γ Δ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ, ∀ δ ∈ Δ, γ.out.length = δ.out.length

/-! ## The problems -/

/-- The fixed part: which minimization problem is considered. -/
inductive Param : Type
  /-- The CRPQ minimization problem. -/
  | crpq
  /-- The UCRPQ minimization problem. -/
  | ucrpq
  deriving DecidableEq

/-- An instance: a finite alphabet `A`, an input query (a list of CRPQs: the disjuncts of
a UCRPQ; for the CRPQ problem it must consist of exactly one CRPQ) and a bound `k`. -/
structure Instance : Type where
  alphabet : Finset ℕ
  query : List CRPQ
  k : ℕ

/-- Size of an atom: binary lengths of its two variables plus the size of its regular
expression. -/
def atomSize (α : Atom) : ℕ := bits α.src + regSize α.lang + bits α.tgt

/-- Size of a CRPQ. -/
def crpqSize (γ : CRPQ) : ℕ :=
  1 + (γ.out.map bits).sum + (γ.atoms.map atomSize).sum

/-- Size of an instance: the letters of the alphabet, the encoding of every disjunct of
the query, and the bound `k`, all numbers in binary. -/
def size (I : Instance) : ℕ :=
  1 + (∑ a ∈ I.alphabet, bits a) + (I.query.map crpqSize).sum + bits I.k

/-- Yes-instances.

* For `Param.crpq`: the query is a single CRPQ `γ` over `A` that is forest-shaped, and
  there is a CRPQ `δ` over `A` with at most `k` atoms, with the same output arity, such
  that `γ ≡ δ`.
* For `Param.ucrpq`: the query `Γ` is a UCRPQ over `A` (disjuncts of the same arity)
  whose every disjunct is forest-shaped, and there is a UCRPQ `Δ` over `A` (disjuncts of
  the same arity as those of `Γ`) whose every CRPQ has at most `k` atoms, such that
  `Γ ≡ Δ`. -/
def IsYes : Param → Instance → Prop
  | .crpq, I =>
      ∃ γ : CRPQ, I.query = [γ] ∧ γ.OverAlphabet I.alphabet ∧ γ.ForestShaped ∧
        ∃ δ : CRPQ, δ.OverAlphabet I.alphabet ∧ δ.numAtoms ≤ I.k ∧
          δ.out.length = γ.out.length ∧ UCRPQ.Equiv I.alphabet [γ] [δ]
  | .ucrpq, I =>
      (∀ γ ∈ I.query, γ.OverAlphabet I.alphabet ∧ γ.ForestShaped) ∧
      UCRPQ.SameArity I.query ∧
        ∃ Δ : UCRPQ, (∀ δ ∈ Δ, δ.OverAlphabet I.alphabet ∧ δ.numAtoms ≤ I.k) ∧
          UCRPQ.SameArity Δ ∧ UCRPQ.ArityMatch I.query Δ ∧
          UCRPQ.Equiv I.alphabet I.query Δ

end Problem
