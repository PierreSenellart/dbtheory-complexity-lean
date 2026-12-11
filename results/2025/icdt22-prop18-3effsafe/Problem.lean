import Mathlib

/-!
# Effective safety of RA expressions with external predicates

Decision problem: given an access schema `E`, a database schema `S`, and an
`E`-expression of relational algebra over `S` (Guagliardo et al., *Queries with
External Predicates*, ICDT 2025, Section 3), decide whether the expression is
effectively safe (Definition 12 with `I = ∅`).

Conventions.
* Values: the countably infinite set `V` is `ℕ`.
* A `k`-ary tuple is a `List ℕ` of length `k`; positions are `1, …, k`.
* Database predicates are `R₀, R₁, …` and external predicates are `L₀, L₁, …`
  (two disjoint name spaces, given by distinct constructors of `Expr`).
* Words over the tape alphabet are natural numbers; tuples, relations and
  databases are encoded by the `Encodable` instances of Mathlib.
-/

namespace Problem

open Nat.Partrec

/-! ## Syntax -/

/-- An access pattern `I⇝O` (Definition 1): two finite sets of positions. -/
structure AccessPattern where
  inp : Finset ℕ
  out : Finset ℕ

/-- The declaration of one external predicate `L` in an access schema
(Definition 2): its arity `ar(L)` and the set `E(L)` of access patterns,
given as a list. -/
structure ExtPred where
  arity : ℕ
  patterns : List AccessPattern

/-- `E`-expressions of RA (Section 3):
`E ::= R | L | α | E ∪ E | E − E | E × E | σ_{i=j}(E) | π_s(E)`. -/
inductive Expr where
  /-- database predicate `R_r` -/
  | rel (r : ℕ)
  /-- external predicate `L_l` -/
  | ext (l : ℕ)
  /-- constant tuple `α ∈ V*` -/
  | const (a : List ℕ)
  | union (e₁ e₂ : Expr)
  | diff (e₁ e₂ : Expr)
  | prod (e₁ e₂ : Expr)
  /-- selection `σ_{i=j}` -/
  | sel (i j : ℕ) (e : Expr)
  /-- projection `π_s`, where `s` may contain repetitions -/
  | proj (s : List ℕ) (e : Expr)

/-- An instance: a database schema (the list of arities of `R₀, R₁, …`), an
access schema (the declarations of `L₀, L₁, …`), and an expression. -/
structure Instance where
  dbSchema : List ℕ
  accSchema : List ExtPred
  expr : Expr

/-- The access patterns available for an external predicate: those of `E(L)`
together with the trivial pattern `[ar(L)]⇝∅` (Remark 3). -/
def ExtPred.allPatterns (p : ExtPred) : List AccessPattern :=
  p.patterns ++ [⟨Finset.Icc 1 p.arity, ∅⟩]

/-- Every access pattern of `E(L)` is an `ar(L)`-ary access pattern, i.e.
`I, O ⊆ [ar(L)]` (Definitions 1 and 2). -/
def AccessSchemaWF (A : List ExtPred) : Prop :=
  ∀ p ∈ A, ∀ pat ∈ p.patterns,
    pat.inp ⊆ Finset.Icc 1 p.arity ∧ pat.out ⊆ Finset.Icc 1 p.arity

/-- Arity of an expression. -/
def Expr.arity (S : List ℕ) (A : List ExtPred) : Expr → ℕ
  | rel r => S.getD r 0
  | ext l => (A.getD l ⟨0, []⟩).arity
  | const a => a.length
  | union e₁ _ => e₁.arity S A
  | diff e₁ _ => e₁.arity S A
  | prod e₁ e₂ => e₁.arity S A + e₂.arity S A
  | sel _ _ e => e.arity S A
  | proj s _ => s.length

/-- Well-formedness of an `E`-expression over `S`: predicates belong to the
schemas, operands of `∪` and `−` have equal arities, and selection and
projection indices are positions of the argument. -/
def Expr.WellFormed (S : List ℕ) (A : List ExtPred) : Expr → Prop
  | rel r => r < S.length
  | ext l => l < A.length
  | const _ => True
  | union e₁ e₂ => e₁.WellFormed S A ∧ e₂.WellFormed S A ∧ e₁.arity S A = e₂.arity S A
  | diff e₁ e₂ => e₁.WellFormed S A ∧ e₂.WellFormed S A ∧ e₁.arity S A = e₂.arity S A
  | prod e₁ e₂ => e₁.WellFormed S A ∧ e₂.WellFormed S A
  | sel i j e => e.WellFormed S A ∧ 1 ≤ i ∧ i ≤ e.arity S A ∧ 1 ≤ j ∧ j ≤ e.arity S A
  | proj s e => e.WellFormed S A ∧ ∀ i ∈ s, 1 ≤ i ∧ i ≤ e.arity S A

/-! ## Semantics -/

/-- Entry at position `i` (1-based) of a tuple. -/
def at' (t : List ℕ) (i : ℕ) : ℕ := t.getD (i - 1) 0

/-- Semantics `⟦E⟧(λ, D)` of an expression, for an interpretation `lam` of the
external predicates and a database `D` (both given as relations indexed by the
predicate number). -/
def Expr.sem (lam : ℕ → Set (List ℕ)) (D : ℕ → Set (List ℕ)) : Expr → Set (List ℕ)
  | rel r => D r
  | ext l => lam l
  | const a => {a}
  | union e₁ e₂ => e₁.sem lam D ∪ e₂.sem lam D
  | diff e₁ e₂ => e₁.sem lam D \ e₂.sem lam D
  | prod e₁ e₂ => {t | ∃ t₁ ∈ e₁.sem lam D, ∃ t₂ ∈ e₂.sem lam D, t = t₁ ++ t₂}
  | sel i j e => {t | t ∈ e.sem lam D ∧ at' t i = at' t j}
  | proj s e => {t | ∃ u ∈ e.sem lam D, t = s.map (at' u)}

/-- Restriction of a tuple to a set `P` of positions: a `P`-tuple, represented
by the list of its values in increasing order of positions. -/
def restrict (P : Finset ℕ) (γ : List ℕ) : List ℕ :=
  (P.sort (· ≤ ·)).map (at' γ)

/-- `Access^{I⇝O}_R(α)` (Definition 1): the `O`-tuples `β` such that some tuple
of `R` extends both `α` and `β`. -/
def Access (R : Set (List ℕ)) (I O : Finset ℕ) (α : List ℕ) : Set (List ℕ) :=
  {β | ∃ γ ∈ R, restrict I γ = α ∧ restrict O γ = β}

/-- `R` supports `I⇝O` (Definition 1): `Access^{I⇝O}_R(α)` is finite for every
`I`-tuple `α`, and the map `α ↦ Access^{I⇝O}_R(α)` is computable (its value
being produced as a list of tuples). -/
def Supports (R : Set (List ℕ)) (I O : Finset ℕ) : Prop :=
  ∃ g : List ℕ → List (List ℕ), Computable g ∧
    ∀ α : List ℕ, α.length = I.card → {β | β ∈ g α} = Access R I O α

/-- `lam` is an `E`-interpretation (Definition 5, with Remark 3): for each
`L ∈ E`, `λ(L) ⊆ V^{ar(L)}` and `λ(L)` supports every pattern of `E(L)` and the
trivial pattern `[ar(L)]⇝∅`. -/
def IsInterp (A : List ExtPred) (lam : ℕ → Set (List ℕ)) : Prop :=
  ∀ (l : ℕ) (p : ExtPred), A[l]? = some p →
    (∀ γ ∈ lam l, γ.length = p.arity) ∧
    ∀ pat ∈ p.allPatterns, Supports (lam l) pat.inp pat.out

/-- `D` is a database over `S`: a finite relation of arity `ar(R_r)` for each
`R_r ∈ S`. -/
def IsDB (S : List ℕ) (D : List (Finset (List ℕ))) : Prop :=
  D.length = S.length ∧ ∀ (r k : ℕ) (T : Finset (List ℕ)), S[r]? = some k → D[r]? = some T →
    ∀ t ∈ T, t.length = k

/-- The relations of a database, indexed by predicate number. -/
def dbRel (D : List (Finset (List ℕ))) (r : ℕ) : Set (List ℕ) :=
  ↑(D.getD r ∅)

/-! ## Turing machines with oracles -/

/-- One step of an oracle algorithm given by a partial recursive code `c`: on
input word `x` and transcript `t` of all oracle calls made so far (oracle name,
query word, answer word), it either issues a call `inl (j, u)` to oracle `j`
with query word `u`, or halts with output `inr y`. -/
def step (c : Code) (x : ℕ) (t : List (ℕ × ℕ × ℕ)) : Part ((ℕ × ℕ) ⊕ ℕ) :=
  (c.eval (Nat.pair x (Encodable.encode t))).map (Denumerable.ofNat ((ℕ × ℕ) ⊕ ℕ))

/-- Transcripts reached by the oracle algorithm `c` on input `x`, when oracle
`j` answers query `u` with `Ω j u`. -/
inductive Reaches (c : Code) (Ω : ℕ → ℕ → ℕ) (x : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | nil : Reaches c Ω x []
  | call {t : List (ℕ × ℕ × ℕ)} {j u : ℕ} :
      Reaches c Ω x t → Sum.inl (j, u) ∈ step c x t →
      Reaches c Ω x (t ++ [(j, u, Ω j u)])

/-- The deterministic oracle algorithm `c`, with oracles `Ω`, halts on input
`x` with output `y` (the function `M^{Ω₁,…,Ωₖ}` of Definition 8). -/
def HaltsWith (c : Code) (Ω : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ t, Reaches c Ω x t ∧ Sum.inr y ∈ step c x t

open Classical in
/-- The oracles of an `E`-algorithm under the interpretation `lam`
(Definition 9). The oracle name `j = ⟨l, m⟩` denotes `L_l^{I⇝O}` where `I⇝O` is
the `m`-th entry of `allPatterns` of `L_l`; it maps (the encoding of) an
`I`-tuple `α` to (the encoding of) the finite set `Access^{I⇝O}_{λ(L_l)}(α)`.
Words that are not oracle names or not `I`-tuples get the answer `0`. -/
noncomputable def oracle (A : List ExtPred) (lam : ℕ → Set (List ℕ)) (j u : ℕ) : ℕ :=
  match A[(Nat.unpair j).1]? with
  | Option.none => 0
  | Option.some p =>
    match p.allPatterns[(Nat.unpair j).2]? with
    | Option.none => 0
    | Option.some pat =>
      let α := Denumerable.ofNat (List ℕ) u
      if h : α.length = pat.inp.card ∧
          (Access (lam (Nat.unpair j).1) pat.inp pat.out α).Finite then
        Encodable.encode h.2.toFinset
      else 0

/-- The expression `e` is effectively safe (Definition 12 with `I = ∅`): some
`E`-algorithm computes, for every `E`-interpretation `λ` and every database
`D` over `S`, (the encoding of) a finite set of tuples containing `⟦e⟧(λ, D)`. -/
def EffectivelySafe (S : List ℕ) (A : List ExtPred) (e : Expr) : Prop :=
  ∃ c : Code, ∀ lam : ℕ → Set (List ℕ), IsInterp A lam →
    ∀ D : List (Finset (List ℕ)), IsDB S D →
      ∃ y : ℕ, ∃ s : Finset (List ℕ),
        HaltsWith c (oracle A lam) (Encodable.encode D) y ∧
        Encodable.decode (α := Finset (List ℕ)) y = some s ∧
        e.sem lam (dbRel D) ⊆ ↑s

/-- Yes-instances: the access schema and the expression are well formed, and
the expression is effectively safe. -/
def IsYes (x : Instance) : Prop :=
  AccessSchemaWF x.accSchema ∧
  x.expr.WellFormed x.dbSchema x.accSchema ∧
  EffectivelySafe x.dbSchema x.accSchema x.expr

/-! ## Size -/

/-- Length of the binary representation of a natural number. -/
def bitLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an expression: one per operator symbol plus the binary lengths of
all indices and constants. -/
def Expr.size : Expr → ℕ
  | rel r => 1 + bitLen r
  | ext l => 1 + bitLen l
  | const a => 1 + (a.map bitLen).sum
  | union e₁ e₂ => 1 + e₁.size + e₂.size
  | diff e₁ e₂ => 1 + e₁.size + e₂.size
  | prod e₁ e₂ => 1 + e₁.size + e₂.size
  | sel i j e => 1 + bitLen i + bitLen j + e.size
  | proj s e => 1 + (s.map bitLen).sum + e.size

/-- Size of an access pattern. -/
def AccessPattern.size (pat : AccessPattern) : ℕ :=
  1 + pat.inp.sum bitLen + pat.out.sum bitLen

/-- Size of an external predicate declaration. -/
def ExtPred.size (p : ExtPred) : ℕ :=
  bitLen p.arity + (p.patterns.map AccessPattern.size).sum

/-- Size of an instance: sizes of the database schema, the access schema and
the expression. -/
def size (x : Instance) : ℕ :=
  (x.dbSchema.map bitLen).sum + (x.accSchema.map ExtPred.size).sum + x.expr.size

end Problem
