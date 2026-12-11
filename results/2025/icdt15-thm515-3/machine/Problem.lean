import Mathlib

/-!
# `⪯^edit-dist`-Repair-Verification

Decision problem from ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025),
Section 3 (problem `⪯-Repair-Verification`) instantiated with the edit-distance
proximity pre-order `⪯^edit-dist` of Section 5.1 (Definitions 5.2 and 5.4).

Input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)` and a CQ `q'`.
Yes iff `q'` is a `⪯^edit-dist`-repair for `(q, E)`.

Variables of queries and values of database instances are natural numbers.
A relation symbol is identified by a pair (name, arity), both natural numbers.
-/

namespace Problem

/-- A relational atom (in a query) or a fact (in a database instance):
`R(t₁, …, tₙ)` with relation name `rel` and argument list `args`. -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- The relation symbol of an atom: its name together with its arity. -/
def Atom.symbol (α : Atom) : ℕ × ℕ := (α.rel, α.args.length)

/-- Apply a map on variables/values to every argument of an atom. -/
def Atom.rename (h : ℕ → ℕ) (α : Atom) : Atom := ⟨α.rel, α.args.map h⟩

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`:
`head` is the sequence of answer variables, `body` the list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom

/-- A data example `(I, a)`: a database instance given by its list of facts,
and a tuple of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ

/-- An instance of `⪯^edit-dist`-Repair-Verification: an annotated CQ
`(q, E)` with `E = (E⁺, E⁻)`, and a candidate CQ `q'`. -/
structure Instance where
  /-- the input CQ `q` -/
  query : CQ
  /-- the positive examples `E⁺` -/
  pos : List DataExample
  /-- the negative examples `E⁻` -/
  neg : List DataExample
  /-- the CQ `q'` to be verified -/
  candidate : CQ

/-! ### Semantic notions on data examples -/

/-- A data example in set form: a finite set of facts and a tuple of values. -/
abbrev Ex := Finset Atom × List ℕ

/-- Active domain `adom(I)` of a finite set of facts. -/
def adom (I : Finset Atom) : Finset ℕ := I.biUnion (fun f => f.args.toFinset)

/-- `h` is a homomorphism `e → e'`: it preserves all facts and maps the
distinguished tuple of `e` onto that of `e'`. -/
def IsHom (e e' : Ex) (h : ℕ → ℕ) : Prop :=
  e.2.map h = e'.2 ∧ ∀ f ∈ e.1, f.rename h ∈ e'.1

/-- `e → e'`: some homomorphism from `e` to `e'` exists. -/
def HomTo (e e' : Ex) : Prop := ∃ h : ℕ → ℕ, IsHom e e' h

/-- `e` is a core: every homomorphism `e → e` is surjective (on `adom`). -/
def IsCoreEx (e : Ex) : Prop :=
  ∀ h : ℕ → ℕ, IsHom e e h → ∀ v ∈ adom e.1, ∃ u ∈ adom e.1, h u = v

/-- The canonical example `e_q = (I_q, ⟨x₁, …, x_k⟩)` of a CQ. -/
def CQ.canonical (q : CQ) : Ex := (q.body.toFinset, q.head)

/-- `C` is (the set of facts of) a core of `e_q`: `C ⊆ I_q`, `(C, x)` is a core,
and `(C, x)` is homomorphically equivalent to `e_q`. -/
def IsCoreOf (C : Finset Atom) (q : CQ) : Prop :=
  C ⊆ q.body.toFinset ∧ IsCoreEx (C, q.head) ∧
    HomTo q.canonical (C, q.head) ∧ HomTo (C, q.head) q.canonical

/-! ### Query answers and fitting -/

/-- `a ∈ q(I)`: some assignment of the variables of `q` maps every body atom to a
fact of `I` and the answer variables to `a`. -/
def Answers (q : CQ) (I : Finset Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, q.head.map h = a ∧ ∀ α ∈ q.body, α.rename h ∈ I

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for each `(I, a) ∈ E⁺` and
`a ∉ q(I)` for each `(I, a) ∈ E⁻`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, Answers q e.facts.toFinset e.tuple) ∧
    (∀ e ∈ neg, ¬ Answers q e.facts.toFinset e.tuple)

/-! ### Edit distance (Definition 5.4) and the induced pre-order (Definition 5.2) -/

/-- The values `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`, ranging over all choices of the
cores and all bijective variable renamings `ρ` with `ρ(yᵢ) = xᵢ`, where
`x` and `y` are the answer variables of `q₁` and `q₂`. -/
def editDistValues (q₁ q₂ : CQ) : Set ℕ :=
  { n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₁ q₁ ∧ IsCoreOf C₂ q₂ ∧ q₂.head.map ρ = q₁.head ∧
      n = ((C₁ \ C₂.image (Atom.rename ρ)) ∪ (C₂.image (Atom.rename ρ) \ C₁)).card }

/-- `edit-dist(q₁, q₂)`: the minimum of `editDistValues q₁ q₂`. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ := sInf (editDistValues q₁ q₂)

/-- `q₁ ⪯^edit-dist_q q₂` iff `edit-dist(q, q₁) ≤ edit-dist(q, q₂)`. -/
def ProxLE (q q₁ q₂ : CQ) : Prop := editDist q q₁ ≤ editDist q q₂

/-- `q₁ ≺_q q₂`: `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def ProxLT (q q₁ q₂ : CQ) : Prop := ProxLE q q₁ q₂ ∧ ¬ ProxLE q q₂ q₁

/-! ### Repairs -/

/-- A `k`-ary CQ in the sense of Section 5: `k` answer variables, pairwise
distinct, each occurring in some body atom (safety condition). -/
def IsCQ (k : ℕ) (q : CQ) : Prop :=
  q.head.length = k ∧ q.head.Nodup ∧ ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- The relation symbol `s` occurs in the annotated CQ `(q, E)`. -/
def Instance.SymbolOccurs (x : Instance) (s : ℕ × ℕ) : Prop :=
  (∃ α ∈ x.query.body, α.symbol = s) ∨
    ∃ e ∈ x.pos ++ x.neg, ∃ f ∈ e.facts, f.symbol = s

/-- The query language considered for `(q, E)`: CQs of the arity of `q`, with
repetition-free answer variables, using only relation symbols occurring in
`(q, E)` (Remark 3.1). -/
def Instance.InLanguage (x : Instance) (p : CQ) : Prop :=
  IsCQ x.query.head.length p ∧ ∀ α ∈ p.body, x.SymbolOccurs α.symbol

/-- `p` is a `⪯^edit-dist`-repair for `(q, E)`: `p` fits `E` and no CQ `p''`
that fits `E` satisfies `p'' ≺_q p`. -/
def Instance.IsRepair (x : Instance) (p : CQ) : Prop :=
  x.InLanguage p ∧ Fits p x.pos x.neg ∧
    ¬ ∃ p'' : CQ, x.InLanguage p'' ∧ Fits p'' x.pos x.neg ∧ ProxLT x.query p'' p

/-- Well-formedness of the input: `q` is a CQ with repetition-free answer
variables satisfying the safety condition, and all examples have the arity of `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  IsCQ x.query.head.length x.query ∧
    ∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.head.length

/-- Yes-instances: well-formed inputs where `q'` is a `⪯^edit-dist`-repair
for `(q, E)`. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧ x.IsRepair x.candidate

/-! ### Size -/

/-- Length of the binary representation of a natural number (at least 1). -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom: its relation name and arguments in binary, plus one. -/
def atomSize (α : Atom) : ℕ := 1 + bitLen α.rel + (α.args.map bitLen).sum

/-- Size of a CQ: answer variables and atoms. -/
def cqSize (q : CQ) : ℕ := 1 + (q.head.map bitLen).sum + (q.body.map atomSize).sum

/-- Size of a data example: facts and distinguished tuple. -/
def exampleSize (e : DataExample) : ℕ :=
  1 + (e.facts.map atomSize).sum + (e.tuple.map bitLen).sum

/-- Size of an instance: total size of `q`, all examples, and `q'`. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + (x.pos.map exampleSize).sum + (x.neg.map exampleSize).sum +
    cqSize x.candidate

end Problem
