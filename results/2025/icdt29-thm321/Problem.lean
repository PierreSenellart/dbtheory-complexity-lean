import Mathlib

/-!
# Model checking for DOLLA FC-Datalog (combined complexity)

Input: a finite alphabet `Σ = {0, …, sigma - 1}`, a Boolean FC-Datalog program `P`
and a word `w ∈ Σ*`.
Question: is `P` a DOLLA (deterministic one letter lookahead) FC-Datalog program
over `Σ`, and is `w ∈ L(P)`?

Terminal symbols (letters), variables and relation symbols are all natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A symbol of a pattern `α ∈ (Σ ∪ Ξ)*`: a variable or a terminal letter. -/
inductive Term where
  | var (x : ℕ)
  | lit (a : ℕ)
  deriving DecidableEq, Repr

/-- A pattern is a word over `Σ ∪ Ξ`. -/
abbrev Pattern := List Term

/-- An FC-Datalog atom: a pattern equation `x ≐ α` (with `x` a variable), or a relation
atom `S(y₁, …, yₙ)` with variables `yᵢ`. -/
inductive Atom where
  | eq (x : ℕ) (rhs : Pattern)
  | rel (S : ℕ) (args : List ℕ)
  deriving DecidableEq, Repr

/-- A rule `R(x⃗) ← φ₁, …, φₘ`. -/
structure Rule where
  head : ℕ
  headArgs : List ℕ
  body : List Atom
  deriving DecidableEq, Repr

/-- An FC-Datalog program `(u, R, Φ)`. The relation symbols are `0, …, arities.length - 1`,
symbol `i` having arity `arities[i]`; `ans` is the distinguished output symbol `Ans`;
`univ` is the universe variable `u`; `rules` lists the rule set `Φ`. -/
structure Program where
  univ : ℕ
  arities : List ℕ
  ans : ℕ
  rules : List Rule
  deriving DecidableEq, Repr

/-- The data of an instance: alphabet size, program, input word. -/
structure Instance where
  sigma : ℕ
  program : Program
  word : List ℕ
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number. -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

def Term.size : Term → ℕ
  | .var x => 1 + bitLen x
  | .lit a => 1 + bitLen a

def Atom.size : Atom → ℕ
  | .eq x rhs => 1 + bitLen x + (rhs.map Term.size).sum
  | .rel S args => 1 + bitLen S + (args.map fun y => 1 + bitLen y).sum

def Rule.size (ρ : Rule) : ℕ :=
  1 + bitLen ρ.head + (ρ.headArgs.map fun x => 1 + bitLen x).sum + (ρ.body.map Atom.size).sum

def Program.size (P : Program) : ℕ :=
  1 + bitLen P.univ + bitLen P.ans + (P.arities.map fun n => 1 + bitLen n).sum
    + (P.rules.map Rule.size).sum

/-- Size of an instance: binary length of the alphabet size, plus the length of the word
(each letter counted by its binary length), plus the size of the program. -/
def size (I : Instance) : ℕ :=
  bitLen I.sigma + (I.word.map fun a => 1 + bitLen a).sum + I.program.size

/-! ## Basic syntactic notions -/

/-- Variables of an atom: `Var(x ≐ α) = {x} ∪ Var(α)`, `Var(S(y⃗)) = {y⃗}`. -/
def Atom.vars : Atom → List ℕ
  | .eq x rhs => x :: rhs.filterMap fun t => match t with
      | .var y => some y
      | .lit _ => none
  | .rel _ args => args

/-- All variable occurrences of a rule (head and body), with multiplicity. -/
def Rule.occurrences (ρ : Rule) : List ℕ :=
  ρ.headArgs ++ ρ.body.flatMap Atom.vars

/-- Letters occurring in a rule. -/
def Rule.letters (ρ : Rule) : List ℕ :=
  ρ.body.flatMap fun a => match a with
    | .eq _ rhs => rhs.filterMap fun t => match t with
        | .lit b => some b
        | .var _ => none
    | .rel _ _ => []

/-- Arity of relation symbol `S` (if `S` is a relation symbol of the program). -/
def Program.arity (P : Program) (S : ℕ) : Option ℕ := P.arities[S]?

/-- Definition 2.1: well-formed Boolean FC-Datalog program. `Ans ∈ R` with arity `0`
(Boolean); every rule has a head symbol in `R` with the right number of arguments, a
nonempty body, relation atoms over symbols of `R` with the right number of arguments,
and every head variable occurs in some body atom. -/
def Program.WellFormedBoolean (P : Program) : Prop :=
  P.arity P.ans = some 0 ∧
  ∀ ρ ∈ P.rules,
    P.arity ρ.head = some ρ.headArgs.length ∧
    ρ.body ≠ [] ∧
    (∀ S args, Atom.rel S args ∈ ρ.body → P.arity S = some args.length) ∧
    (∀ x ∈ ρ.headArgs, ∃ a ∈ ρ.body, x ∈ a.vars)

/-- All letters of the program and of the word belong to `Σ = {0, …, sigma - 1}`. -/
def LettersInAlphabet (I : Instance) : Prop :=
  (∀ a ∈ I.word, a < I.sigma) ∧ ∀ ρ ∈ I.program.rules, ∀ a ∈ ρ.letters, a < I.sigma

/-! ## Semantics -/

/-- Image `θ(α)` of a pattern under a substitution (letters are fixed). -/
def evalPat (θ : ℕ → List ℕ) : Pattern → List ℕ
  | [] => []
  | .var x :: α => θ x ++ evalPat θ α
  | .lit a :: α => a :: evalPat θ α

/-- A `w`-substitution: `θ(u) = w` and `θ(x)` is a factor of `w` for every variable `x`. -/
def IsWSubst (P : Program) (w : List ℕ) (θ : ℕ → List ℕ) : Prop :=
  θ P.univ = w ∧ ∀ x, θ x <:+: w

/-- `(w, θ) ⊨ x ≐ α`. -/
def EqHolds (w : List ℕ) (θ : ℕ → List ℕ) (x : ℕ) (α : Pattern) : Prop :=
  θ x = evalPat θ α ∧ θ x <:+: w ∧ evalPat θ α <:+: w

/-- `(w, θ) ⊨ φ` for an atom `φ`, relation symbols being interpreted by `J`. -/
def AtomHolds (w : List ℕ) (J : ℕ → List (List ℕ) → Prop) (θ : ℕ → List ℕ) : Atom → Prop
  | .eq x α => EqHolds w θ x α
  | .rel S args => J S (args.map θ) ∧ ∀ y ∈ args, θ y <:+: w

/-- An interpretation `J` is closed under the rules of `P` on `w`: whenever the body of a
rule holds under a `w`-substitution `θ`, the tuple `θ(x⃗)` is in the head relation. -/
def Closed (P : Program) (w : List ℕ) (J : ℕ → List (List ℕ) → Prop) : Prop :=
  ∀ ρ ∈ P.rules, ∀ θ, IsWSubst P w θ → (∀ a ∈ ρ.body, AtomHolds w J θ a) →
    J ρ.head (ρ.headArgs.map θ)

/-- `w ∈ L(P)`: the empty tuple belongs to `Ans` in the least fixed point `⟦P⟧(w)`, i.e. in
every interpretation closed under the rules of `P`. -/
def Accepts (P : Program) (w : List ℕ) : Prop :=
  ∀ J, Closed P w J → J P.ans []

/-- `(w, θ) ⊨ pe(ρ)`: all pattern equations of the body of `ρ` hold. -/
def PeHolds (w : List ℕ) (θ : ℕ → List ℕ) (ρ : Rule) : Prop :=
  ∀ x α, Atom.eq x α ∈ ρ.body → EqHolds w θ x α

/-! ## Linearity (Definition 3.4) -/

/-- `R → S`: some rule with head symbol `R` has a relation atom with symbol `S` in its body. -/
def Program.Dep (P : Program) (R S : ℕ) : Prop :=
  ∃ ρ ∈ P.rules, ρ.head = R ∧ ∃ args, Atom.rel S args ∈ ρ.body

/-- `R` and `S` are mutually recursive: `R →⁺ S` and `S →⁺ R`. -/
def Program.MutRec (P : Program) (R S : ℕ) : Prop :=
  Relation.TransGen P.Dep R S ∧ Relation.TransGen P.Dep S R

/-- The atom is a relation atom whose symbol is mutually recursive with the head of `ρ`. -/
def Program.IsRecAtom (P : Program) (ρ : Rule) (a : Atom) : Prop :=
  ∃ S args, a = Atom.rel S args ∧ P.MutRec ρ.head S

/-- A rule is linear: at most one atom of its body has a relation symbol mutually recursive
with the head symbol. -/
def Program.LinearRule (P : Program) (ρ : Rule) : Prop :=
  ρ.body.Pairwise fun a b => ¬ (P.IsRecAtom ρ a ∧ P.IsRecAtom ρ b)

def Program.Linear (P : Program) : Prop := ∀ ρ ∈ P.rules, P.LinearRule ρ

/-! ## Top and bottom variables (Definition 3.18) -/

/-- `top(ρ) = (x₁, …, xₘ, u)` where `R(x₁, …, xₘ)` is the head of `ρ`. -/
def Program.top (P : Program) (ρ : Rule) : List ℕ := ρ.headArgs ++ [P.univ]

/-- `y` is a component of `bottom(ρ)`, i.e. an argument of the (unique, by linearity)
body atom whose relation symbol is mutually recursive with the head symbol; if there is no
such atom, `bottom(ρ)` is the empty tuple. -/
def Program.InBottom (P : Program) (ρ : Rule) (y : ℕ) : Prop :=
  ∃ S args, Atom.rel S args ∈ ρ.body ∧ P.MutRec ρ.head S ∧ y ∈ args

/-! ## One letter lookahead (Definitions 4.1–4.3) -/

/-- Optional letter `a ∈ Σ ∪ {ε}` as a pattern. -/
def optLit : Option ℕ → Pattern
  | none => []
  | some a => [.lit a]

/-- `z` may serve as the extra variable of forms (4a)/(4b): `z ∉ top(ρ) ∪ bottom(ρ)` and
`z` occurs nowhere else in `ρ` (it has exactly one occurrence in the whole rule). -/
def Program.Fresh (P : Program) (ρ : Rule) (z : ℕ) : Prop :=
  z ∉ P.top ρ ∧ ¬ P.InBottom ρ z ∧ ρ.occurrences.count z = 1

/-- Definition 4.1: the pattern equation `lhs ≐ rhs` of `ρ` has one of the OLLA forms
(with `x, x' ∈ top(ρ)`, `y ∈ bottom(ρ)`, `a ∈ Σ ∪ {ε}`):
(1) `x ≐ ε` or `x ≐ x'`; (2) `x ≐ y a` or `x ≐ a y`; (3) `y ≐ x a` or `y ≐ a x`;
(4a) `u ≐ x a z`; (4b) `u ≐ z a x`. -/
def Program.OllaEq (P : Program) (ρ : Rule) (lhs : ℕ) (rhs : Pattern) : Prop :=
  (lhs ∈ P.top ρ ∧ (rhs = [] ∨ ∃ x' ∈ P.top ρ, rhs = [.var x'])) ∨
  (lhs ∈ P.top ρ ∧ ∃ y a, P.InBottom ρ y ∧
      (rhs = .var y :: optLit a ∨ rhs = optLit a ++ [.var y])) ∨
  (P.InBottom ρ lhs ∧ ∃ x ∈ P.top ρ, ∃ a,
      (rhs = .var x :: optLit a ∨ rhs = optLit a ++ [.var x])) ∨
  (lhs = P.univ ∧ ∃ x ∈ P.top ρ, ∃ a z, P.Fresh ρ z ∧
      (rhs = .var x :: (optLit a ++ [.var z]) ∨ rhs = .var z :: (optLit a ++ [.var x])))

/-- Definition 4.2: right OLLA equations `x ≐ y a`, `y ≐ x a`, `u ≐ x a z` with `a ∈ Σ`. -/
def Program.RightOlla (P : Program) (ρ : Rule) (lhs : ℕ) (rhs : Pattern) : Prop :=
  (lhs ∈ P.top ρ ∧ ∃ y a, P.InBottom ρ y ∧ rhs = [.var y, .lit a]) ∨
  (P.InBottom ρ lhs ∧ ∃ x ∈ P.top ρ, ∃ a, rhs = [.var x, .lit a]) ∨
  (lhs = P.univ ∧ ∃ x ∈ P.top ρ, ∃ a z, P.Fresh ρ z ∧ rhs = [.var x, .lit a, .var z])

/-- Definition 4.2: left OLLA equations `x ≐ a y`, `y ≐ a x`, `u ≐ z a x` with `a ∈ Σ`. -/
def Program.LeftOlla (P : Program) (ρ : Rule) (lhs : ℕ) (rhs : Pattern) : Prop :=
  (lhs ∈ P.top ρ ∧ ∃ y a, P.InBottom ρ y ∧ rhs = [.lit a, .var y]) ∨
  (P.InBottom ρ lhs ∧ ∃ x ∈ P.top ρ, ∃ a, rhs = [.lit a, .var x]) ∨
  (lhs = P.univ ∧ ∃ x ∈ P.top ρ, ∃ a z, P.Fresh ρ z ∧ rhs = [.var z, .lit a, .var x])

/-- Definition 4.1: every pattern equation of `ρ` has an OLLA form. -/
def Program.OllaRule (P : Program) (ρ : Rule) : Prop :=
  ∀ x α, Atom.eq x α ∈ ρ.body → P.OllaEq ρ x α

/-- Definition 4.3, second item: no `v ∈ top(ρ) ∪ bottom(ρ)` occurs both in a left OLLA and
in a right OLLA pattern equation of `ρ`. -/
def Program.NoLeftRightMix (P : Program) (ρ : Rule) : Prop :=
  ∀ v, (v ∈ P.top ρ ∨ P.InBottom ρ v) →
    ¬ ((∃ x α, Atom.eq x α ∈ ρ.body ∧ P.LeftOlla ρ x α ∧ v ∈ (Atom.eq x α).vars) ∧
       (∃ x α, Atom.eq x α ∈ ρ.body ∧ P.RightOlla ρ x α ∧ v ∈ (Atom.eq x α).vars))

/-- Definition 4.3: an OLLA FC-Datalog program (which must be linear). -/
def Program.IsOlla (P : Program) : Prop :=
  P.Linear ∧ ∀ ρ ∈ P.rules, P.OllaRule ρ ∧ P.NoLeftRightMix ρ

/-! ## Determinism (Definitions 3.20, 3.21) -/

/-- Local determinism: for every rule `ρ` and every word `w ∈ Σ*`, the relation
`W_ρ = {(θ(top ρ), θ(bottom ρ)) | (w, θ) ⊨ pe(ρ)}` is a partial function. -/
def Program.LocallyDet (sigma : ℕ) (P : Program) : Prop :=
  ∀ ρ ∈ P.rules, ∀ w : List ℕ, (∀ a ∈ w, a < sigma) →
    ∀ θ₁ θ₂, IsWSubst P w θ₁ → IsWSubst P w θ₂ → PeHolds w θ₁ ρ → PeHolds w θ₂ ρ →
      (P.top ρ).map θ₁ = (P.top ρ).map θ₂ → ∀ y, P.InBottom ρ y → θ₁ y = θ₂ y

/-- Global determinism: for every word `w ∈ Σ*` and every two distinct rules `ρ ≠ χ` with
the same head symbol, no top tuple occurs both in `W_ρ` and in `W_χ`. -/
def Program.GloballyDet (sigma : ℕ) (P : Program) : Prop :=
  ∀ ρ ∈ P.rules, ∀ χ ∈ P.rules, ρ ≠ χ → ρ.head = χ.head →
    ∀ w : List ℕ, (∀ a ∈ w, a < sigma) →
      ¬ ∃ θ₁ θ₂, IsWSubst P w θ₁ ∧ IsWSubst P w θ₂ ∧ PeHolds w θ₁ ρ ∧ PeHolds w θ₂ χ ∧
        (P.top ρ).map θ₁ = (P.top χ).map θ₂

/-- Definition 4.4: a DOLLA FC-Datalog program (here also Boolean and well formed). -/
def Program.IsDolla (sigma : ℕ) (P : Program) : Prop :=
  P.WellFormedBoolean ∧ P.IsOlla ∧ P.LocallyDet sigma ∧ P.GloballyDet sigma

/-! ## The decision problem -/

/-- Yes-instances: `P` is a Boolean DOLLA FC-Datalog program over `Σ = {0, …, sigma - 1}`,
`w ∈ Σ*`, and `w ∈ L(P)`. -/
def IsYes (I : Instance) : Prop :=
  LettersInAlphabet I ∧ I.program.IsDolla I.sigma ∧ Accepts I.program I.word

end Problem
