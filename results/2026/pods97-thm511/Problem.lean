import Mathlib

/-!
# The counting problem #ADORNMENTS

Given a datalog program `Π` and an IDB predicate `q` of `Π`, count the adorned relations
`q^ρ` of the EDB-bounded datalog program `Π'` produced by Algorithm 1 of the paper, run with
the adornment relaxation function `g_out` and the membership checking function `h_eq`.
Adornments that differ only by a renaming of variables are the same adornment.
-/

namespace Problem

/-! ## Datalog syntax -/

/-- A term of a datalog atom: a variable or a constant (both named by natural numbers). -/
inductive Term where
  | var (v : ℕ)
  | const (c : ℕ)
  deriving DecidableEq, Repr

/-- An atom `p(t₁, …, tₐ)`: a predicate symbol (a natural number) and its tuple of terms. -/
structure Atom where
  pred : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A datalog rule `head ← body₁, …, bodyₘ`. -/
structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq, Repr

/-- A datalog program: a finite list of rules. -/
abbrev Program := List Rule

/-- An instance of #ADORNMENTS: a datalog program `Π` together with a predicate symbol `q`. -/
structure Instance where
  program : Program
  query : ℕ
  deriving DecidableEq, Repr

/-! ## Basic syntactic notions -/

/-- `p` is an IDB predicate of `Π`: it is the head predicate of some rule with a non-empty body.
Every other predicate is an EDB predicate. -/
def isIDB (P : Program) (p : ℕ) : Bool :=
  P.any (fun R => R.head.pred == p && !R.body.isEmpty)

/-- The variables occurring in a tuple of terms, in order of occurrence (with repetitions). -/
def termVars (ts : List Term) : List ℕ :=
  ts.filterMap (fun t => match t with
    | .var v => some v
    | .const _ => none)

/-- A rule is safe if every variable of its head occurs in some body atom. -/
def Rule.safe (R : Rule) : Bool :=
  (termVars R.head.args).all (fun v => R.body.any (fun a => (termVars a.args).contains v))

/-- All atoms (heads and bodies) occurring in a program. -/
def allAtoms (P : Program) : List Atom :=
  P.flatMap (fun R => R.head :: R.body)

/-- Every predicate symbol is used with one fixed arity throughout the program. -/
def arityConsistent (P : Program) : Bool :=
  (allAtoms P).all (fun a => (allAtoms P).all (fun b =>
    a.pred != b.pred || a.args.length == b.args.length))

/-- The inputs considered by the problem: `Π` is a datalog program (safe rules, consistent
arities) and `q` is an IDB predicate of `Π`. -/
def Instance.valid (I : Instance) : Bool :=
  isIDB I.program I.query && I.program.all Rule.safe && arityConsistent I.program

/-! ## Substitutions and most general unifiers -/

/-- Application of a substitution (a map from variables to terms) to a term. -/
def Term.subst (σ : ℕ → Term) : Term → Term
  | .var v => σ v
  | .const c => .const c

/-- The substitution `{x ↦ t} ∘ σ`. -/
def bindVar (σ : ℕ → Term) (x : ℕ) (t : Term) : ℕ → Term :=
  fun v => match σ v with
    | .var y => if y = x then t else .var y
    | .const c => .const c

/-- Most general simultaneous unifier of a list of pairs of (function-free) terms, computed
by the standard unification procedure starting from the substitution `σ`; `none` if the
pairs have no unifier. -/
def unify : List (Term × Term) → (ℕ → Term) → Option (ℕ → Term)
  | [], σ => some σ
  | (a, b) :: rest, σ =>
    let a' := a.subst σ
    let b' := b.subst σ
    if a' = b' then unify rest σ
    else match a', b' with
      | .var x, _ => unify rest (bindVar σ x b')
      | _, .var y => unify rest (bindVar σ y a')
      | .const _, .const _ => none

/-! ## Adornments -/

/-- A body atom of an adornment: an EDB predicate and its arguments, each of which is a
variable (`some v`) or the wildcard `_` (`none`). -/
abbrev AdAtom := ℕ × List (Option ℕ)

/-- An adornment `ρ : q(t̄) ← B₁, …, Bₘ` (Definition 3.1): the head predicate `q`, the head
tuple `t̄` (variables and constants), and the set of EDB body atoms. -/
structure Adornment where
  pred : ℕ
  head : List Term
  body : Finset AdAtom
  deriving DecidableEq

/-- Renaming the variables of a term. -/
def Term.rename (f : ℕ → ℕ) : Term → Term
  | .var v => .var (f v)
  | .const c => .const c

/-- Renaming the variables of an adornment. -/
def Adornment.rename (f : ℕ → ℕ) (ρ : Adornment) : Adornment :=
  ⟨ρ.pred, ρ.head.map (Term.rename f), ρ.body.image (fun a => (a.1, a.2.map (Option.map f)))⟩

/-- Canonical representative of an adornment up to variable renaming: every variable is
renamed to the position of its first occurrence in the head. -/
def Adornment.canon (ρ : Adornment) : Adornment :=
  ρ.rename (fun v => (termVars ρ.head).idxOf v)

/-- An argument of the body of `ρ₀`: kept if it is a variable of the head (whose variables
are `hv`), replaced by `_` otherwise (other variables and constants). -/
def keepArg (hv : List ℕ) : Term → Option ℕ
  | .var v => if v ∈ hv then some v else none
  | .const _ => none

/-- `argsLe t t'`: for each position `i`, `tᵢ = t'ᵢ` or `tᵢ = _` (the atom `e(t)` imposes
less restrictions than `e(t')`). -/
def argsLe : List (Option ℕ) → List (Option ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y || x == none) && argsLe xs ys
  | _, _ => false

/-- The adornment relaxation function `g_out` (Example 3.8), applied to a rule with head
tuple `H` and EDB body `B`: every argument that is not a variable of the head is replaced by
`_`; then every body atom with only `_` arguments, and every body atom imposing less
restrictions than some other body atom of the same predicate, is removed. -/
def gout (H : List Term) (B : Finset AdAtom) : Finset AdAtom :=
  let hv := termVars H
  let B₁ := B.image (fun a => (a.1, a.2.map (fun o => o.bind (fun v => keepArg hv (.var v)))))
  B₁.filter (fun a =>
    ¬ (a.2.all (· == none) = true) ∧
    ¬ ∃ b ∈ B₁, b ≠ a ∧ b.1 = a.1 ∧ argsLe a.2 b.2 = true)

/-! ## Algorithm 1 with `g_out` and `h_eq` -/

/-- The largest variable index occurring in a rule. -/
def Rule.maxVar (R : Rule) : ℕ :=
  ((R.head :: R.body).flatMap (fun a => termVars a.args)).foldr max 0

/-- One adornment-propagation step of Algorithm 1 (lines 4–13) for the rule `R` of `P` and
the chosen adornments `ρs = (ρ₁, …, ρ_λ)` of its IDB body atoms `p₁(s̄₁), …, p_λ(s̄_λ)` (in
order of occurrence). The adornments are renamed apart from `R` and from each other, the
simultaneous mgu `σ` of `{(s̄ᵢ, v̄ᵢ')}` is computed, the rule `ρ₀` is built, and the
adornment `ρ = g_out(ρ₀)` of the head of the new rule `R'` is returned (in canonical form).
The result is `none` if the choice is not admissible or no unifier exists. -/
def propagate (P : Program) (R : Rule) (ρs : List Adornment) : Option Adornment :=
  let idb := R.body.filter (fun a => isIDB P a.pred)
  let edb := R.body.filter (fun a => !isIDB P a.pred)
  let base := R.maxVar + 1
  let ρs' := ρs.mapIdx (fun i ρ => ρ.rename (fun v => base + Nat.pair i v))
  if idb.length = ρs'.length ∧
      (idb.zip ρs').all (fun p => p.1.pred == p.2.pred &&
        p.1.args.length == p.2.head.length) = true then
    match unify ((idb.zip ρs').flatMap (fun p => p.1.args.zip p.2.head)) Term.var with
    | none => none
    | some σ =>
      let H := R.head.args.map (Term.subst σ)
      let hv := termVars H
      let fromEDB : Finset AdAtom :=
        (edb.map (fun a => (a.pred, a.args.map (fun t => keepArg hv (t.subst σ))))).toFinset
      let fromAdornments : Finset AdAtom :=
        (ρs'.map (fun ρ => ρ.body.image (fun b =>
          (b.1, b.2.map (fun o => o.bind (fun v => keepArg hv (σ v))))))).foldr (· ∪ ·) ∅
      some (Adornment.canon ⟨R.head.pred, H, gout H (fromEDB ∪ fromAdornments)⟩)
  else none

/-- All choices of one adornment from `S` for each atom of the list, with matching
predicate. -/
def choices (S : Finset Adornment) : List Atom → Finset (List Adornment)
  | [] => {[]}
  | a :: as => ((S.filter (fun ρ => ρ.pred = a.pred)) ×ˢ choices S as).image
      (fun p => p.1 :: p.2)

/-- One round of the `repeat` loop of Algorithm 1 on the current set `S` of adornments of
the head atoms of the rules of `Π'` (each up to variable renaming): every rule `R` of `Π`
and every choice of adornments for its IDB body atoms yields the adornment of a new rule. -/
def round (P : Program) (S : Finset Adornment) : Finset Adornment :=
  (P.map (fun R =>
    (choices S (R.body.filter (fun a => isIDB P a.pred))).biUnion (fun ρs =>
      match propagate P R ρs with
      | some ρ => {ρ}
      | none => ∅))).foldr (· ∪ ·) S

/-- Iterating rounds until a fixpoint is reached, for at most `fuel` rounds. -/
def iterate (P : Program) : ℕ → Finset Adornment → Finset Adornment
  | 0, S => S
  | n + 1, S =>
    let S' := round P S
    if S' = S then S else iterate P n S'

/-- An upper bound on the number of adornments in canonical form that Algorithm 1 can
produce for `P` (heads of length at most `n` over `n` variables and the constants of `P`,
bodies are sets of atoms over the predicates and arities of the body atoms of `P` with
arguments among `n` variables and `_`); hence on the number of rounds before a fixpoint. -/
def roundBound (P : Program) : ℕ :=
  let n := (P.map (fun R => R.head.args.length)).foldr max 0
  let C := ((allAtoms P).flatMap (fun a => a.args.filter (fun t => match t with
    | .const _ => true
    | .var _ => false))).length
  let bodyAtoms := P.flatMap Rule.body
  let m := (bodyAtoms.map (fun a => a.args.length)).foldr max 0
  P.length * (n + C) ^ n * 2 ^ (bodyAtoms.length * (n + 1) ^ m)

/-- The adornments (in canonical form, i.e. up to variable renaming) of the head atoms of
the rules of the EDB-bounded program `Π'` returned by Algorithm 1 on `P` with `g_out` and
`h_eq`, starting from the empty program. -/
def adornments (P : Program) : Finset Adornment :=
  iterate P (roundBound P + 1) ∅

/-! ## The problem -/

/-- Binary length of a natural number. -/
def bitLength (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of a term: a tag plus the binary length of its index. -/
def Term.size : Term → ℕ
  | .var v => 1 + bitLength v
  | .const c => 1 + bitLength c

/-- Size of an atom: its predicate symbol plus its terms. -/
def Atom.size (a : Atom) : ℕ :=
  1 + bitLength a.pred + (a.args.map Term.size).sum

/-- Size of a rule: its head plus its body atoms. -/
def Rule.size (R : Rule) : ℕ :=
  1 + R.head.size + (R.body.map Atom.size).sum

/-- Size of an instance: the size of the program plus the binary length of `q`. -/
def size (I : Instance) : ℕ :=
  (I.program.map Rule.size).sum + bitLength I.query

/-- #ADORNMENTS: the number of adorned relations `q^ρ` in the program `Π'` produced by
Algorithm 1 with `g_out` and `h_eq` (0 if `Π` is not a valid datalog program or `q` is not an
IDB predicate of `Π`). -/
def count (I : Instance) : ℕ :=
  if I.valid then ((adornments I.program).filter (fun ρ => ρ.pred = I.query)).card else 0

end Problem
