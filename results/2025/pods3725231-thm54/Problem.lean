import Mathlib

/-!
# Deciding whether a timed CEA has synchronous resets

Formalization of the decision problem of Theorem 5.4 of
"Complex Event Recognition under Time Constraints: Towards a Formal Framework
for Efficient Query Evaluation" (García, Riveros, PODS 2025):

  Input: a timed Complex Event Automaton (timed CEA) `T`.
  Question: does `T` have synchronous resets?

Positions in streams are numbered from `1`, as in the paper.
-/

namespace Problem

/-! ## Comparison operators -/

/-- The comparison symbols `=`, `<`, `≤`, `≥`, `>` used in clock conditions
(`z ∼ c`) and in basic predicates (`A ∼ a`). -/
inductive Cmp
  | eq | lt | le | ge | gt
  deriving DecidableEq

/-- `Cmp.holds op x y` means `x op y`. -/
def Cmp.holds : Cmp → ℚ → ℚ → Prop
  | .eq, x, y => x = y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .ge, x, y => x ≥ y
  | .gt, x, y => x > y

/-! ## Events and predicates (Section 2) -/

/-- An event: its type `type(e) ∈ T` (event types are natural numbers) and a
partial mapping `e : A → D` from attribute names (natural numbers) to data
values (rational numbers); `val A = none` means `A ∉ att(e)`. -/
structure Event where
  type : ℕ
  val : ℕ → Option ℚ

/-- The paper assumes that `att(e)` is finite. -/
def Event.Valid (e : Event) : Prop :=
  {A : ℕ | (e.val A).isSome}.Finite

/-- Predicates of `P`: the closure of the basic predicates under intersection
and complement (with respect to the set `E` of all events).
* `top` is the predicate `E` (written `true`);
* `typeIs R` is the predicate `P_R` of all events of type `R`;
* `attr A op num den` is the predicate `A ∼ a` (`= {e | e(A) ∼ a}`), where the
  data value is `a = num / den`;
* `inter P₁ P₂` is `P₁ ∩ P₂`;
* `compl P` is `E \ P`. -/
inductive Pred
  | top
  | typeIs (R : ℕ)
  | attr (A : ℕ) (op : Cmp) (num : ℤ) (den : ℕ)
  | inter (P₁ P₂ : Pred)
  | compl (P : Pred)

/-- `e ⊨ P`, i.e. `e ∈ P`. -/
def Pred.Sat (e : Event) : Pred → Prop
  | .top => True
  | .typeIs R => e.type = R
  | .attr A op num den => ∃ v, e.val A = some v ∧ op.holds v ((num : ℚ) / (den : ℚ))
  | .inter P₁ P₂ => Pred.Sat e P₁ ∧ Pred.Sat e P₂
  | .compl P => ¬ Pred.Sat e P

/-- All denominators of data values occurring in a predicate are nonzero. -/
def Pred.WellFormed : Pred → Prop
  | .top => True
  | .typeIs _ => True
  | .attr _ _ _ den => den ≠ 0
  | .inter P₁ P₂ => P₁.WellFormed ∧ P₂.WellFormed
  | .compl P => P.WellFormed

/-! ## Clock conditions and clock valuations (Section 4) -/

/-- Clock conditions over clocks (natural numbers):
`γ := true | z = c | z < c | z ≤ c | z ≥ c | z > c | γ ∧ γ | γ ∨ γ`,
where the constant is `c = num / den ∈ ℚ≥0`. -/
inductive ClockCond
  | top
  | atom (z : ℕ) (op : Cmp) (num den : ℕ)
  | and (γ₁ γ₂ : ClockCond)
  | or (γ₁ γ₂ : ClockCond)

/-- The clocks occurring in a clock condition. -/
def ClockCond.clocks : ClockCond → Finset ℕ
  | .top => ∅
  | .atom z _ _ _ => {z}
  | .and γ₁ γ₂ => γ₁.clocks ∪ γ₂.clocks
  | .or γ₁ γ₂ => γ₁.clocks ∪ γ₂.clocks

/-- All denominators of constants occurring in a clock condition are nonzero. -/
def ClockCond.WellFormed : ClockCond → Prop
  | .top => True
  | .atom _ _ _ den => den ≠ 0
  | .and γ₁ γ₂ => γ₁.WellFormed ∧ γ₂.WellFormed
  | .or γ₁ γ₂ => γ₁.WellFormed ∧ γ₂.WellFormed

/-- A clock valuation: a partial mapping from clocks to non-negative values;
`ν z = none` means `z ∉ dom(ν)` (the clock is not initialized). -/
abbrev Valuation := ℕ → Option ℚ

/-- The trivial clock valuation, with empty domain. -/
def Valuation.empty : Valuation := fun _ => none

/-- The update `ν + t`. -/
def Valuation.add (ν : Valuation) (t : ℚ) : Valuation := fun z => (ν z).map (· + t)

/-- The reset `reset_Z(ν)`: domain `dom(ν) ∪ Z`, value `0` on `Z`. -/
def Valuation.reset (Z : Finset ℕ) (ν : Valuation) : Valuation :=
  fun z => if z ∈ Z then some 0 else ν z

/-- The value of the expression obtained by replacing every clock `z` by `ν(z)`
in `γ` (an atom on an undefined clock evaluates to false). -/
def ClockCond.eval (ν : Valuation) : ClockCond → Prop
  | .top => True
  | .atom z op num den => ∃ v, ν z = some v ∧ op.holds v ((num : ℚ) / (den : ℚ))
  | .and γ₁ γ₂ => γ₁.eval ν ∧ γ₂.eval ν
  | .or γ₁ γ₂ => γ₁.eval ν ∨ γ₂.eval ν

/-- `ν ⊨ γ`: all clocks of `γ` are in `dom(ν)` and `γ` evaluates to true
under `ν`. -/
def ClockCond.Sat (ν : Valuation) (γ : ClockCond) : Prop :=
  (∀ z ∈ γ.clocks, (ν z).isSome) ∧ γ.eval ν

/-! ## Timed CEA -/

/-- A transition `(p, P, γ, L, Z, q) ∈ Q × P × C_Z × 2^X × 2^Z × Q`. States,
variables and clocks are natural numbers. -/
structure Transition where
  src : ℕ
  pred : Pred
  guard : ClockCond
  labels : Finset ℕ
  resets : Finset ℕ
  dst : ℕ

/-- A timed CEA `T = (Q, P, X, Z, Δ, q₀, F)` with `Q = {0, …, numStates - 1}`,
`X = {0, …, numVars - 1}`, `Z = {0, …, numClocks - 1}`, transition relation
`Δ` given by the list `trans`, initial state `init` and final states `final`.
The set of predicates `P` is the fixed set described by `Pred`. -/
structure Instance where
  numStates : ℕ
  numVars : ℕ
  numClocks : ℕ
  trans : List Transition
  init : ℕ
  final : Finset ℕ

/-- The data describe a timed CEA: `q₀ ∈ Q`, `F ⊆ Q`, and every transition
goes between states of `Q`, marks variables of `X`, resets and tests clocks of
`Z`, and uses well-formed constants. -/
def Instance.WellFormed (T : Instance) : Prop :=
  T.init < T.numStates ∧
  (∀ f ∈ T.final, f < T.numStates) ∧
  ∀ τ ∈ T.trans,
    τ.src < T.numStates ∧ τ.dst < T.numStates ∧
    τ.labels ⊆ Finset.range T.numVars ∧
    τ.resets ⊆ Finset.range T.numClocks ∧
    τ.guard.clocks ⊆ Finset.range T.numClocks ∧
    τ.guard.WellFormed ∧ τ.pred.WellFormed

/-! ## Timed streams and runs -/

/-- A timed stream `S̄ = (e₁, t₁) … (eₙ, tₙ)` of length `n`; only the values
of `e` and `t` at positions `1, …, n` are relevant. -/
structure TimedStream where
  n : ℕ
  e : ℕ → Event
  t : ℕ → ℚ

/-- Events have finitely many attributes, timestamps are in `ℚ≥0`, and
timestamps are strictly increasing. -/
def TimedStream.Valid (S : TimedStream) : Prop :=
  (∀ k, 1 ≤ k → k ≤ S.n → (S.e k).Valid ∧ 0 ≤ S.t k) ∧
  (∀ k, 1 ≤ k → k < S.n → S.t k < S.t (k + 1))

/-- The time difference `δtₖ = tₖ - tₖ₋₁`, with `δt₁ = t₁`. -/
def TimedStream.δt (S : TimedStream) (k : ℕ) : ℚ :=
  if k = 1 then S.t 1 else S.t k - S.t (k - 1)

/-- `IsRun T S i j p ν τ`: the sequence
`(pᵢ, νᵢ) --τᵢ--> (pᵢ₊₁, νᵢ₊₁) … --τⱼ--> (pⱼ₊₁, νⱼ₊₁)`
is a run of `T` over `S` from position `i` to position `j`: `pᵢ = q₀`, `νᵢ`
is the trivial valuation, and for every `k ∈ [i..j]`:
(1) `τₖ = (pₖ, Pₖ, γₖ, Lₖ, Zₖ, pₖ₊₁) ∈ Δ`, (2) `eₖ ⊨ Pₖ`,
(3) `νₖ + δtₖ ⊨ γₖ`, (4) `νₖ₊₁ = reset_{Zₖ}(νₖ + δtₖ)`.
Runs are not required to be accepting. -/
def IsRun (T : Instance) (S : TimedStream) (i j : ℕ)
    (p : ℕ → ℕ) (ν : ℕ → Valuation) (τ : ℕ → Transition) : Prop :=
  1 ≤ i ∧ i ≤ j ∧ j ≤ S.n ∧
  p i = T.init ∧ ν i = Valuation.empty ∧
  ∀ k, i ≤ k → k ≤ j →
    τ k ∈ T.trans ∧ (τ k).src = p k ∧ (τ k).dst = p (k + 1) ∧
    Pred.Sat (S.e k) (τ k).pred ∧
    ClockCond.Sat ((ν k).add (S.δt k)) (τ k).guard ∧
    ν (k + 1) = Valuation.reset (τ k).resets ((ν k).add (S.δt k))

/-- `T` has synchronous resets: for every timed stream `S̄` and every two runs
of `T` over `S̄` from position `i` to `j` with the same outputs `Lᵢ, …, Lⱼ`,
we have `Zₖ = Z'ₖ` for every `k ∈ [i..j]`. -/
def HasSynchronousResets (T : Instance) : Prop :=
  ∀ S : TimedStream, S.Valid →
  ∀ (i j : ℕ) (p p' : ℕ → ℕ) (ν ν' : ℕ → Valuation) (τ τ' : ℕ → Transition),
    IsRun T S i j p ν τ → IsRun T S i j p' ν' τ' →
    (∀ k, i ≤ k → k ≤ j → (τ k).labels = (τ' k).labels) →
    ∀ k, i ≤ k → k ≤ j → (τ k).resets = (τ' k).resets

/-- Yes-instances: well-formed timed CEA that have synchronous resets. -/
def IsYes (T : Instance) : Prop :=
  T.WellFormed ∧ HasSynchronousResets T

/-! ## Size -/

/-- Length of the binary representation of a natural number. -/
def natSize (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Length of the binary representation of an integer, with a sign bit. -/
def intSize (z : ℤ) : ℕ := natSize z.natAbs + 1

/-- Size of a predicate: as `|P|` in the paper (one per basic predicate, one per
complement, sum for intersection), plus the binary length of the numbers
in basic predicates. -/
def Pred.size : Pred → ℕ
  | .top => 1
  | .typeIs R => 1 + natSize R
  | .attr A _ num den => 1 + natSize A + intSize num + natSize den
  | .inter P₁ P₂ => 1 + P₁.size + P₂.size
  | .compl P => 1 + P.size

/-- Size of a clock condition: its number of operations, plus the binary
length of the clocks and constants in its atoms. -/
def ClockCond.size : ClockCond → ℕ
  | .top => 1
  | .atom z _ num den => 1 + natSize z + natSize num + natSize den
  | .and γ₁ γ₂ => 1 + γ₁.size + γ₂.size
  | .or γ₁ γ₂ => 1 + γ₁.size + γ₂.size

/-- Size of a transition: `|γ| + |P| + |L| + |Z|`, with each state, variable
and clock written in binary. -/
def Transition.size (τ : Transition) : ℕ :=
  natSize τ.src + natSize τ.dst + τ.pred.size + τ.guard.size +
    (τ.labels.sum natSize + 1) + (τ.resets.sum natSize + 1)

/-- Size of a timed CEA: `|Q| + |X| + |Z|` plus the sizes of all transitions,
of the initial state and of the final states. -/
def size (T : Instance) : ℕ :=
  T.numStates + T.numVars + T.numClocks + natSize T.init +
    (T.final.sum natSize + 1) + (T.trans.map Transition.size).sum

end Problem
