import Mathlib

/-!
# The answering problem for the query `(π_M, G)` (Artale, Gnatenko, Ryzhikov, Zakharyaschev)

For a 2-counter machine `M` that does not halt (Section 3, (15)–(16)), the paper constructs a
linear monadic temporal datalog query `(π_M, G)` (rules (17)–(25)).  The decision problem is the
answering problem of this query in data complexity (Section 2.1): given a temporal database `D`
over the EDB schema `{T, U₁, U₂}`, an object `d ∈ Δ_D` and a timestamp `ℓ ∈ tem(D)`, decide
whether `⟨d, ℓ⟩` is a certain answer to `(π_M, G)` over `D`, i.e. whether `D, π_M, ℓ ⊨ G(d)`.
-/

namespace Problem

/-! ## 2-counter machines (Section 3, (15) and (16)) -/

/-- The result of a zero-test on a counter: `0` or `+`. -/
inductive Sign
  | zero
  | pos
  deriving DecidableEq, Repr

/-- A counter update in `{-1, 0, 1}`. -/
inductive Delta
  | dec
  | stay
  | inc
  deriving DecidableEq, Repr

/-- The integer value of a counter update. -/
def Delta.toInt : Delta → ℤ
  | .dec => -1
  | .stay => 0
  | .inc => 1

/-- A 2-counter machine with states `s₀, …, sₙ` (encoded as `Fin (n + 1)`, the initial state
`s₀` being `0`) and the partial transition function
`Θ : S × {0,+} × {0,+} → S × {-1,0,1} × {-1,0,1}` (undefined values are `none`). -/
structure TwoCounterMachine where
  n : ℕ
  Θ : Fin (n + 1) → Sign → Sign → Option (Fin (n + 1) × Delta × Delta)

namespace TwoCounterMachine

/-- `sgn(0) = 0` and `sgn(k) = +` for `k > 0`. -/
def sgn (k : ℤ) : Sign := if k = 0 then .zero else .pos

/-- A configuration `(s, a, b)` of a machine. -/
structure Config (M : TwoCounterMachine) where
  state : Fin (M.n + 1)
  a : ℤ
  b : ℤ

/-- One transition: `Θ(s, sgn a, sgn b) = (s', ε₁, ε₂)` leads from `(s, a, b)` to
`(s', a + ε₁, b + ε₂)`; `none` when `Θ(s, sgn a, sgn b)` is undefined. -/
def step (M : TwoCounterMachine) (c : M.Config) : Option M.Config :=
  match M.Θ c.state (sgn c.a) (sgn c.b) with
  | none => none
  | some (s', e₁, e₂) => some ⟨s', c.a + e₁.toInt, c.b + e₂.toInt⟩

/-- The `m`-th configuration of the computation of `M` started in `(s₀, 0, 0)`, if the
computation has at least `m` steps. -/
def run (M : TwoCounterMachine) : ℕ → Option M.Config
  | 0 => some ⟨0, 0, 0⟩
  | m + 1 => (M.run m).bind M.step

/-- The paper's standing assumption that `Θ` is such that `aᵢ, bᵢ ≥ 0` for all `i` along the
computation of `M`. -/
def CountersNonneg (M : TwoCounterMachine) : Prop :=
  ∀ m c, M.run m = some c → 0 ≤ c.a ∧ 0 ≤ c.b

/-- `M` halts: the computation reaches a configuration `(sₘ, aₘ, bₘ)` at which
`Θ(sₘ, sgn aₘ, sgn bₘ)` is undefined. -/
def Halts (M : TwoCounterMachine) : Prop :=
  ∃ m c, M.run m = some c ∧ M.step c = none

end TwoCounterMachine

/-! ## Temporal databases over the schema `Σ = {T, U₁, U₂}` -/

/-- The two counters (indices `c ∈ {1, 2}`). -/
inductive Counter
  | one
  | two
  deriving DecidableEq, Repr

/-- The EDB relation symbols `T`, `U₁`, `U₂`, all binary. -/
inductive EDB
  | T
  | U (c : Counter)
  deriving DecidableEq, Repr

/-- A ground atom `R(d₁, d₂)` with `R ∈ {T, U₁, U₂}`; objects are natural numbers. -/
structure Fact where
  rel : EDB
  arg₁ : ℕ
  arg₂ : ℕ
  deriving DecidableEq, Repr

/-- An input of the answering problem: a temporal database `D = ⟨D_l, …, D_r⟩` given by its
first timestamp `l = start` and the list of its slices `D_l, …, D_r` (so
`r = start + slices.length - 1`), together with the queried object `obj` and the queried
timestamp `time`. -/
structure Instance where
  start : ℤ
  slices : List (List Fact)
  obj : ℕ
  time : ℤ
  deriving DecidableEq, Repr

namespace Instance

/-- `R(d₁, d₂) ∈ D_ℓ`; slices outside `tem(D)` are empty. -/
def HasFact (D : Instance) (ℓ : ℤ) (f : Fact) : Prop :=
  ∃ i : ℕ, D.start + (i : ℤ) = ℓ ∧ ∃ s ∈ D.slices[i]?, f ∈ s

/-- `d ∈ Δ_D`: the object `d` occurs in some slice of `D`. -/
def InDomain (D : Instance) (d : ℕ) : Prop :=
  ∃ s ∈ D.slices, ∃ f ∈ s, f.arg₁ = d ∨ f.arg₂ = d

/-- `ℓ ∈ tem(D) = [l, r]`. -/
def InTem (D : Instance) (ℓ : ℤ) : Prop :=
  D.start ≤ ℓ ∧ ℓ < D.start + (D.slices.length : ℤ)

end Instance

/-! ## Syntax and semantics of monadic temporal datalog over `{T, U₁, U₂}` -/

/-- The IDB relation symbols of `π_M` (all unary): `Sᵢ` for each state `sᵢ`, `RV`,
`NE_c^ε` for `c ∈ {1, 2}` and `ε ∈ {-1, 0, 1}`, and the goal `G`. -/
inductive IDB (n : ℕ)
  | S (i : Fin (n + 1))
  | RV
  | NE (c : Counter) (ε : Delta)
  | G
  deriving DecidableEq, Repr

/-- The variables used in the rules of `π_M`. -/
inductive Var
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- The temporal operators `⃝`, `⃝⁻`, `♢`, `♢⁻`. -/
inductive TOp
  | next
  | prev
  | dia
  | diaPast
  deriving DecidableEq, Repr

/-- Rule bodies (temporal CQ bodies, grammar (5)): EDB atoms `R(V, W)`, IDB atoms `P(V)`,
conjunctions, and temporal operators applied to bodies. -/
inductive Body (n : ℕ)
  | edb (R : EDB) (x y : Var)
  | idb (P : IDB n) (x : Var)
  | and (φ ψ : Body n)
  | op (o : TOp) (φ : Body n)
  deriving DecidableEq, Repr

/-- A monadic rule `P(V) ← body`. -/
structure Rule (n : ℕ) where
  head : IDB n
  headVar : Var
  body : Body n
  deriving DecidableEq, Repr

/-- `E, ℓ ⊨ φ(ν)` for the enrichment `E` of `D` whose IDB atoms are given by `I`
(`I P ℓ d` means `P(d) ∈ E_ℓ`), following (6)–(9). -/
def Body.Holds {n : ℕ} (D : Instance) (I : IDB n → ℤ → ℕ → Prop) (ν : Var → ℕ) :
    Body n → ℤ → Prop
  | .edb R x y, ℓ => D.HasFact ℓ ⟨R, ν x, ν y⟩
  | .idb P x, ℓ => I P ℓ (ν x)
  | .and φ ψ, ℓ => φ.Holds D I ν ℓ ∧ ψ.Holds D I ν ℓ
  | .op .next φ, ℓ => φ.Holds D I ν (ℓ + 1)
  | .op .prev φ, ℓ => φ.Holds D I ν (ℓ - 1)
  | .op .dia φ, ℓ => ∃ ℓ' : ℤ, ℓ < ℓ' ∧ φ.Holds D I ν ℓ'
  | .op .diaPast φ, ℓ => ∃ ℓ' : ℤ, ℓ' < ℓ ∧ φ.Holds D I ν ℓ'

/-- `E` (the enrichment of `D` with IDB part `I`) is a model of the program `prog` and `D`:
its domain is `Δ_D`, and every rule holds at every `ℓ ∈ ℤ` for every assignment of objects of
`Δ_D` to the variables. -/
def IsModel {n : ℕ} (prog : List (Rule n)) (D : Instance) (I : IDB n → ℤ → ℕ → Prop) : Prop :=
  (∀ P ℓ d, I P ℓ d → D.InDomain d) ∧
  ∀ r ∈ prog, ∀ ν : Var → ℕ, (∀ v, D.InDomain (ν v)) →
    ∀ ℓ : ℤ, r.body.Holds D I ν ℓ → I r.head ℓ (ν r.headVar)

/-- `D, π, ℓ ⊨ P(d)`: `P(d)` holds at `ℓ` in every model of `π` and `D`. -/
def Entails {n : ℕ} (prog : List (Rule n)) (D : Instance) (ℓ : ℤ) (P : IDB n) (d : ℕ) : Prop :=
  ∀ I : IDB n → ℤ → ℕ → Prop, IsModel prog D I → I P ℓ d

/-! ## The program `π_M` (rules (17)–(25)) -/

section Program

variable {n : ℕ}

open Body Var

/-- `♢^α φ`: `φ` if `α = 0`, and `♢φ` if `α = +`. -/
def diaIf : Sign → Body n → Body n
  | .zero, φ => φ
  | .pos, φ => .op .dia φ

/-- The two bodies `φ ∧ ψ` and `♢φ ∧ ψ` replacing a body `♢*φ ∧ ψ`, where
`♢*φ ≡ ♢φ ∨ φ`. -/
def diaStarAnd (φ ψ : Body n) : List (Body n) :=
  [.and φ ψ, .and (.op .dia φ) ψ]

/-- `U₁` or `U₂`. -/
def U (c : Counter) : EDB := .U c

/-- Rules (17): `Sᵢ(X) ← ♢*RV(X)` for `0 ≤ i ≤ n`, written as `Sᵢ(X) ← RV(X)` and
`Sᵢ(X) ← ♢RV(X)`. -/
def rules17Left (n : ℕ) : List (Rule n) :=
  (List.finRange (n + 1)).flatMap fun i =>
    [⟨.S i, X, idb .RV X⟩, ⟨.S i, X, op .dia (idb .RV X)⟩]

/-- Rules (17, right) and (18): `RV(X) ← R(X, Y) ∧ ♢R(X, Z)` for `R ∈ {T, U₁, U₂}`. -/
def rulesRV (n : ℕ) : List (Rule n) :=
  [EDB.T, U .one, U .two].map fun R =>
    ⟨.RV, X, .and (edb R X Y) (op .dia (edb R X Z))⟩

/-- Rules (19)–(22) for counter `c`. -/
def rulesNE (n : ℕ) (c : Counter) : List (Rule n) :=
  [ ⟨.NE c .dec, Y, .and (edb (U c) Y Z) (edb (U c) X Y)⟩,
    ⟨.NE c .dec, Y, .and (edb (U c) Y Z) (op .dia (op .dia (edb (U c) X Y)))⟩,
    ⟨.NE c .dec, Y, .and (edb (U c) X Y) (op .dia (edb (U c) Y Z))⟩,
    ⟨.NE c .inc, Y, .and (edb (U c) Y Z) (edb (U c) X Y)⟩,
    ⟨.NE c .inc, Y, .and (edb (U c) Y Z) (op .dia (edb (U c) X Y))⟩,
    ⟨.NE c .inc, Y, .and (edb (U c) X Y) (op .dia (op .dia (edb (U c) Y Z)))⟩,
    ⟨.NE c .stay, Y, .and (edb (U c) Y Z) (op .dia (edb (U c) X Y))⟩,
    ⟨.NE c .stay, Y, .and (edb (U c) X Y) (op .dia (edb (U c) Y Z))⟩ ]

/-- All signs `{0, +}`. -/
def allSigns : List Sign := [.zero, .pos]

/-- All counter updates `{-1, 0, 1}`. -/
def allDeltas : List Delta := [.dec, .stay, .inc]

/-- The pairs `(ε₁, ε₂)` for which rules (23) are generated for `(sᵢ, α, β)`: the pair given
by `Θ(sᵢ, α, β) = (sⱼ, ε₁, ε₂)`, and all pairs when `Θ(sᵢ, α, β)` is undefined. -/
def violationPairs (M : TwoCounterMachine) (i : Fin (M.n + 1)) (α β : Sign) :
    List (Delta × Delta) :=
  match M.Θ i α β with
  | some (_, e₁, e₂) => [(e₁, e₂)]
  | none => allDeltas.flatMap fun e₁ => allDeltas.map fun e₂ => (e₁, e₂)

/-- Rules (23): `Sᵢ(X) ← ♢*NE₁^{ε₁}(Y) ∧ ♢^α U₁(X, Y)` and
`Sᵢ(X) ← ♢*NE₂^{ε₂}(Y) ∧ ♢^β U₂(X, Y)` (each `♢*` rule written as two rules). -/
def rules23 (M : TwoCounterMachine) : List (Rule M.n) :=
  (List.finRange (M.n + 1)).flatMap fun i =>
    allSigns.flatMap fun α => allSigns.flatMap fun β =>
      (violationPairs M i α β).flatMap fun (e₁, e₂) =>
        ((diaStarAnd (idb (.NE .one e₁) Y) (diaIf α (edb (U .one) X Y))).map
            fun b => (⟨.S i, X, b⟩ : Rule M.n)) ++
        ((diaStarAnd (idb (.NE .two e₂) Y) (diaIf β (edb (U .two) X Y))).map
            fun b => (⟨.S i, X, b⟩ : Rule M.n))

/-- Rules (24): `Sᵢ(X) ← T(X, Y) ∧ ♢^α U₁(X, Y) ∧ ♢^β U₂(X, Y) ∧ Sⱼ(Y)` for each transition
`Θ(sᵢ, α, β) = (sⱼ, ε₁, ε₂)`. -/
def rules24 (M : TwoCounterMachine) : List (Rule M.n) :=
  (List.finRange (M.n + 1)).flatMap fun i =>
    allSigns.flatMap fun α => allSigns.flatMap fun β =>
      match M.Θ i α β with
      | some (j, _, _) =>
          [⟨.S i, X, .and (edb .T X Y) (.and (diaIf α (edb (U .one) X Y))
              (.and (diaIf β (edb (U .two) X Y)) (idb (.S j) Y)))⟩]
      | none => []

/-- Rule (25): `G(X) ← S₀(X) ∧ U₁(X, Y) ∧ U₂(X, Y)`. -/
def rule25 (n : ℕ) : Rule n :=
  ⟨.G, X, .and (idb (.S 0) X) (.and (edb (U .one) X Y) (edb (U .two) X Y))⟩

/-- The program `π_M`. -/
def piM (M : TwoCounterMachine) : List (Rule M.n) :=
  rules17Left M.n ++ rulesRV M.n ++ rulesNE M.n .one ++ rulesNE M.n .two ++
    rules23 M ++ rules24 M ++ [rule25 M.n]

end Program

/-! ## The decision problems -/

/-- The fixed part: a 2-counter machine `M` (with counters staying non-negative along its
computation, as assumed in the paper) that does not halt. -/
def Param : Type :=
  {M : TwoCounterMachine // M.CountersNonneg ∧ ¬ M.Halts}

/-- Binary length of a natural number (`0` has length `1`). -/
def natBits (k : ℕ) : ℕ := max 1 (Nat.size k)

/-- Binary length of an integer: a sign bit plus the binary length of its absolute value. -/
def intBits (z : ℤ) : ℕ := 1 + natBits z.natAbs

/-- Size of a ground atom: one symbol for the relation plus its two objects in binary. -/
def factSize (f : Fact) : ℕ := 1 + natBits f.arg₁ + natBits f.arg₂

/-- Size of an instance: the first timestamp, one symbol per slice plus the sizes of its atoms,
the queried object and the queried timestamp. -/
def size (D : Instance) : ℕ :=
  intBits D.start + (D.slices.map fun s => 1 + (s.map factSize).sum).sum +
    natBits D.obj + intBits D.time

/-- The yes-instances for the machine `M`: the input is a temporal database (`l < r`), the
queried object belongs to `Δ_D`, the queried timestamp belongs to `tem(D)`, and
`D, π_M, ℓ ⊨ G(d)`. -/
def IsYes (M : Param) (D : Instance) : Prop :=
  2 ≤ D.slices.length ∧ D.InTem D.time ∧ D.InDomain D.obj ∧
    Entails (piM M.1) D D.time .G D.obj

end Problem
