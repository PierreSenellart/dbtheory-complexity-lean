import Mathlib

/-!
# Rainworm machines: does the rainworm creep forever?

The decision problem of Lemma 20 of Gogacz–Marcinkowski, "Red Spider Meets a
Rainworm: Conjunctive Query Finite Determinacy Is Undecidable" (PODS 2016),
Section 8.1: given the instruction set `∆` of a rainworm machine, does the
rainworm creep forever, i.e. does the machine started in the initial
configuration `α η₁₁` never halt?
-/

namespace Rainworm

/-- The symbols of a rainworm machine, i.e. the letters of the words in
`(𝔄 + 𝔔)*`. Every symbol carries the name of the class it belongs to, so the
disjoint unions of the paper are built in.

Tape alphabet `𝔄 = 𝔄₀ ⊎ 𝔄₁ ⊎ {α, β₀, β₁, γ₀, γ₁, ω₀}`:
* `alpha`, `beta0`, `beta1`, `gamma0`, `gamma1`, `omega0` are the six special
  tape symbols;
* `a0 n` is the `n`-th element of `𝔄₀`, `a1 n` the `n`-th element of `𝔄₁`.

States `𝔔 = 𝔔₀^← ⊎ 𝔔₀^→ ⊎ 𝔔₁^← ⊎ 𝔔₁^→ ⊎ 𝔔_{γ₀}^→ ⊎ 𝔔_{γ₁}^→ ⊎ {η₁₁, η₀, η₁}`:
* `qL0 n ∈ 𝔔₀^←`, `qR0 n ∈ 𝔔₀^→`, `qL1 n ∈ 𝔔₁^←`, `qR1 n ∈ 𝔔₁^→`,
  `qG0 n ∈ 𝔔_{γ₀}^→`, `qG1 n ∈ 𝔔_{γ₁}^→`;
* `eta11`, `eta0`, `eta1` are the states `η₁₁, η₀, η₁`. -/
inductive RSym : Type
  | alpha | beta0 | beta1 | gamma0 | gamma1 | omega0
  | a0 (n : ℕ) | a1 (n : ℕ)
  | eta11 | eta0 | eta1
  | qL0 (n : ℕ) | qR0 (n : ℕ) | qL1 (n : ℕ) | qR1 (n : ℕ)
  | qG0 (n : ℕ) | qG1 (n : ℕ)
  deriving DecidableEq, Repr

/-- An instruction of a rainworm machine, one constructor per instruction form
`♦₁, …, ♦₈` of the paper. The arguments are the indices of the symbols
`𝔮, 𝔮', 𝔟, 𝔟'` occurring in the form (see `Instr.lhs` and `Instr.rhs`). -/
inductive Instr : Type
  /-- `♦₁ : η₁₁ ⇝ γ₁ η₀`. -/
  | d1
  /-- `♦₂ : η₀ ⇝ 𝔟 η₁`, `𝔟 ∈ 𝔄₀`. -/
  | d2 (b : ℕ)
  /-- `♦₃ : η₁ ⇝ 𝔮 ω₀`, `𝔮 ∈ 𝔔₁^←`. -/
  | d3 (q : ℕ)
  /-- `♦₄ : 𝔟' 𝔮 ⇝ 𝔮' 𝔟`, `𝔮 ∈ 𝔔₀^←`, `𝔮' ∈ 𝔔₁^←`, `𝔟 ∈ 𝔄₀`, `𝔟' ∈ 𝔄₁`. -/
  | d4 (q q' b b' : ℕ)
  /-- `♦₄' : 𝔟 𝔮' ⇝ 𝔮 𝔟'`, `𝔮 ∈ 𝔔₀^←`, `𝔮' ∈ 𝔔₁^←`, `𝔟 ∈ 𝔄₀`, `𝔟' ∈ 𝔄₁`. -/
  | d4' (q q' b b' : ℕ)
  /-- `♦₅ : γ₁ 𝔮 ⇝ β₁ 𝔮'`, `𝔮 ∈ 𝔔₀^←`, `𝔮' ∈ 𝔔_{γ₀}^→`. -/
  | d5 (q q' : ℕ)
  /-- `♦₅' : γ₀ 𝔮 ⇝ β₀ 𝔮'`, `𝔮 ∈ 𝔔₁^←`, `𝔮' ∈ 𝔔_{γ₁}^→`. -/
  | d5' (q q' : ℕ)
  /-- `♦₆ : 𝔮 𝔟 ⇝ γ₁ 𝔮'`, `𝔮 ∈ 𝔔_{γ₁}^→`, `𝔮' ∈ 𝔔₀^→`, `𝔟 ∈ 𝔄₀`. -/
  | d6 (q q' b : ℕ)
  /-- `♦₆' : 𝔮 𝔟 ⇝ γ₀ 𝔮'`, `𝔮 ∈ 𝔔_{γ₀}^→`, `𝔮' ∈ 𝔔₁^→`, `𝔟 ∈ 𝔄₁`. -/
  | d6' (q q' b : ℕ)
  /-- `♦₇ : 𝔮' 𝔟 ⇝ 𝔟' 𝔮`, `𝔮 ∈ 𝔔₀^→`, `𝔮' ∈ 𝔔₁^→`, `𝔟 ∈ 𝔄₀`, `𝔟' ∈ 𝔄₁`. -/
  | d7 (q q' b b' : ℕ)
  /-- `♦₇' : 𝔮 𝔟' ⇝ 𝔟 𝔮'`, `𝔮 ∈ 𝔔₀^→`, `𝔮' ∈ 𝔔₁^→`, `𝔟 ∈ 𝔄₀`, `𝔟' ∈ 𝔄₁`. -/
  | d7' (q q' b b' : ℕ)
  /-- `♦₈ : 𝔮 ω₀ ⇝ 𝔟 η₀`, `𝔮 ∈ 𝔔₁^→`, `𝔟 ∈ 𝔄₁`. -/
  | d8 (q b : ℕ)
  deriving DecidableEq, Repr

namespace Instr

open RSym

/-- The left hand side `𝔰` of an instruction `𝔰 ⇝ 𝔱`. -/
def lhs : Instr → List RSym
  | d1 => [eta11]
  | d2 _ => [eta0]
  | d3 _ => [eta1]
  | d4 q _ _ b' => [a1 b', qL0 q]
  | d4' _ q' b _ => [a0 b, qL1 q']
  | d5 q _ => [gamma1, qL0 q]
  | d5' q _ => [gamma0, qL1 q]
  | d6 q _ b => [qG1 q, a0 b]
  | d6' q _ b => [qG0 q, a1 b]
  | d7 _ q' b _ => [qR1 q', a0 b]
  | d7' q _ _ b' => [qR0 q, a1 b']
  | d8 q _ => [qR1 q, omega0]

/-- The right hand side `𝔱` of an instruction `𝔰 ⇝ 𝔱`. -/
def rhs : Instr → List RSym
  | d1 => [gamma1, eta0]
  | d2 b => [a0 b, eta1]
  | d3 q => [qL1 q, omega0]
  | d4 _ q' b _ => [qL1 q', a0 b]
  | d4' q _ _ b' => [qL0 q, a1 b']
  | d5 _ q' => [beta1, qG0 q']
  | d5' _ q' => [beta0, qG1 q']
  | d6 _ q' _ => [gamma1, qR0 q']
  | d6' _ q' _ => [gamma0, qR1 q']
  | d7 q _ _ b' => [a1 b', qR0 q]
  | d7' _ q' b _ => [a0 b, qR1 q']
  | d8 _ b => [a1 b, eta0]

end Instr

/-- An instance: the finite set `∆` of instructions of a rainworm machine.
The state set `𝔔` and the tape alphabet `𝔄` are those symbols that occur in
the instructions of `∆` (together with the fixed symbols `α`, `η₁₁`, … ). -/
abbrev Instance : Type := Finset Instr

/-- Size of a symbol: one unit for its class, plus the length of the binary
representation of its index for the symbols of `𝔄₀, 𝔄₁` and of the indexed
state sets. -/
def RSym.size : RSym → ℕ
  | .a0 n | .a1 n | .qL0 n | .qR0 n | .qL1 n | .qR1 n | .qG0 n | .qG1 n =>
      1 + Nat.size n
  | _ => 1

/-- Size of an instruction `𝔰 ⇝ 𝔱`: the total size of the symbols of `𝔰` and
of `𝔱`. -/
def Instr.size (i : Instr) : ℕ :=
  (i.lhs.map RSym.size).sum + (i.rhs.map RSym.size).sum

/-- Size of an instance: the total size of its instructions. -/
def size (Δ : Instance) : ℕ :=
  ∑ i ∈ Δ, i.size

/-- The requirement that `∆` be a partial function: two different instructions
of `∆` have different left hand sides. -/
def IsPartialFunction (Δ : Instance) : Prop :=
  ∀ i ∈ Δ, ∀ j ∈ Δ, i.lhs = j.lhs → i = j

/-- One computation step `𝔴 ⇝_∆ 𝔳` (Thue semi-system rewriting):
`𝔴 = 𝔴₁ 𝔰 𝔴₂` and `𝔳 = 𝔴₁ 𝔱 𝔴₂` for some instruction `𝔰 ⇝ 𝔱` of `∆`. -/
def Step (Δ : Instance) (w v : List RSym) : Prop :=
  ∃ i ∈ Δ, ∃ w₁ w₂ : List RSym, w = w₁ ++ i.lhs ++ w₂ ∧ v = w₁ ++ i.rhs ++ w₂

/-- The initial configuration `α η₁₁`. -/
def initial : List RSym := [RSym.alpha, RSym.eta11]

/-- The rainworm creeps forever: the computation of the machine with
instruction set `∆` started in `α η₁₁` never halts, i.e. there is an infinite
sequence of computation steps starting from `α η₁₁`. -/
def CreepsForever (Δ : Instance) : Prop :=
  ∃ c : ℕ → List RSym, c 0 = initial ∧ ∀ n, Step Δ (c n) (c (n + 1))

/-- Yes-instances: `∆` is a partial function (the paper's requirement on
instruction sets of rainworm machines) and the rainworm creeps forever. -/
def IsYes (Δ : Instance) : Prop :=
  IsPartialFunction Δ ∧ CreepsForever Δ

end Rainworm
