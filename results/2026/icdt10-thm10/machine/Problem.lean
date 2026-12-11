import Mathlib

/-!
# The decision problem `Schedulability`

Baccaert, Vandevoort, Ketsman, "Bounding the Makespan of Transaction Schedules"
(ICDT 2026), Section 2 (definitions) and Section 4 (problem `Schedulability`, Theorem 10).
-/

namespace Problem

/-- The type of an operation: a read `R` or a write `W`. -/
inductive OpType
  | R
  | W
  deriving DecidableEq, Repr

/-- An operation: its type and the object it is on. Objects of the infinite set `O`
are represented by natural numbers. -/
structure Operation where
  type : OpType
  obj : ℕ
  deriving DecidableEq, Repr

/-- A transaction is a finite sequence of operations `o₁ o₂ … o_ℓ`. -/
abbrev Transaction := List Operation

/-- An instance of `Schedulability`: a set of transactions `T`, given as a list whose
positions serve as the unique transaction ids, and a bound `k ∈ ℕ₀`. -/
structure Instance where
  txns : List Transaction
  k : ℕ
  deriving DecidableEq, Repr

/-! ### Operations of a transaction set

An operation of the transaction set is identified by its position `(i, j)`: the `j`-th
operation (0-based) of the `i`-th transaction (0-based). -/

/-- The operation at position `p = (i, j)`, if it exists. -/
def opAt (T : List Transaction) (p : ℕ × ℕ) : Option Operation :=
  (T[p.1]?).bind (fun t => t[p.2]?)

/-- `p` is the position of an operation of some transaction in `T`
(i.e. `p` belongs to the set `O_s` of the paper). -/
def IsOp (T : List Transaction) (p : ℕ × ℕ) : Prop :=
  (opAt T p).isSome

/-- The list of all operation positions of `T`. -/
def ops (T : List Transaction) : List (ℕ × ℕ) :=
  (List.range T.length).flatMap
    (fun i => (List.range (T[i]?.getD []).length).map (fun j => (i, j)))

/-- Two operations are conflicting if they are from different transactions, are on the
same object, and at least one of them is a write. -/
def Conflicting (T : List Transaction) (p q : ℕ × ℕ) : Prop :=
  p.1 ≠ q.1 ∧ ∃ o o' : Operation, opAt T p = some o ∧ opAt T q = some o' ∧
    o.obj = o'.obj ∧ (o.type = OpType.W ∨ o'.type = OpType.W)

/-- Well-formedness assumption of the paper: each transaction reads each object at most
once and writes each object at most once, i.e. no transaction contains the same
(type, object) operation twice. -/
def WellFormed (T : List Transaction) : Prop :=
  ∀ t ∈ T, t.Nodup

/-! ### Schedules -/

/-- A schedule assigns a time `s(o) ∈ ℕ₀` to every operation; only its values on operation
positions of `T` are relevant. -/
abbrev Schedule := ℕ × ℕ → ℕ

/-- The two properties every schedule considered in the paper must have:
(1) the order of operations within each transaction is preserved strictly;
(2) conflicting operations are not executed at the same time. -/
def IsSchedule (T : List Transaction) (s : Schedule) : Prop :=
  (∀ p q, IsOp T p → IsOp T q → p.1 = q.1 → p.2 < q.2 → s p < s q) ∧
  (∀ p q, Conflicting T p q → s p < s q ∨ s q < s p)

/-- A schedule is serial if it has no concurrent operations and is non-interleaving. -/
def IsSerial (T : List Transaction) (s : Schedule) : Prop :=
  IsSchedule T s ∧
  -- no concurrent operations
  (∀ p q, IsOp T p → IsOp T q → p ≠ q → s p < s q ∨ s q < s p) ∧
  -- non-interleaving
  (∀ p p' q, IsOp T p → IsOp T p' → IsOp T q → p.1 = p'.1 → p ≠ p' → q.1 ≠ p.1 →
      s p < s p' → ¬ (s p < s q ∧ s q < s p'))

/-- `o →ₛ p`: `p` depends on `o` in `s` (they conflict and `s(o) < s(p)`). -/
def DependsOn (T : List Transaction) (s : Schedule) (p q : ℕ × ℕ) : Prop :=
  Conflicting T p q ∧ s p < s q

/-- Definition 3: conflict equivalence of two schedules. -/
def ConflictEquivalent (T : List Transaction) (s₁ s₂ : Schedule) : Prop :=
  ∀ p q, Conflicting T p q → (DependsOn T s₁ p q ↔ DependsOn T s₂ p q)

/-- Definition 3: a schedule is conflict serializable if it is conflict equivalent to some
serial schedule. -/
def ConflictSerializable (T : List Transaction) (s : Schedule) : Prop :=
  ∃ s₃ : Schedule, IsSerial T s₃ ∧ ConflictEquivalent T s s₃

/-- The makespan `span(s) = max {s(o) + 1 | o ∈ T, T ∈ T}` (taken to be `0` when there
are no operations). -/
def span (T : List Transaction) (s : Schedule) : ℕ :=
  ((ops T).map (fun p => s p + 1)).foldr max 0

/-! ### The problem -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an instance: one unit per transaction and per operation, plus the binary
length of every object name and of the bound `k`. -/
def size (I : Instance) : ℕ :=
  bitLength I.k +
    (I.txns.map (fun t => 1 + (t.map (fun o => 1 + bitLength o.obj)).sum)).sum

/-- `Schedulability`: the transaction set satisfies the paper's standing assumption
(`WellFormed`), and there is a conflict serializable schedule `s` for it with
`span(s) ≤ k`. -/
def IsYes (I : Instance) : Prop :=
  WellFormed I.txns ∧
  ∃ s : Schedule, IsSchedule I.txns s ∧ ConflictSerializable I.txns s ∧
    span I.txns s ≤ I.k

end Problem
