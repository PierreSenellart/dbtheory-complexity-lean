# Notes on `Problem.lean`: Schedulability (Theorem 10)

Paper: Baccaert, Vandevoort, Ketsman, *Bounding the Makespan of Transaction Schedules*,
ICDT 2026. Theorem 10 is about the decision problem **Schedulability** (Section 4):

> input: a set of transactions T and positive integer k ∈ N0.
> output: true if a serializable schedule s for T with span(s) ≤ k exists; false otherwise.

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `OpType` | the operation types `{R, W}` (Section 2) |
| `Operation` | an operation `o` with `type(o)` and `obj(o) ∈ O` (Section 2) |
| `Transaction` | a transaction `T = o1 o2 … oℓ`, a sequence of operations (Section 2) |
| `Instance` | the input of Schedulability: a set of transactions and `k ∈ N0` (Section 4) |
| `opAt`, `IsOp`, `ops` | the operations `T[i]` of transactions and the set `O_s` of all operations of transactions in the set (Section 2, Definition 1) |
| `Conflicting` | conflicting operations: from different transactions, same object, at least one is a write (Section 2) |
| `WellFormed` | the standing assumption that every transaction reads each object at most once and writes each object at most once (Section 2) |
| `Schedule` | Definition 1: a function `s : O_s → N0` |
| `IsSchedule` | the two properties every schedule is required to have from then on: (1) `o <_T p ⇒ s(o) < s(p)`; (2) conflicting operations get different times (Section 2) |
| `IsSerial` | serial schedule: no concurrent operations and non-interleaving (Section 2) |
| `DependsOn` | `o →_s p`: `o` conflicts with `p` and `s(o) < s(p)` (Section 2) |
| `ConflictEquivalent`, `ConflictSerializable` | Definition 3 (conflict equivalence, conflict serializability) |
| `span` | the makespan `span(s) = max {s(o) + 1 | o ∈ T, T ∈ T}` (Section 2) |
| `size` | instance size (not defined in the paper; see below) |
| `IsYes` | the yes-instances of Schedulability (Section 4) |

"Serializable" in the problem statement means conflict serializable (Definition 3, the only
notion of serializability the paper defines). It is formalized directly by Definition 3
(existence of a conflict-equivalent serial schedule), not through the conflict-graph
characterization of Theorem 4.

## Modeling choices

- **Objects.** The infinite object set `O` is represented by `ℕ`; an object is a natural
  number name.
- **Set of transactions with unique ids.** The paper assumes every transaction in the set
  has a unique id. The set is given as a list; the list position is the id. Two
  transactions with the same operation sequence at different positions are therefore
  distinct transactions (as distinct ids make them in the paper). The order of the list
  plays no role in `IsYes`.
- **Operations as positions.** An operation is identified by its position `(i, j)`
  (transaction `i`, `j`-th operation, both 0-based). A schedule is modeled as a total
  function `ℕ × ℕ → ℕ`; only its values on actual operation positions matter in every
  definition (all conditions are restricted to positions satisfying `IsOp`/`Conflicting`,
  and `span` only reads values on `ops`).
- **Read/write-at-most-once assumption.** The paper "assumes" that each transaction reads
  each object at most once and writes each object at most once. This is an input
  restriction, so it is placed in `IsYes` (`WellFormed`): an instance violating it is a
  no-instance. With operations being (type, object) pairs, the assumption is exactly
  that each transaction's list of operations has no duplicates.
- **The bound k.** The paper writes "positive integer k ∈ N0", and defines N0 to include 0.
  We take `k : ℕ` (0 allowed). With `k = 0` the instance is a yes-instance iff it is
  well-formed and has no operation at all.
- **Empty transactions / empty set.** The paper does not exclude transactions with zero
  operations or an empty transaction set; both are allowed. When there are no operations,
  the maximum in `span` is over the empty set and is taken to be `0`.
- **Serial schedules.** A serial schedule must, like every schedule in the paper, satisfy
  properties (1) and (2) (`IsSerial` includes `IsSchedule`). The non-interleaving condition
  is stated for different operations `o, p` of one transaction with `s(o) < s(p)` and any
  operation `q` of a different transaction, as in the paper.
- **Conflict equivalence.** "`o →_{s1} p` implies `o →_{s2} p` and vice versa, for all
  conflicting `o, p`" is formalized as an equivalence for every ordered pair of
  conflicting operations.
- **Size.** The paper does not define the size of an instance. We use a standard encoding:
  one unit per transaction and per operation (covering the operation type), plus the
  binary length of each object name and of `k` (`bitLength n = ⌊log₂ n⌋ + 1`, with
  `bitLength 0 = 1`). `k` is not given in unary in the paper, so it is counted in binary.
