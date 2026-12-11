# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.3 of *Complexity of Evaluating GQL Queries* ("The data
complexity of the evaluation problem for restrictor-free GQL queries is NL-complete") as
`MainStatement`. It fixes a bit-string encoding `Spec.enc` of `Problem.Instance` and proves that
the encoding length and `Problem.size` are polynomially related. Here the relation is linear.

## The statement

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
```

* `NL enc` (`CslibFrontier.Computability.Complexity.Classes.LogSpace`) is the class of problems
  decided by one nondeterministic multitape machine with a binary alphabet within space
  `c * (log₂ n + 1)` on encodings of length `n`. Every branch halts, the read-only input is not
  charged, and acceptance means some branch halts with output `[true]`.
* `LogSpaceHard NL enc B` says that every problem in `NL`, under any encoding of its instances,
  reduces to `B` by a many-one reduction computable in logarithmic space.
* The first conjunct is membership: for every fixed well-formed restrictor-free query `q`, its
  evaluation problem is in `NL`. The second conjunct is hardness: some fixed query has an
  NL-hard evaluation problem. This is the data-complexity reading of "NL-complete", where the
  query is the fixed part `Problem.Param` and the graph and tuple are the input.

## The encoding `Spec.enc`

The encoding is built only from the library's standard combinators in `Turing.MultiTapeTM`, so
library machines and certificates can work with it as they are:

| Component | Encoding | Library combinator |
|---|---|---|
| natural number `n` (identifiers, keys, labels, property values) | binary digits of `n`, least significant first (`0` is the empty word) | `encNat` (`Nat.bits`) |
| graph object `Obj` | tag bit `false` (node) or `true` (edge), then the identifier | `encSum encNat encNat`, through `objToSum : Obj ↪ ℕ ⊕ ℕ` |
| value `Value` | tag `false` (node), `true false` (edge) or `true true` (property value), then the number | `encSum encNat (encSum encNat encNat)`, through `valueToSum` |
| pair `(a, b)` | `frame (enc a) ++ enc b` | `encPair` |
| triple `(a, b, c)` | the pair `(a, (b, c))` | nested `encPair` |
| list `[a₁, …, aₖ]` | `frame (enc a₁) ++ ⋯ ++ frame (enc aₖ)` | `encList` |
| edge entry `(e, src, tgt)` | triple of numbers | `encEdge` |
| property entry `(o, k, v)` | triple (object, number, number) | `encProp` |
| label entry `(o, ℓ)` | pair (object, number) | `encLabel` |
| graph | the tuple `(nodes, (edges, (props, labels)))` of lists | `encGraph`, through `graphToTuple` |
| instance | the pair `(graph, tuple)`, the tuple being a list of values | `enc`, through `instanceToPair` |

`frame w` writes each bit `b` of `w` as the two bits `true b` and ends with `false`. So every
framed word is self-delimiting. Each list entry and each component is framed, except the last
component of a pair. A reader therefore finds the boundaries of every number, entry and list
by a left-to-right scan with a constant amount of state.

### Choices made

1. **Binary numbers.** Following `Problem.size` (choice 13 of `Problem.NOTES.md`), numbers are
   encoded in binary, not unary. `encNat` is little-endian and encodes `0` as the empty word.
   Since every number is framed, this is unambiguous.
2. **Sorts of objects and values.** The sum tags keep the encoding injective across the
   disjoint sorts. Node and edge identifiers are both natural numbers, and only the tag tells
   them apart. The value tags are the nested `encSum` tags (one bit for a node, two bits for an
   edge or property value). This matches the one/two tag bits counted by `Obj.size` and
   `Value.size`.
3. **Field order.** The graph's fields appear in the order they are declared in
   `Problem.Graph` (`nodes`, `edges`, `props`, `labels`), and the graph comes before the tuple.
   Inside each entry the components keep the order of the tuple types in `Problem.lean`.
4. **Lists kept as given.** Repetitions and the order of the list entries are encoded
   verbatim. The encoding is injective on `Problem.Instance`, which is a type of lists. It is
   not a type of sets, so two instances that describe the same graph with differently ordered
   lists get different encodings, and both are instances of the problem.
5. **No validity promise.** The encoding is a total injection on all instances, including
   ill-formed graphs (dangling edges, non-functional `prop`, etc.) and tuples of the wrong
   length. These are no-instances by `Problem.IsYes`, as `Problem.NOTES.md` describes. Bit
   strings that are not in the image of `enc` are not instances. The definitions of `NL` and
   `LogSpaceHard` only consider encoded instances.
6. **Computability.** `enc` and all of its parts are ordinary computable definitions.
   `scripts/CheckSpec.lean` compiles a function that calls `Spec.enc`.

## Size bounds

The lemmas show, for every instance `i`,

* `(enc i).length ≤ 27 * (Problem.size i + 1)` (`enc_length_le`, with `c = 27`, `d = 1`);
* `Problem.size i ≤ 2 * ((enc i).length + 1)` (`size_le_enc`, with `c = 2`, `d = 1`).

They rest on these facts:

* `(encNat n).length = Nat.size n`, and `Nat.size n ≤ Problem.bits n ≤ Nat.size n + 1`. Here
  `Problem.bits n = log₂ n + 1`, and `0` is the only number where the two differ.
* For each kind of list entry `a`, the framed entry length `2 * |enc a| + 1` is at most
  5 times the summand that `Problem.size` charges for `a`. In the other direction, that summand
  is at most twice the framed entry length (`encList_bounds`, `all_bounds`).
* The framing of the graph's components and of the graph itself at most quadruples these
  lengths and adds a constant (`length_enc`).

## Auxiliary declarations

`Spec.objToSum`, `Spec.valueToSum`, `Spec.graphToTuple` and `Spec.instanceToPair` are the
injections into the types that the library combinators encode. `Spec.encObj`, `Spec.encValue`,
`Spec.encEdge`, `Spec.encProp`, `Spec.encLabel` and `Spec.encGraph` are the component encodings.
The remaining lemmas (`length_encList`, `length_encNat_le`, `bits_le_length_encNat`,
`length_encObj`, `length_encValue`, `encList_bounds`, `length_enc`, `all_bounds`) are length
computations used by the two size bounds.
