# Notes on `Spec.lean`

`Spec.lean` states Proposition 12 of *Learning Tree Pattern Transformations* ("Testing
whether a tree pattern transformation with interval variables transforms a tree t into a
tree t⋆ is NP-complete") as

```lean
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
```

where `Cslib.Complexity.NPComplete` is cslib-frontier's NP-completeness under
polynomial-time many-one reductions (multitape Turing machines, inputs as bit strings).
The problem itself (`Problem.Instance`, `Problem.size`, `Problem.IsYes`) comes unchanged
from `Problem.lean`. `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

### Trees: preorder token lists

A tree (`Problem.OTree α`) is serialised by `Spec.ser` as the list, in preorder, of the
tokens `(label, number of children)` of its nodes:

```
ser (node a [c₁, …, c_k]) = (a, k) :: ser c₁ ++ … ++ ser c_k
```

This list is self-delimiting: the arities say where each subtree ends. Lemmas
`ser_append_inj` and `serF_append_inj` prove this, and `ser_injective` follows from them.
A tree whose labels are encoded by `e : α ↪ List Bool` is encoded as

```
encTree e t = encList (encPair e encNat) (ser t)
```

using the library encodings from `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

* `encNat n` gives the binary digits of `n`, least significant first (`Nat.bits`). It has
  length `Nat.size n`, and `encNat 0 = []`.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`. `frame w` writes each bit `b` of `w`
  as `[true, b]` and ends with `false`, so its length is `2|w| + 1`.
* `encList e [x₁, …, x_n] = frame (e x₁) ++ … ++ frame (e x_n)`.

Choices:

* **Flat serialisation rather than nested framing.** Framing each subtree's encoding
  inside its parent's would double the length at every level, giving encodings
  exponential in the depth. The preorder token list frames each node only a constant
  number of times, so the length is linear in the size.
* **The number of children is in binary** (`encNat`), like every other number. Each node
  stores its own arity, so the arities need no separate delimiter.

### Labels

* Labels of the trees `t` and `t⋆` (natural numbers) are encoded by `encNat` (binary).
* Labels of the patterns (`Problem.PLabel`, i.e. Σ ⊎ N ⊎ T ⊎ I) are encoded by
  `encPLabel`: two tag bits for the kind (`00` label in Σ, `01` node variable,
  `10` tree variable, `11` interval variable), followed by `encNat` of the number. The
  tag has fixed length, so this is injective, and the length is `Nat.size n + 2`.

Numbers are in binary, which matches `Problem.size` (it counts `Nat.size` of each label
and variable name; see choice 8 of `Problem.NOTES.md`).

### Instances

An instance `⟨body, head, source, target⟩` is mapped by `toTuple` to the 4-tuple
`(body, head, source, target)`, and the tuple is encoded with nested `encPair`s:

```
enc i = frame (encTree encPLabel body) ++
        frame (encTree encPLabel head) ++
        frame (encTree encNat source) ++
        encTree encNat target
```

`enc` is injective because `toTuple` is injective and so are `encPair` and `encTree`.
`enc` is a computable definition: it is compiled in `scripts/CheckSpec.lean`. How it is computed
(on a budget) is described in "What changed from the previous statement" below.

Example: for body `1(Z₀)` (Σ-label 1 with one interval-variable child 0), the
serialisation is `[(sym 1, 1), (intVar 0, 0)]`.

## What changed from the previous statement

The previous statement (`previous/`) was rejected because the encoding linter
(`scripts/EncodingLint.lean`) flagged `++` and `List.length` in `Spec.ser`, and the statement
had no decoder. A preorder serialisation needs concatenation and the arities. If each subtree
were instead nested inside its parent with the library encodings, the length would be
exponential in the depth (see "Flat serialisation" below). So this statement keeps the
encoding and adds a decoder:

* **The encoding `Spec.enc` is unchanged as a function.** It sends every instance to the same
  bit string as before. Only the way it is computed changed:
  - `Spec.ser`/`Spec.serF` were a mutual recursion, which the running-time linter
    (`scripts/EncodingTimeLint.lean`) rejects. The encoder now computes the serialisation with
    `serB`. This is a recursion on a budget (`Coding.Budget.fix`) over a stack of trees still
    to be written: `serStep` writes the token `(a, k)` of the first tree `node a [c₁, …, c_k]`
    and replaces that tree by `c₁, …, c_k` on the stack. Each call spends one unit, and the
    budget is `Problem.size i + 1`. This is more than the number of nodes of every tree of `i`
    (`length_ser_le_encSize`: one node costs at least 1 in `Problem.size`).
  - `ser`/`serF` stay as the specification of the serialisation and are used only in proofs.
    The theorem `encFun_eq` proves that `encFun` (the function of `enc`) equals the previous
    encoding `encPair (encTree encPLabel) (encPair (encTree encPLabel) (encPair (encTree encNat)
    (encTree encNat))) ∘ toTuple`. Injectivity of `enc` and the length bounds are derived from
    the previous encoding through this equation.
  - The four components are combined with `encPair encBits (…)`. `encBits` is the identity
    encoding of the library, so this gives the same bits as before. The `encPair` is applied to
    the four component bit strings, which are computed by `treeBits` (= `encList (encPair e
    encNat) ∘ serB n`).
  - **The budget is written `budget Problem.size i`, where `budget sz i = sz i + 1`.** This
    form is chosen only because of the linter. Its documentation says that `Problem.size` is a
    count whose computation is not traversed. But when `Problem.size i` is written applied
    inside a definition, the linter summarises the definition `Problem.size` before reaching
    that exception. It then flags `Problem.OTree.encSize` (a well-founded recursion of the
    frozen `Problem.lean`). Passed as an argument, `Problem.size` is reached through the
    exception. `budget Problem.size i` unfolds to `Problem.size i + 1`, which the linter
    recognises as a count. The value is exactly `Problem.size i + 1`, and computing
    `Problem.size` takes linear time (one sum over the nodes), so this form hides no cost.
* **A decoder `Spec.dec` and the theorem `Spec.dec_enc`** (`dec (enc i) = some i`) were added.
  The decoder is described below.
* `Spec.lean` now also imports `Coding`.

The first linter (`scripts/EncodingLint.lean`) still flags the encoder (`HAdd.hAdd` in
`Problem.size` and `Spec.budget`, and `Coding.Budget.fix`, `Coding.Budget.run`, `Option.getD`
in `serB`), because the encoder does more than write the instance down. This is the case that
the decoder and the running-time linter handle. `scripts/EncodingTimeLint.lean` reports no flag
on either side. It accepts `serB` (encoder) and `decTree` (decoder) as recursions on a budget,
and `bitsVal` and `splitFrame` (decoder) as structural recursions.

## The decoder `Spec.dec`

`dec w` reverses the three `encPair`s: `splitFrame` reads the framed body, head and source tree
off the front of `w`, and what is left is the target tree. Each of the four words is decoded
by `decTree` with a label decoder: `decPLabel` for the patterns, `decNatLabel` for the trees. If
any step fails, `dec` returns `none`.

Auxiliary functions (all computable, without `partial`):

* `splitFrame w`: the word framed at the start of `w` and the rest (the inverse of
  `frame w ++ r`; structural recursion).
* `bitsVal`: the number with the given binary digits, least significant first (the inverse of
  `encNat`; `bitsVal (Nat.bits n) = n`).
* `decPLabel`: reads the two tag bits, then the number (the inverse of `encPLabel`).
  `decNatLabel l = some (bitsVal l)`.
* `decArity f` and `decLabel d f`: the number of children and the label of an encoded token
  `f = frame (e a) ++ encNat k`.

`decTree d x` makes three passes. Each pass is a `Coding.Budget.fix` recursion started with a
budget that the linter recognises as a count:

1. **Frames** (`framesStep`, budget `x.length + 1`). The word is split into the list `fs` of
   the words framed in it, which are the encoded tokens. There is one call per frame and one
   more.
2. **Stack parse** (`parseStep`, budget `2 * fs.length + 1`). The tokens are read from the
   right, `fs.reverse`, with a stack of trees. The state is `(toks, kids, st)`. For the token
   `f` at the head of `toks` with arity `k`, trees are moved one at a time from the stack `st`
   to `kids` until `kids` has `k` trees. Then `node f kids` is pushed. This takes `k + 1` calls
   per token, so `2 · #tokens` calls for one tree, plus the final call. The trees built are
   labelled by the encoded tokens themselves (`OTree (List Bool)`). This way, only parts of the
   input reach the arguments of recursive calls, and the decoded arity is used only in the
   test `kids.length = k`.
3. **Labels** (`labelStep`, budget `2 * fs.length + 1`). The labels of the trees are decoded
   with `decLabel d`. This takes two calls per node and one more.

The parse must leave exactly one tree on the stack, and `decTree` returns it.

Proofs (`fixAux_framesStep`, `fixAux_parseStep_pop`, `fixAux_parseStep_forest`,
`fixAux_labelStep`, `decTree_encTree`, `dec_enc`) show that each pass succeeds within its budget
on the encoding of a tree. Words that are not encodings may be rejected or decoded arbitrarily:
only `dec (enc i) = some i` is required.

The functions that are not structural recursions are written with `Coding.Budget.fix`. No
`Spec.Bound` theorem is needed. Every budget is a length of a list, or `Problem.size`, plus
constants.

## Size bounds (proved)

Both bounds are linear (degree `d = 1`). They are proved for the encoding written as before
(`encPair` of `encTree`s, lemma `length_enc`), which equals `enc` by `encFun_eq`.

* `enc_length_le` (with `c = 29`, `d = 1`): `(enc i).length ≤ 29 * (size i + 1)`.
  Each node with label `a` and `k` children contributes a token of length
  `2(2|e a| + 1 + Nat.size k) + 1`. Here `Nat.size k ≤ k`, the arities sum to fewer than
  the number of nodes, and `|e a|` is at most `w a + 2`, where `w a` is the term
  `Problem.size` charges for `a`. Lemma `length_ser_le` shows by induction
  `|encTree e t| + 2 ≤ 13 · encSize w t`. The three frames of `enc` at most double
  this length and add 3.
* `size_le_enc` (with `c = 1`, `d = 1`): `size i ≤ (enc i).length`. Each node's token is at
  least `1 + |e a| ≥ 1 + w a` bits long (lemma `encSize_le_length_ser`).

Auxiliary lemmas: `encSize_node` (the equation of `OTree.encSize` with the `attach`
removed), `length_token`, `length_encPLabel`, `length_encNat`, `length_enc`.

## Dependencies

`Spec.lean` imports `Problem`, `Coding`,
`CslibFrontier.Computability.Complexity.Reduction` (for `NPComplete`) and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits` (for `encNat`,
`encPair`, `encList`, `frame`). No axioms are added and no `sorry` is used. `MainStatement`,
`enc_length_le`, `size_le_enc` and `dec_enc` use only `propext`, `Classical.choice` and `Quot.sound`.
