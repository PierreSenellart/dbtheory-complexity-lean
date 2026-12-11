# Notes on `Spec.lean`

`Spec.lean` states Proposition 3.10 of *Minimizing Conjunctive Regular Path
Queries* (“Testing whether a (U)CRPQ is strongly minimal is ExpSpace-hard”) for
the two problems of `Problem.lean` (`Param.crpq` and `Param.ucrpq`). It does so
with the library's encoding/decoding machinery: a relational vocabulary
`Spec.L q`, a problem `Spec.problem q` on finite structures, a first-order
well-formedness sentence `Spec.wfSentence q`, an encoding `Spec.encoding q` of
concrete queries that is faithful (`Spec.faithful q`), and a computable
decoding `Spec.decoding q` of well-formed structures. The statement is

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)

Everything except `MainStatement` is proved, with only the standard axioms.

## The two parameters share everything but the question

The vocabulary, the encoding, the well-formedness sentence and the decoder do
not depend on `q`: an instance is a `UCRPQData` for both values of the fixed
part (as in `Problem.lean`). Only the yes-instances differ: `Spec.problem q`
asks `Problem.IsYes q` of the query the structure reads to, so for
`Param.crpq` a query with more than one disjunct is a no-instance, exactly as
in `Problem.IsYes`.

## The encoding

### Token string

A query is first written as a string of tokens (`Spec.Tok`, `Spec.ser`):

| Data | Tokens |
|---|---|
| number `n` | `num n` (one token) |
| list of numbers (output tuple, initial states, final states) | its numbers, then `close` |
| transition `(p, a, r)` | `item, num p, num a, num r` |
| NFA | initial states, final states, transitions, then `close` |
| atom `x —A→ y` | `item, num x`, the NFA `A`, then `num y` |
| CRPQ | output tuple, atoms, then `close` |
| UCRPQ | disjuncts, then `stop` |

Every list keeps its order and its repetitions: each occurrence of an atom, a
disjunct, a transition or a list entry has its own tokens. This matters for the
semantics: `‖Γ‖_at` counts atoms *as written*, so repeated atoms count, and for
`Param.crpq` the number of disjuncts (repetitions included) must be one. The
output tuple is ordered and may repeat variables. The order of atoms,
transitions, initial and final states is kept too, so that a query is
recovered exactly (`Spec.parse_ser`: the token string parses back to the very
same `UCRPQData`).

Each token has a *weight*: `Problem.numSize n` for `num n` and `1` for the
others. The grammar is chosen so that every `+1` of `Problem.size` is one
non-number token, and the total weight of `ser Γ` is exactly `Problem.size Γ`
(`Spec.W_ser`).

### Structure

The universe of the encoding of `Γ` is `Fin (N + Problem.size Γ)`, where
`N = (ser Γ).length`: the first `N` elements are the tokens, in order, and the
last `Problem.size Γ` elements are *bit positions*. The relations
(`Spec.encRel`, vocabulary `Spec.ucrpqTok`) are:

| Symbol | Arity | Meaning on an encoded query |
|---|---|---|
| `lt` | 2 | index order (tokens first, then bit positions) |
| `pos` | 1 | the element is a bit position |
| `num`, `item`, `close`, `stop` | 1 | the element is a token of that kind |
| `bit` | 2 | `bit x p`: `x` is a token `num n` and bit `j` of `n` is `1`, where `p` is the `j`-th bit position |

### Numbers are written in binary

The only numbers of an instance are identifiers: variables, NFA states and
letters. Their values are not bounded by any polynomial in `Problem.size`,
which counts their binary length (`Nat.size n + 1`); a unary representation (a
marked set of `n` elements) would violate the no-padding bound `card_le`.
Capping is not available either: the answer depends on which identifiers are
equal, and replacing two distinct large identifiers by the same cap would
change it. So every number is written in binary, as the set of bit positions
where it has a `1`, place values given by the rank of the position among the
bit positions (least significant first). There are `Problem.size Γ` bit
positions, which is enough for every number of `Γ` since its bit length is
below its own `numSize`, itself at most `Problem.size Γ`. The quantities that
*could* be read in unary – the lengths of the lists and the number of
disjuncts, atoms and transitions – are represented by one token per entry.

### Size bounds

`(encoding q).size = Problem.size` (`Spec.encoding_size`, by `rfl`). The
universe has `N + size` elements, and `N ≤ size` because every token weighs at
least one, so `size ≤ card ≤ 2 · size`: both bounds of `Encoding` are linear.

### Computability

`Spec.encRel` is a plain `def` (it indexes the token string and tests bits).
At the end of `Spec.lean`, `#guard`s run the decoder on the encoding table of a
small query and on the same structure with its elements listed in reverse
index order (so that the decoder must sort by `lt`); both decode to the query.

## The problem on structures

A finite structure is read along its order (`Spec.Holds`, `Spec.readTable`):

1. enumerate the universe as `Fin n` along `lt` (`Spec.OrderEnum`); such an
   enumeration exists exactly when the structure is finite and `lt` is a
   strict linear order, and it is then unique;
2. the elements that are not bit positions, in this order, give the token
   string; the kind of a token is the first of `num`, `item`, `close`, `stop`
   that holds (`junk` if none does); the number of a `num` token is
   `∑ 2 ^ k` over the `k`-th bit positions `p` (in the order) with `bit x p`;
3. the token string is parsed (`Spec.parse`) into a query `Γ`.

`Spec.problem q` holds when this succeeds and `Problem.IsYes q Γ`. Structures
whose order is not a strict linear order, and structures whose token string
does not parse, are no-instances. The predicate is isomorphism-invariant
because an isomorphism carries the enumeration along the order of one
structure to that of the other, with the same relation table.

## Well-formedness

`Spec.wfSentence q` is the first-order sentence (its meaning is `Spec.WF`,
`Spec.realize_wfSentence`) saying:

* `lt` is a strict linear order (irreflexive, transitive, total);
* every element has exactly one of the kinds `pos`, `num`, `item`, `close`,
  `stop`;
* `bit` only relates number tokens to bit positions;
* every token comes before every bit position.

Every encoded query satisfies it (`Spec.wf_encoding`). The sentence does not
require the token string to be the token string of a query: the grammar of
token strings is not imposed by the sentence, and a well-formed structure whose
token string does not parse is a no-instance of `Spec.problem q` (the reading
convention above). Under well-formedness, the precedence rule for the kind of
a token and the skipping of bit positions never come into play, and the
numbers are read from bits at actual bit positions only.

## The decoding

`Spec.dec` is a plain `def`:

* it checks, by exhaustive evaluation over `Fin n`, that `lt` is a strict
  linear order, and returns `none` otherwise;
* it enumerates the elements along `lt` by their rank (the number of elements
  below them, `Spec.rank`, `Spec.enum`);
* it reads the structure along that enumeration and parses the token string;
  if parsing fails it returns the empty union `⟨[]⟩`, which is a no-instance
  for both values of `q` (`Spec.not_isYes_empty`: for CRPQs it does not have
  exactly one disjunct; for UCRPQs it has no expansion, hence is not strongly
  minimal).

Soundness (`Spec.dec_sound`) holds for every presented structure; totality
(`Spec.dec_total`) needs only the order part of well-formedness.

## Correspondence with the required declarations

| Required | Definition |
|---|---|
| `L q` | `Spec.ucrpqTok` (for both `q`), declared with the library's `fo_language` |
| `problem q` | `Spec.Holds q`, bundled with its isomorphism invariance |
| `wfSentence q`, `wellFormed q` | the sentence above, and `DecisionProblem.ofSentence` of it |
| `encoding q`, `encoding_size q` | token string plus `size` bit positions; size is `Problem.size` |
| `faithful q` | encoded queries are well-formed, and read back to themselves |
| `decoding q` | `Spec.dec`, with `Spec.dec_sound` and `Spec.dec_total` |
