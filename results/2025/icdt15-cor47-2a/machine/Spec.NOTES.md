# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.7(2), first sentence, of ten Cate, Kolaitis, Lutz, *Query
Repairs*: "⪯^cod-generalization-verification is NExpTime-complete, even for inputs consisting
of positive examples only". The problem is the one defined in `Problem.lean`. Its instances have
positive examples only.

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.NEXP Spec.enc {i | Problem.IsYes i}
```

The library defines the parts of this statement as follows:
- `Cslib.Complexity.NEXP enc` is `⋃ k, NTIME enc (fun n => 2 ^ n ^ k)`. These are the problems
  that a nondeterministic multi-tape Turing machine decides in time `O(2^(n^k))`, where `n` is
  the length of the encoding of the input under `enc`.
- `PolyTimeComplete C encB B` says two things: `B ∈ C encB`, and every problem in `C` reduces to
  `B` by a polynomial-time many-one reduction, whatever its type of instances and its encoding.

So `MainStatement` contains both the membership claim and the hardness claim of the corollary.
It is neither proved nor assumed anywhere in the project.

## What changed with respect to the previous statement

The previous statement (`previous/`) was rejected because its encoding does more than write the
instance down (it concatenates codes with `++` and computes binary digits with `Nat.digits`),
and it gave no decoder. Two changes were made:

1. **A decoder was added**: `Spec.dec : List Bool → Option Problem.Instance` and
   `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. This is described below. The encoder
   keeps its concatenations and its use of `Nat.digits`. The second linter
   (`scripts/EncodingTimeLint.lean`) accepts both the encoder and the decoder, with no flag.
2. **The order in which the facts of a database instance are listed was changed.** Nothing else
   in the encoding changed. The previous order compared atoms by the natural number
   `Encodable.encode (rel, args)`, and the time linter flags this as an enumeration. The flag is
   justified:
   - Mathlib encodes a list of length `k` as `k` nested `Nat.pair`s.
   - `Nat.pair` roughly squares its arguments, so it roughly doubles their bit length.
   - So the code of an atom with `k` arguments has about `2^k` bits, which is exponential in
     the size of the atom.

   Computing the old order through those numbers therefore takes exponential time. The fault
   could not be removed without changing the order. The new order is the lexicographic order
   on `(rel, args)`, defined below. Under it, two atoms are compared in time linear in their
   sizes.

   Because of this change, the code of an instance with at least two facts in one example may
   list those facts in a different order than before. All other bits, and the length of every
   code, are unchanged.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is a **prefix code**, built from three rules.

1. **Natural numbers** (`encNat`). These are relation symbols, variables and values. Take the
   binary digits of `n`, least significant first, as in `Nat.digits 2 n`; for `0` this is the
   empty list. Write each digit `b` as the two bits `true, b`, then write the end marker `false`.
   - `0` is written `[false]`.
   - `6` (digits `0,1,1`) is written `[true,false, true,true, true,true, false]`.
2. **Lists** (`encList`). Write each element preceded by the bit `true`, then the end marker
   `false`. Rule 1 is this rule applied to the list of digits, with each digit written as one
   bit (`bitCode`).
3. **Structures.** Write the codes of the fields one after another, in the order below:
   - atom or fact `R(t₁,…,tₙ)` (`encAtom`): `R` (rule 1), then the list `[t₁,…,tₙ]` of
     numbers;
   - CQ (`encCQ`): the list of answer variables `head`, then the list of body atoms `body`;
   - data example (`encExample`): the database instance `facts` (see below), then the list of
     values `tuple`;
   - instance (`encInstance`, which is `enc`): the CQ `q`, then the list of positive examples
     `pos`, then the candidate CQ `cand`.

**Database instances** (`encFacts`). A database instance is a `Finset` of facts, so it has no
order of its own. `encFacts` encodes it as the list of its facts in increasing order under the
linear order `Spec.atomLinearOrder` (`sortFacts`, using `Finset.sort`). That list is then
encoded with rule 2.
- In `Spec.atomLinearOrder`, atoms are compared lexicographically:
  - first by relation symbol;
  - then, for equal symbols, by their lists of arguments, under Mathlib's lexicographic order
    on `List ℕ`. A proper prefix comes first.
- The order is obtained with `LinearOrder.lift'` from the injective map
  `atomLex : Atom → ℕ ×ₗ List ℕ`, `a ↦ toLex (a.rel, a.args)`.
- This order only fixes how facts are listed. It plays no part in lengths or in the problem.
- `atomLinearOrder` is declared as an `instance` on `Problem.Atom`, so it is visible to any
  file that imports `Spec`. `Problem.lean` defines no order on atoms, so it does not conflict
  with any existing instance.

The `List`s of `Problem.lean` are encoded in their given order, keeping any duplicates. This
covers the positive examples `pos`, the arguments of atoms, the heads and the bodies of CQs. Two
instances that differ only in the order or repetition of such elements are therefore different
instances with different codes. `Problem.lean` makes them different values of
`Problem.Instance`, and an encoding has to be injective on that type.

## The decoder `Spec.dec`

The decoder reads a word from left to right. A *parser* (`Parser α`) takes a bit string and
returns a value of type `α` with the rest of the string, as a computation on a budget
(`Coding.Budget`). There is one parser per rule of the encoding:
- `parseBit` reads one bit.
- `parseList p` reads a list written by rule 2:
  - while the next bit is `true`, it reads an element with `p`;
  - it stops at the bit `false`;
  - it fails on the empty string.

  This is the only recursion of the decoder. It is written with `Coding.Budget.fix`, so every
  call spends one unit of the budget.
- `parsePair p q` reads with `p` and then with `q` on the rest. `parseMap f p` applies `f` to
  what `p` reads.
- The type-specific parsers are built from these:
  - `parseNat` reads a list of bits and converts the bits back to a number with
    `bitsToNat l = Nat.ofDigits 2 (l.map (if · then 1 else 0))`.
  - `parseAtom`, `parseCQ`, `parseExample` and `parseInstance` read the fields in the order of
    rule 3 and apply the constructor.
  - `parseFacts` reads a list of facts and turns it into a finite set with `List.toFinset`. It
    uses the decidable equality `atomDecEq` on atoms, which compares the pairs
    `(rel, args)`. The decoder does not check that the facts are sorted or free of
    duplicates.

`dec w` does three things:
- it runs `parseInstance w` with budget `w.length` (`Coding.Budget.run`);
- it returns the instance if the whole word was read;
- it returns `none` otherwise: on failure, on an exhausted budget, or when bits are left over.

So a word that is not a code may still decode to an instance. Only `dec (enc i) = some i` is
claimed.

**Correctness** (`dec_enc`). `Parses p e` says that on any word `e x ++ r`, with any budget
`n ≥ (e x).length`, the parser `p` returns `(x, r)` and spends at most `(e x).length` units. It
is proved for each parser:
- `parseBit_parses` and `parseList_parses`. The latter goes by induction on the list. It
  reasons about `Budget.fixAux` with a recursion depth `k ≥` the code length, since every call
  reads at least one bit.
- `parsePair_parses` and `parseMap_parses`.
- `bitsToNat_natBits`, which uses `Nat.ofDigits_digits`.
- `List.toFinset (sortFacts s) = s`, from `Finset.sort_toFinset`.

`dec_enc` follows from `Parses parseInstance encInstance` with `r = []` and `n = (enc i).length`.

**Running time.** The second linter records that the decoder is accepted (`BUDGET` on
`parseList`), with no flag:
- the budget is the length of the input word, which the linter recognizes as a count;
- every recursive call spends one unit of that budget.

On the encoder side, the linter accepts `encList` as a structural recursion (`RECOK`). It
accepts the remaining operations (`++`, `Nat.digits` in base 2, `Finset.sort` with the
lexicographic order) as known functions. No theorem in `Spec.Bound` was needed.

## Properties proved

- **Injectivity.** `PrefixCode e` means that `e x ++ r = e y ++ s` implies `x = y` and `r = s`.
  This is proved for each rule:
  - `encList_prefix`: rule 2 preserves prefix codes;
  - `PrefixCode.append`: concatenating two prefix codes gives a prefix code;
  - `PrefixCode.comp`: composing a prefix code with an injective map gives a prefix code.

  The bases are the following:
  - single bits;
  - injectivity of `natBits`;
  - injectivity of the field tuples of the structures;
  - injectivity of `Finset.sort`.

  `enc` is injective because `encInstance` is a prefix code. `dec_enc` gives injectivity again.
- **Length bounds** (`enc_bounds`). For every instance `i`:

  `Problem.size i ≤ (enc i).length` and `(enc i).length + 1 ≤ 4 * Problem.size i`.

  A number `n` has code length `2 * (Nat.digits 2 n).length + 1`, which is between
  `numSize n` and `4 * numSize n - 1`. Each list element costs one extra bit, and every size
  counted by `Problem.size` is at least `1`, so this bit is absorbed. The required statements
  follow with these constants:
  - `enc_length_le` with `c = 4`, `d = 1`;
  - `size_le_enc` with `c = 1`, `d = 1`.

  The order of the facts does not affect these lengths.
- **Computability.** `enc` and `dec` are ordinary computable definitions, and both can be run
  with `#eval`. On a sample instance, `dec (enc i)` returns `i`, and `dec` rejects a code with
  its last bit removed.

## Other choices

- **Bit strings that encode nothing.** Not every bit string is the code of an instance. The
  library's classes and reductions are about subsets of `Problem.Instance` under an encoding,
  so the decision problem is `{i | Problem.IsYes i}` over `Problem.Instance`. Strings outside
  the range of `enc` are not instances. Ill-formed instances, in the sense of
  `Problem.WellFormed`, are instances, and they are no-instances.
- **Self-delimiting codes.** The code uses explicit `true`/`false` markers rather than a
  separator alphabet, because the library's encodings are into `List Bool`. These markers make
  every component self-delimiting, and this lets the decoder read the word in a single
  left-to-right pass.
- **Statement form.** `MainStatement` is exactly the required definition. It is stated for the
  problem of `Problem.lean` as given:
  - the query arity is arbitrary;
  - examples are positive only;
  - the input conditions of `Problem.WellFormed` are folded into `Problem.IsYes`.
