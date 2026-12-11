# Notes on Spec.lean

`Spec.lean` states Proposition 3.3 of Figueira, Morvan and Romero, *Minimizing
Conjunctive Regular Path Queries*: “Testing whether a (U)CRPQ is non-redundant is
ExpSpace-complete.” It states the result for both values of the fixed part,
`Problem.Param = QueryClass` (CRPQs and UCRPQs):

    def MainStatement : Prop :=
      ∀ q, Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}

`PolyTimeComplete C enc B` means that `B` belongs to `C enc` and that every problem in
`C`, with any encoding of its instances, reduces to `B` by a polynomial-time many-one
reduction (cslib-frontier, `Computability/Complexity/Reduction.lean`).
`EXPSPACE enc` is `⋃ k, DSPACE enc (fun n => 2 ^ n ^ k)`, where `n` is the length of the
encoding (`Computability/Complexity/Classes/EXPSPACE.lean`). Both values of the fixed
part use the same encoding `Spec.enc`, because `Problem.Instance` is the same type for
both.

`MainStatement` is stated, not proved or assumed. Everything else in `Spec.lean` is
proved: injectivity of the encoder, the two polynomial size bounds, and the fact that the
decoder `Spec.dec` inverts the encoder (`Spec.dec_enc`). These proofs use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Changes from the previous statement

The rejected statement (`previous/`) had the same encoding and no decoder. The encoding
lint (`scripts/EncodingLint.lean`) flagged its use of `++` (in `Spec.listCode`,
`Spec.transCode`, `Spec.nfaCode`, `Spec.atomCode` and `Spec.crpqCode`) and of `Nat.bits`
(in `Spec.natCode`). These are not rearrangements in that lint's sense.

The fault was removed without changing the encoding. The encoding is the same function
on all instances, so the bit strings are identical to the previous ones. Instead, the
statement now gives a computable decoder `Spec.dec : List Bool → Option Problem.Instance`
and the theorem `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. The lint of running
time (`scripts/EncodingTimeLint.lean`) accepts both sides:

* the encoder: its only recursion, `Spec.listCode`, is structural, makes one recursive
  call, and uses that call's result once, under `++` and `::`. The other functions it
  uses (`Nat.bits`, `++`) are among the functions that the lint knows.
* the decoder: its only recursion, `Spec.parseList`, is written with
  `Coding.Budget.fix` and started by `Coding.Budget.run` with the budget `w.length`, the
  length of the input word. `Spec.ofBitsList` is a structural recursion that the lint
  accepts.

The other changes to `Spec.lean` are the import of `Coding`, the decoder section
(definitions and proofs), and a paragraph about the decoder in the module docstring.
The definitions of the encoder, the size bounds, their proofs and `MainStatement` are
unchanged.

## The encoding

`Spec.enc : Problem.Instance ↪ List Bool` is a computable function, `Spec.instCode`,
packaged with a proof that it is injective. It writes the instance's syntax tree
directly, using a self-delimiting binary code. There are three rules.

* **Lists.** The list `[x₁, …, xₖ]` is written
  `1 code(x₁) 1 code(x₂) … 1 code(xₖ) 0` (`Spec.listCode`). Each element is preceded by
  the flag bit `1` (`true`), and the flag bit `0` (`false`) closes the list. The empty
  list is the single bit `0`.
* **Natural numbers.** Variables, states and letters are all natural numbers. A number
  `n` is written as the list (in the sense above) of its binary digits, `Nat.bits n`
  (`Spec.natCode`). The digits are least significant first, with no leading zero, and
  `0` has no digits. So a number with `k = Nat.size n` binary digits takes `2k + 1` bits.
  For example, `0 ↦ 0`, `1 ↦ 1 1 0` and `2 ↦ 1 0 1 1 0`.
* **Records.** A record is written as the concatenation of the codes of its fields, in
  the order in which `Problem.lean` declares them:
  * a transition `(p, a, q)` is `code(p) code(a) code(q)` (`Spec.transCode`);
  * an NFA is `code(initial) code(final) code(trans)`, i.e. three lists (`Spec.nfaCode`);
  * an atom is `code(src) code(lang) code(tgt)` (`Spec.atomCode`);
  * a CRPQ is `code(outputs) code(atoms)`, i.e. two lists (`Spec.crpqCode`);
  * an instance (a UCRPQ) is the list of its disjuncts (`Spec.instCode`).

### Choices

1. **A self-delimiting code rather than separators or a length header.** With flag bits,
   no codeword is a proper prefix of another codeword of the same type. This property
   (`Spec.PrefixFree`) passes through lists (`Spec.prefixFree_listCode`) and through
   concatenation of fields, and injectivity follows from it
   (`Spec.instCode_injective`). Each binary digit of a number is preceded by a flag bit,
   so a digit takes two bits. The code therefore stays over the alphabet `{0, 1}` that
   `List Bool` requires, with no escape characters.
2. **Numbers in binary, not unary.** `Problem.size` counts every number as its binary
   length `bits n = max 1 (Nat.size n)`. For the encoding length to be polynomially
   related to that size, numbers must be written in binary. The code of `n` has length
   `2 · Nat.size n + 1` (`Spec.length_natCode`), which lies between `bits n` and
   `3 · bits n`.
3. **Every instance is encoded, including invalid ones.** The encoding is defined on the
   whole of `Problem.Instance`: lists of any length, and disjuncts whose output tuples
   have different arities. This follows `Problem.NOTES.md`, item 7: invalid inputs are
   no-instances, and the conditions are in `Problem.IsYes`, not in the type. Every
   input therefore has an encoding, and the decider must check well-formedness itself,
   which takes polynomial time. Bit strings that encode no instance are not instances:
   the class `EXPSPACE enc` is about `Problem.Instance`.
4. **Order and repetitions are kept.** Lists are written in order and with repetitions,
   exactly as they appear in the instance. This includes the lists of disjuncts, atoms,
   output variables, NFA states and transitions. Each structure of `Problem.lean` has
   exactly one code, which keeps the encoding injective. The NFAs have no separate
   state count because `Problem.NFA` has none.
5. **No fixed alphabet.** Letters are natural numbers coded like any other number. This
   matches `Problem.NOTES.md`, item 1.

## The decoder

`Spec.dec` is a recursive-descent parser. It has one parser for each kind of codeword. A
parser (`Spec.Parser α`) takes a word and returns, on a budget, the value whose codeword
starts the word together with the rest of the word.

* `Spec.parseBit` reads one bit.
* `Spec.parseList p` parses the list code of `p`'s values. It reads a flag bit. On `0`
  it returns the empty list. On `1` it parses an element with `p` and then, by a
  recursive call, the rest of the list. On an empty word it fails. This is the only
  recursion on the budget (`Coding.Budget.fix`).
* `Spec.parseNat` parses a list of bits with `parseList parseBit` and converts it to a
  number with `Spec.ofBitsList` (`[] ↦ 0`, `b :: bs ↦ Nat.bit b (ofBitsList bs)`), the
  inverse of `Nat.bits` (`Spec.ofBitsList_bits`).
* `Spec.parseTrans`, `Spec.parseNFA`, `Spec.parseAtom` and `Spec.parseCRPQ` parse the
  fields of a record in their order of declaration.
* `Spec.dec w` runs `parseList parseCRPQ` on `w` with the budget `w.length`. It returns
  the instance only if the parse succeeds and no bit of `w` is left over. Otherwise it
  returns `none`.

### Choices for the decoder

1. **Budget `w.length`.** Each call of the function defined by `parseList`, nested calls
   included, reads at least its own flag bit, and distinct calls read distinct bits. So
   a budget of one call per input bit is enough on every codeword. The predicate
   `Spec.Parses p c` records this. It says that on `c x ++ r`, with a budget `n` of at
   least `(c x).length`, `p` returns `(x, r)` and spends at most `(c x).length` units.
   `Spec.parses_fix` proves `Parses` for `parseList`, given `Parses` for the element
   parser. It does so by induction on the list, through `Coding.Budget.fixAux`. The
   record parsers are composed from these facts. `Spec.dec_enc` is then the case
   `r = []`, `n = (enc i).length`.
2. **Leftover bits are rejected.** `Spec.dec_enc` does not need this, but it keeps a
   codeword followed by extra bits from decoding. `dec` is lenient in one way: it does
   not check that a number's binary digits have no most-significant zero. A word such
   as `1 0 0` read as a number gives `0`, although the codeword of `0` is `0`. So `dec`
   also returns a value on some words that are not codewords. Only
   `dec (enc i) = some i` is claimed. A word that the budget is too small for is
   rejected, but no codeword is such a word.
3. **No size certificate (`Spec.Bound`) is needed.** The only number used as a bound is
   the budget `w.length`, and the lint recognises it as a count directly.

## Size bounds

Both bounds are linear (`d = 1`), and both are proved by structural induction.

* `Spec.enc_length_le` (with `c = 4`, `d = 1`): every component satisfies
  `length(code x) + 1 ≤ 4 · size x`. For numbers, this is `2 · Nat.size n + 2 ≤ 4 · bits n`.
  For lists, each element costs one flag bit plus its code, and the closing flag costs
  one bit. Each structural unit that `Problem.size` adds pays for these flag bits.
* `Spec.size_le_enc` (with `c = 2`, `d = 1`): every component satisfies
  `size x + 1 ≤ 2 · length(code x)`.

So the encoding length and `Problem.size` are within constant factors of each other.
Polynomial-time and exponential-space bounds in the encoding length are therefore the
same bounds in the paper's `‖Γ‖`.

## Library declarations used

* `Cslib.Complexity.PolyTimeComplete`, from
  `CslibFrontier.Computability.Complexity.Reduction`;
* `Cslib.Complexity.EXPSPACE`, from
  `CslibFrontier.Computability.Complexity.Classes.EXPSPACE`;
* from Mathlib: `Nat.bits`, `Nat.size_eq_bits_len`, `Nat.digits_two_eq_bits` and
  `Nat.ofDigits_digits`, used to show that `Nat.bits` is injective, and
  `Nat.bit0_bits`, `Nat.bit1_bits`, used to show that `Spec.ofBitsList` inverts it;
* from `Coding.lean`: `Coding.Budget`, `Coding.Budget.fix`, `Coding.Budget.run`, and the
  lemmas about `raw` used in the proof of `Spec.dec_enc`.
