# Notes on `Spec.lean`

`Spec.lean` states Corollary 5.2 (second item) of Kolaitis, Pardal, Virtema, Wijsen,
*Rewriting Consistent Answers on Annotated Data* (PODS 2025) as

    def MainStatement : Prop :=
      ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}

where `q : Problem.Param` ranges over the whole fixed part defined in `Problem.lean`: the query,
the key constraints, `ε ≥ 1`, the strong-cycle hypothesis, and a solver that returns admissible
outputs of APPROX(q, Σ, ε). `MainStatement` is stated but not proved and not assumed.
`NPHard` is the library's hardness for `NP` under polynomial-time many-one reductions
(`Cslib.Complexity.PolyTimeHard @NP`). Every problem in `NP`, with any encoding of its
instances, must reduce to the yes-instances by a function that runs in polynomial time on a
multitape Turing machine, with respect to the source encoding and `Spec.enc`.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding only writes down the instance. It is built entirely from the library's standard
encodings in `Turing.MultiTapeTM` (`encNat`, `encList`, `encPair`, and the `enc_structure`
command). No new low-level representation is introduced.

- **Numbers**: every natural number (relation symbol `R`, tuple entry, annotation `n`) is
  written in binary with `encNat`, i.e. `Nat.bits`, least significant bit first, and `0`
  is the empty word. Its length is `Nat.size n` (lemma `Spec.length_encNat`).
- **A fact** `(R, t, n) : ℕ × List ℕ × ℕ` is encoded by
  `Spec.encFact = encPair encNat (encPair (encList encNat) encNat)`. That is the framed binary
  `R`, followed by the framed list encoding of the entries of `t` (each entry binary and
  framed by `encList`), followed by the binary `n`. `encPair` frames every component but the
  last, so the word can be parsed back uniquely.
- **An instance** is a structure with the single field `facts`. It is encoded with
  `enc_structure enc : Problem.Instance where facts : (encList encFact)`, so `enc D` is
  exactly `encList encFact D.facts` (`Spec.enc_apply`, with `Spec.encFields = encList encFact`).
  The facts appear in the order of the list, including repeated or zero-annotated entries,
  as in `Problem.Instance`. The encoding does not normalize the list. It encodes the
  instance as given, and invalid instances (see `Problem.Valid`) are encoded the same way.
  Those instances are no-instances.
- Injectivity comes from the library's constructions. `encNat`, `encList` and `encPair` are
  embeddings, and `enc_structure` produces an embedding.
- The encoder is computable: `Spec.enc` is a plain definition (evaluated with `#eval` on
  sample inputs), with no `implemented_by`, `extern` or opaque parts.

### Choices

- *Binary numbers* (rather than unary): `Problem.size` counts every number, annotations
  included, by its binary length `max 1 (Nat.size n)`, and `Problem.NOTES.md` says the paper
  does not give annotations in unary. The encoding agrees with this.
- *Fields as a right-nested `encPair`* and the *list order kept*: this is the library's
  standard layout for tuples and records (`enc_structure`). It also makes the generated
  `fun_prop` rules for projecting `facts` available to later users of `Spec.enc`.

## Size bounds (proved in full)

`Spec.length_enc` gives the exact length. A fact `(R, t, n)` costs
`2·(2·|R| + 1 + 2·Σ_{v∈t}(2·|v| + 1) + 1 + |n|) + 1` bits, where `|m| = Nat.size m`.

- `Spec.enc_length_le`: `(enc D).length ≤ 12 · (size D + 1)` (constants `c = 12`, `d = 1`).
  Per fact, the cost above is at most `12 · (1 + numLen R + Σ numLen v + numLen n)`, because
  `Nat.size m ≤ numLen m` and `1 ≤ numLen m`.
- `Spec.size_le_enc`: `size D ≤ (enc D).length + 1` (constants `c = 1`, `d = 1`). Per fact,
  `1 + numLen R + Σ numLen v + numLen n` is at most the encoded cost, because
  `numLen m ≤ Nat.size m + 1`.

So the encoding length and `Problem.size` are linearly related, in both directions.

## Other remarks

- The paper claims hardness under first-order reductions. The library's `NPHard` uses
  polynomial-time many-one reductions. The statement keeps the dictated `NPHard` form.
- `MainStatement` depends only on the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). The two size lemmas use only `propext` and `Quot.sound`.
