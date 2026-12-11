# Notes on Spec.lean (Lemma 21: Shapley value in the positive CNF game)

## The statement

`MainStatement` is the definition required by the task, verbatim:

    HardUnder (fun enc f g => ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f enc encNat)
      @SharpP Problem.count

It says that, for every type `α` and every encoding `enc : α ↪ List Bool`, every function
`f : α → ℕ` in `#P` (with respect to `enc`) can be computed by a deterministic polynomial-time
oracle machine. That machine reads `enc a`, writes `f a` in binary (`encNat`), and may query the
language `bitGraph Spec.enc Problem.count`. This language contains exactly the words
`encPair Spec.enc encNat (I, k)` such that bit `k` of `Problem.count I` is 1. This is FP^#P-hardness
of `Problem.count` under polynomial-time Turing reductions, as the paper defines it (Section 1:
"a polynomial-time Turing reduction from every function in FP^#P").

`Problem.count I` is m! · Shapley(p, ν_CNF) on well-formed instances (0 otherwise). Problem.NOTES.md
explains why this natural number and the rational Shapley value can each be computed from the other in
polynomial time: m is counted in unary in the size, so m! has polynomially many bits. A transformation
of this kind therefore exists, and no report is needed on that point.

## The encoding `Spec.enc`

An instance `I = (numVars := m, clauses := cs, player := p)` is first turned into the triple
`(m, p, cs) : ℕ × ℕ × List (List ℕ)` (`Spec.toTuple`, which is injective). The triple is then
encoded only with the library's standard encodings from `Turing.MultiTapeTM`:

    encTuple = encPair encUnary (encPair encNat (encList (encList encNat)))

Concretely, with `frame w` = each bit `b` of `w` written as `true, b`, followed by `false`
(length `2|w| + 1`):

    enc I = frame (1^m) ++ frame (bits p) ++ ⨆_{D ∈ cs} frame (⨆_{j ∈ D} frame (bits j))

where `bits n` is `Nat.bits n` (binary, least significant bit first, length `Nat.size n`) and `⨆`
is concatenation.

Choices:

1. **m in unary** (`encUnary`). `Problem.size` counts m in unary (the variables X₁, …, X_m are
   symbols of the formula; see Problem.NOTES.md, choice 4). The encoding follows the same
   convention. A binary encoding of m would break `size_le_enc`, because the size would then be
   exponential in the length of the encoding when there are few clauses.
2. **Player and variable indices in binary** (`encNat`), as `Problem.size` counts them with
   `Nat.size`.
3. **Clauses as a list of lists** (`encList (encList encNat)`), in the given order and with repeated
   indices and repeated clauses kept. The encoding is of the `Problem.Instance` value, so two
   instances that differ only in clause order or repetitions get different codes. They have the same
   `count` (Problem.NOTES.md, choice 2). Empty clauses and an empty clause list are encoded like any
   other list.
4. **Order of components** `(m, p, clauses)`: the last component of `encPair` is not framed, so the
   clause list, normally the longest part, goes last.
5. **Ill-formed instances** (player or a variable index outside [m], or m = 0) get codes like any
   other instance. `count` is 0 on them.
6. **Words that are not codes.** `enc` is not surjective. `bitGraph` contains only codes of pairs, so
   the oracle answers "no" on every other word.
7. **Using library encodings.** Each component encoding has a polynomial-time decoder in the library
   (`Decoder.unary`, `Decoder.nat`, `Decoder.list`, `Decoder.pair`). The encoding is therefore a
   standard "reasonable" encoding of the instances. It is also computable: `enc` is an ordinary
   (compiled) definition.

## Length bounds (proved)

`Spec.length_enc` gives the exact length:

    |enc I| = (2m + 1) + (2·size(p) + 1) + Σ_{D} (2·Σ_{j ∈ D} (2·size(j) + 1) + 1).

Comparing term by term with
`Problem.size I = m + size(p) + Σ_D (1 + Σ_{j ∈ D} (size(j) + 1))` gives:

- `enc_length_le` with `c = 4, d = 1`: `|enc I| ≤ 4 · (size I + 1)`;
- `size_le_enc` with `c = 1, d = 1`: `size I ≤ |enc I| + 1`.

So the length of the encoding and `Problem.size` agree up to a constant factor.

## Checks

`scripts/check.sh` prints `CHECK PASSED`. `enc_length_le` and `size_le_enc` use only the axioms
`propext` and `Quot.sound`, and `MainStatement` (a definition only, not proved or assumed) uses only the
standard axioms. There is no `sorry`.
