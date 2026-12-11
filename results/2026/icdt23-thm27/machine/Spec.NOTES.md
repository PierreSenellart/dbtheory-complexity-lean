# Notes on Spec.lean

`Spec.lean` states Theorem 27 of Oriol, "Conjunctive Query Containment with Safe Negation and
TGD One-Boundedness" (ICDT 2026): "Deciding CQ¹¬_HT membership is NP-hard". The statement is

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

Here `Cslib.Complexity.NPHard` (from `CslibFrontier.Computability.Complexity.Reduction`) means
that every problem in `NP`, with any encoding of its instances, reduces to the set of
yes-instances by a map that is polynomial-time computable with respect to the encodings. The
yes-instances are `Problem.IsYes`, so the input is any query and the question is whether it lies
in CQ¹¬ and satisfies Definition 4. `Problem.lean` and `Problem.NOTES.md` give the problem and
its modeling choices. `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is assembled only from the library's standard
encodings in `Turing.MultiTapeTM`, which its polynomial-time machinery (`fun_prop`,
`polytime`, `ListEncoding`, `PairEncoding`) supports:

- `encNat`: a natural number as its binary digits (`Nat.bits`), least significant first. Zero
  is the empty word.
- `frame w`: each bit `b` of `w` becomes `true, b`, and the word ends with `false`. Its length
  is `2·|w| + 1`, and framed words are self-delimiting.
- `encSum l r`: one tag bit, `false` for `inl` and `true` for `inr`, followed by the payload.
- `encPair e₁ e₂`: `frame (e₁ x) ++ e₂ y`.
- `encList e`: the concatenation of `frame (e a)` over the elements `a` of the list.

These are combined level by level:

| Level | Definition | Word |
|---|---|---|
| term | `encQTerm = encSum encNat encNat ∘ qtermEquiv` | `false :: bits v` for `var v`, `true :: bits c` for `cst c` |
| atom | `encAtom = encPair encNat (encList encQTerm) ∘ atomEquiv` | `frame (bits pred) ++ concat (frame (encQTerm t))` over the arguments `t` |
| query | `encQuery = encPair (encList encAtom) (encList encAtom) ∘ queryEquiv` | `frame (encList encAtom pos) ++ encList encAtom neg` |

`Spec.enc` is `encQuery`, since `Problem.Instance` is `Query`. The equivalences `qtermEquiv`
(`QTerm ≃ ℕ ⊕ ℕ`, with variables on the left), `atomEquiv` (`Atom QTerm ≃ ℕ × List QTerm`) and
`queryEquiv` (`Query ≃ List (Atom QTerm) × List (Atom QTerm)`, positive atoms first) only
repackage the structures. Injectivity comes from the library's embeddings, composed with
`Function.Embedding.trans`. Every part is computable, and the check compiles the encoder.

### Choices

- **Library encodings rather than a custom format.** These encodings already have
  polynomial-time certificates in the library. As a result, `NPHard` is measured against a
  standard bit-level representation of the input, not an ad hoc one.
- **Binary names.** Predicate names, variables and constants are written in binary, which
  matches `Problem.size`, where a name costs `Nat.size`. A unary encoding would be exponentially
  longer than `Problem.size` and would break `enc_length_le`.
- **Arity is implicit.** An atom's arity is the number of argument frames, so no separate arity
  field is stored. `Problem` likewise identifies a predicate by its name and argument count.
- **Order and repetition are kept.** The encoding takes the lists `pos`, `neg` and `args` as
  they are, including order and duplicates. It is therefore an injective encoding of the Lean
  type `Query`, not of queries up to reordering. `Problem.IsYes` depends on `neg` only through
  membership and its length (see `Problem.NOTES.md`), so this matches the problem as modeled.
- **Positive atoms before negated atoms.** The list of positive atoms is framed, so the reader
  can tell where it ends. The list of negated atoms comes last and is not framed again, exactly
  as `encPair` lays out its second component.
- **Not every bit string is a valid code.** Only the image of `enc` matters for the statement.

## Size bounds

The proofs give these exact relations:

- `length_encQTerm`: `|encQTerm t| = QTerm.size t` (one tag bit plus `Nat.size` of the name).
- `length_encAtom`: `|encAtom a| = 2·Nat.size pred + 1 + Σ (2·size t + 1)`, which lies between
  `Atom.size a` and `3·Atom.size a`.
- `length_encQuery`: `|encQuery q| = 2·Σ_pos (2|encAtom a| + 1) + 1 + Σ_neg (2|encAtom a| + 1)`.

These give `Problem.size q ≤ |enc q| ≤ 21·Problem.size q`. The required statements then hold with
linear witnesses:

- `enc_length_le`: `c = 21`, `d = 1`;
- `size_le_enc`: `c = 1`, `d = 1`.

The helper lemmas `size_eq` and `enc_apply` unfold `Problem.size` and `Spec.enc` on `Query`,
because `Problem.Instance` is a non-reducible alias of `Query`.

## Checking

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement` and `Spec.enc_length_le` depend only on
`propext`, `Classical.choice` and `Quot.sound`, and `Spec.size_le_enc` on `propext` and
`Quot.sound`. Nothing uses `sorry`.
