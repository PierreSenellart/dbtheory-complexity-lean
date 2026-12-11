# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.1 ("Let L be a reduced finite language that contains a word with
a repeated letter. Then RES_set(L) is NP-complete") as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
```

For each fixed part `q : Problem.Param` (a finite alphabet `Σ` and a reduced finite language
`L ⊆ Σ*` with a word that has a repeated letter), the set of yes-instances of `RES_set(L)` is
NP-complete under polynomial-time many-one reductions, in the library's sense
(`Cslib.Complexity.NPComplete`: membership in `NP Spec.enc` and `NPHard`). The fixed part `q` is
not encoded: as in the paper (data complexity), `L` and `Σ` are fixed and only the instance
`(D, k)` is the input. The proposition is only stated, neither proved nor assumed.

## The encoding `Spec.enc`

An instance `I = (D, k)` is encoded by

```
enc I = encPair (encList encFact) encNat (sortedFacts D, k)
encFact = encPair encNat (encPair encNat encNat)
```

using the library's encodings from `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

- `encNat n = Nat.bits n`: binary digits of `n`, least significant first (`0` is the empty word);
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`, where `frame w` writes each bit `b` of `w` as
  `true, b` and ends with `false` (length `2|w| + 1`);
- `encList e l`: concatenation of the framed encodings `frame (e x)` of the elements of `l`.

So a fact `(v, a, v')` is `frame(bin v) ++ frame(bin a) ++ bin v'`, the database is the
concatenation of the framed fact encodings, and the instance is the framed database encoding
followed by `bin k`.

### Choices

- **Order of the facts.** `Problem.Instance.db` is a `Finset`, which has no order of its own. The
  encoding lists the facts in increasing lexicographic order of `(tail, label, head)`
  (`Spec.sortedFacts`, through `Finset.sort` on `Lex (ℕ × Lex (ℕ × ℕ))`), without repetition. This
  gives a canonical, computable list, and the encoding is injective because the list determines
  the set (`Spec.sortedFacts_injective`). Any other fixed order computable in polynomial time
  would give a polynomially equivalent encoding.
- **Numbers in binary.** Nodes, labels and `k` are written in binary, matching `Problem.size`,
  which charges `bits n = Nat.size n + 1` for each number. Labels are arbitrary natural numbers
  in `Instance`; facts with labels outside `Σ` are encoded like any other fact (`IsYes` rejects
  them).
- **Library building blocks.** Only the library's standard encodings (`encNat`, `encPair`,
  `encList`) are used, so that the library's polynomial-time combinators apply to the encoding
  directly. The encoding is a computable definition (`Finset.sort` is merge sort on the
  underlying multiset).
- **No encoding of the fixed part.** `q` is a parameter of the problem family, not part of the
  input, so `enc` does not depend on `q`.

## Size bounds

Both directions are proved in full (no `sorry`, standard axioms only), with linear bounds:

- `Spec.length_enc`: `|enc I| = 2 · Σ_{f ∈ D} (2 |encFact f| + 1) + 1 + (bits k − 1)`, and
  `Spec.length_encFact`: `|encFact f| + 3 = 2 bits v + 2 bits a + bits v'`.
- `Spec.enc_length_le`: `|enc I| ≤ 10 · (size I + 1)` (`c = 10`, `d = 1`).
- `Spec.size_le_enc`: `size I ≤ 2 · (|enc I| + 1)` (`c = 2`, `d = 1`).

So the encoding length and `Problem.size` are linearly related, and polynomial time in the length
of the encoding is polynomial time in the size of the instance.

## Auxiliary declarations

`Spec.factLex`, `Spec.ofFactLex` (the lexicographic view of a fact and back), `Spec.sortedFacts`
with `mem_sortedFacts`, `nodup_sortedFacts`, `sortedFacts_injective`, `sum_sortedFacts`;
`Spec.encFact`; `Spec.toPair` (the injection `I ↦ (sortedFacts I.db, I.k)`) with `toPair_apply`;
the length lemmas `length_encNat`, `length_encFact`, `length_encList_facts`, `length_enc`.
