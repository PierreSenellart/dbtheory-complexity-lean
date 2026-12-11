# Notes on `Spec.lean`

`Spec.lean` states Lemma 9 of Gottlob, Manna, Pieris and Ricioppo (ICDT 2026), "Deciding
whether a query from CCQ= is satisfiable is coNP-complete":

```lean
def MainStatement : Prop := Cslib.Complexity.coNPComplete Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.coNPComplete enc B` (in `CslibFrontier.Computability.Complexity.Reduction`)
means that `B` is in `coNP enc` (its complement has a polynomial-time verifier with
polynomially long certificates, with respect to `enc`), and that every problem in `coNP` (under
any encoding of its instances) reduces to `B` by a polynomial-time many-one reduction. The
statement is not proved and not assumed anywhere.

## The encoding `Spec.enc`

The encoding is built only from the library's standard encodings in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

| Lean | Encodes | Bit string |
|---|---|---|
| `encNat` | a natural number (relation name, arity, constant, variable) | its binary digits, least significant first (`Nat.bits`); `0` is the empty word |
| `encTerm` | a `Term` | `encSum encNat encNat`: one tag bit, `false` for `const c` and `true` for `var v`, followed by `encNat` of the name |
| `encTermPair` | an equality or inequality `(t, t')` | `encPair encTerm encTerm` |
| `encAtom` | an atom `R(t̄)` | `encPair encNat (encList encTerm)` applied to `(R, t̄)` |
| `encFields`, `enc` | an `Instance` | the nested pair of its six fields, in declaration order (see below) |

with

* `frame w` = each bit `b` of `w` written as `[true, b]`, followed by `[false]`
  (self-delimiting; length `2|w| + 1`);
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`;
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`;
* `encSum` = one tag bit followed by the payload.

An instance `q` is encoded as

```
encPair (encList (encPair encNat encNat))              -- schema: list of (R, ar(R))
  (encPair (encList encNat)                            -- answer variables ū
    (encPair (encList encAtom)                         -- rel(Φ₁)
      (encPair (encList encTermPair)                   -- eq(Φ₁)
        (encPair (encList encTermPair)                 -- Φ₂ (inequalities)
          (encList (encList encAtom))))))              -- Φ₃¹, …, Φ₃ⁿ
```

applied to `(q.schema, q.answer, q.posAtoms, q.eqs, q.neqs, q.negConj)`.

### Choices made

1. **Library encodings only.** Every component is one of the library's standard encodings
   (`encNat`, `encSum`, `encPair`, `encList`), composed with the obvious injective maps
   `Term → ℕ ⊕ ℕ`, `Atom → ℕ × List Term` and `Instance → ` (tuple of fields). Injectivity of
   `enc` follows from the injectivity of these maps and of the library encodings.
2. **Binary numbers.** All names and arities are written in binary, as in `Problem.size`,
   which counts each number by the length of its binary representation. Unary numbers would
   make the encoding exponentially longer than `size` and break `enc_length_le`.
3. **Constants versus variables.** A term carries one tag bit (`false` constant, `true`
   variable), so constant `n` and variable `n` are encoded differently, matching the two
   disjoint sorts of `Problem.Term`.
4. **Field order** is the declaration order of `Problem.Instance`. Every field is encoded,
   including the answer tuple and the schema, so `enc` is injective on all of
   `Problem.Instance` (also on ill-formed instances, which are no-instances).
5. **No validity in the encoding.** The encoding does not enforce well-formedness; a word that
   encodes an ill-formed instance is simply the encoding of a no-instance, following
   `Problem.NOTES.md` (item 4). Words that encode no instance at all are outside the image of
   `enc`; the library's reductions and verifiers are only evaluated on encoded instances.
6. **Computability.** `enc` is a computable definition (`Nat.bits`, list operations); e.g.
   `Spec.encTerm (.var 5) = [true, true, false, true]`.

## Size bounds

Both bounds are linear and proved in full (`d = 1`):

* `Spec.enc_length_le`: `(enc i).length ≤ 25 * (Problem.size i + 1)`;
* `Spec.size_le_enc`: `Problem.size i ≤ 2 * ((enc i).length + 1)`.

The proofs compare, component by component, the encoded length `L` of each element (term,
atom, (in)equality, schema entry, answer variable, negated conjunction) with its contribution
`S` to `Problem.size`, in the form `2L + 1 ≤ U · S` and `S ≤ V · (2L + 1)` (the `2L + 1` being
the length of the element once framed inside a list). They use
`Nat.size n ≤ Nat.log2 n + 1 ≤ Nat.size n + 1`, relating the length of `Nat.bits n` to
`Problem.numSize n`. The helper lemmas (`term_upper`, `atom_lower`, `encList_upper`, …) are in
`Spec.lean`.
