# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3, second sentence, of Bienvenu, Figueira and Lafourcade
(*Shapley Revisited*, PODS 2025; Theorem 30 in the full version): "eval-#^fms_ACQ is
#P-hard under polynomial-time Turing reductions", where the query is part of the input.
The statement is

```lean
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
```

It says that every function in #P, under any encoding of its instances, reduces to
`Problem.count` by a *metric reduction*. A metric reduction is a polynomial-time query map `r`
together with a polynomial-time recovery map `post`, such that `f a = post (a, count (r a))`.
This makes exactly one oracle query, so it is a special case of a polynomial-time Turing
reduction. The form of the statement was fixed by the task. Instances are encoded by
`Spec.enc`, described below, and the answers (natural numbers) are encoded in binary, least
significant bit first, by `Turing.MultiTapeTM.encNat`.

## The encoding `Spec.enc`

The encoding is assembled from the library's encoding combinators
(`Turing.MultiTapeTM.encNat`, `encSum`, `encPair`, `encList`, `encBits`, `encOfEquiv`).
Here `frame w` is the library's self-delimiting framing: each bit `b` of `w` becomes `true, b`,
and the result ends with `false`, so its length is `2|w| + 1`.

| Object | Encoding | Lean |
|---|---|---|
| natural number `n` (`k`, a relation name, a variable or constant index) | binary, least significant bit first, no leading zeros. `0` is the empty word, and the length is `Nat.size n` | `encNat` |
| term | one tag bit, `false` for `var x` or `true` for `const c`, then the index in binary | `encTerm = encOfEquiv termEquiv (encSum encNat encNat)` |
| atom `R(t₁,…,tₙ)` | `frame(R) ++ frame(t₁) ++ ⋯ ++ frame(tₙ)` | `encAtom = encOfEquiv atomEquiv (encPair encNat (encList encTerm))` |
| fact `R(c₁,…,cₙ)` | `frame(R) ++ frame(c₁) ++ ⋯ ++ frame(cₙ)` | `encFact = encOfEquiv factEquiv (encPair encNat (encList encNat))` |
| query `[α₁,…,αₘ]` | `frame(α₁) ++ ⋯ ++ frame(αₘ)`, in the order of the list | `encCQ = encList encAtom` |
| database `D` | the codes `encFact f` of the facts `f ∈ D`, sorted in lexicographic order, each framed and concatenated | `encDatabase`, via `factCodes` |
| instance `(q, k, D)` | `frame(encCQ q) ++ frame(encNat k) ++ encDatabase D` | `enc = encOfEquiv instanceEquiv (encPair encCQ (encPair encNat encDatabase))` |

Each layer is injective: `encSum` has a tag, and `encPair` and `encList` frame their
components. The database layer is injective because the sorted list of codes determines the
multiset of codes (`Multiset.sort_eq`), `encFact` is injective, and a `Finset` is determined
by its underlying multiset (`factCodes_injective`). So `enc` is an embedding
`Problem.Instance ↪ List Bool`. Every component is computable: `Multiset.sort` is merge sort
on a representative list, and it gives the same result on every representative. The check
script compiles a definition that calls `Spec.enc`.

## Choices

1. **Binary numbers.** Every number is written in binary: `k`, relation names, variable
   indices and constant indices. This matches `Problem.size` (`numSize`), and it follows the
   paper, which gives `k` as a number without saying it is in unary. The library's `encNat`
   (`Nat.bits`) is used for these numbers and for the answers.
2. **Terms as a tagged sum.** `Term` is identified with `ℕ ⊕ ℕ` (variables left, constants
   right) and encoded with one tag bit. This matches the "one digit for its kind" of
   `Problem.Term.size`.
3. **Atoms and facts as pairs.** An atom or fact is the pair (relation name, argument list).
   The arity is not stored: it is the length of the argument list, which the framing makes
   recoverable. No schema is encoded, because `Problem.Instance` has none (Problem.NOTES.md,
   item 2).
4. **The query as a list.** The query is a `List Atom` in `Problem`, and it is encoded as that
   list, with order and repetitions kept, exactly as `Problem.size` counts it. The encoding
   does not normalize the query. Two lists with the same atoms in a different order are
   different instances, which have the same `count`.
5. **The database in canonical order.** A `Finset` has no order that can be computed from it,
   and `Fact` has no linear order. So the facts are listed by sorting their codes `encFact f`
   in Mathlib's lexicographic order on `List Bool`, where `false < true` and a proper prefix
   comes first. Each fact occurs once in the list, since `D` is a set. With this order, the
   encoding depends only on the set `D`.
6. **Component order and framing.** The instance is the pair `(q, (k, D))`. The query and the
   number `k` are framed (`encPair` frames its first component), and the database comes last,
   unframed. This is the library's standard pair layout.
7. **Answers.** The function's answers use `encNat`, as `MainStatement` requires. Inputs that
   are not acyclic, or not over a common schema, are still valid instances: `Problem.count`
   is `0` on them (Problem.NOTES.md, items 2 and 3), and `enc` encodes them like any other
   instance.

## Length bounds

Both bounds are linear. They are proved in `Spec.lean` from the exact length formulas
`length_encAtom`, `length_encFact`, `length_encDatabase` and `length_enc`.

* `enc_length_le`: `(enc i).length ≤ 16 * (size i + 1)`, that is, `c = 16` and `d = 1`.
  Each term code has length at most `Term.size`, each atom or fact code at most 3 times its
  size, and each framed list at most 7 times the sum of the sizes of its elements. The bound
  uses the fact that `numSize` is always at least 1.
* `size_le_enc`: `size i ≤ (enc i).length + 1`, that is, `c = 1` and `d = 1`. This holds
  because `numSize n ≤ Nat.size n + 1` and every framed component has length
  `2 · (inner length) + 1`.
