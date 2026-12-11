# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(2), first sentence, of the paper (Theorem 5.17(1) of
the full version): "⪯^edit-dist-repair-existence is coNExpTime-complete".

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc})
    Spec.enc {i | Problem.IsYes i}
```

- **The class.** `fun enc => {A | Aᶜ ∈ NEXP enc}` is coNExpTime: the problems whose
  complement can be decided by a nondeterministic multitape Turing machine in time
  `O(2 ^ n ^ k)` for some `k`, where `n` is the length of the encoded instance.
- **Completeness.** `PolyTimeComplete C enc B` means two things. First, `B ∈ C enc`.
  Second, every problem in `C`, over any type of instances in `Type` and with any
  encoding of them, reduces to `B` by a polynomial-time many-one reduction. These are
  the library's definitions and are used unchanged.
- **The problem.** `{i | Problem.IsYes i}` is the set of yes-instances defined in
  `Problem.lean`. Inputs that are not well formed are no-instances (see
  `Problem.NOTES.md`, point 3).

## The encoding `Spec.enc`

The encoding is built only from the library's standard combinators in
`Turing.MultiTapeTM`, which is what the manual recommends ("Reuse `encBits`, `encBool`,
binary `encNat`, unary `encUnary`, `encPair` and `encList` before defining another
representation"):

- `frame w` writes each bit `b` of `w` as `true, b` and then ends with `false`. Its length
  is `2·|w| + 1`, and it is self-delimiting.
- `encNat n = n.bits`: the binary digits of `n`, least significant first. `0` is the empty
  word.
- `encList e [x₁, …, xₘ] = frame (e x₁) ++ … ++ frame (e xₘ)`.
- `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.

Each type of `Problem` is encoded as the right-nested tuple of its fields, in declaration
order:

| Type | Encoding |
|---|---|
| `Atom` (`rel`, `args`) | `encAtom a = encPair encNat (encList encNat) (a.rel, a.args)` |
| `CQ` (`head`, `body`) | `encCQ q = encPair (encList encNat) (encList encAtom) (q.head, q.body)` |
| `DataExample` (`facts`, `tuple`) | `encDataExample e = encPair (encList encAtom) (encList encNat) (e.facts, e.tuple)` |
| `Instance` (`query`, `pos`, `neg`) | `enc i = encPair encCQ (encPair (encList encDataExample) (encList encDataExample)) (i.query, (i.pos, i.neg))` |

Choices and why they were made:

1. **Binary numbers.** Relation symbols, variables and values are written in binary, to
   match `Problem.size`, which counts `bits n = ⌊log₂ n⌋ + 1` per number. A unary encoding
   would be exponentially longer than `size` and would break `enc_length_le`.
2. **Self-delimiting framing.** Every component except the last one of a tuple is framed,
   and so is every list element. This makes the encoding injective, so `enc` is an
   embedding. Injectivity follows from the injectivity of `encPair` and `encList`. The
   bit strings are prefix-delimited, which is the standard way to write an annotated CQ
   (lists of atoms, lists of examples) as a single word.
3. **Lists stay lists.** Query bodies and example instances are encoded as the lists
   that `Problem` stores. Duplicate atoms and their order are encoded too, even though
   the semantics read these lists as sets. The encoding is a function of the `Instance`
   value, not of its meaning, so it does not need to pick a canonical form. A canonical
   form would only change the encoding length by a polynomial factor.
4. **No extra schema or arity data.** `Problem.Instance` has no schema or arity fields
   (`Problem.NOTES.md`, points 2 and 5), so the encoding writes none.
5. **Computable.** `enc` is an ordinary computable definition. For example,
   `#eval Spec.enc ⟨⟨[0], [⟨1, [0, 2]⟩]⟩, [⟨[⟨1, [3, 3]⟩], [3]⟩], []⟩` evaluates it.
   `scripts/CheckSpec.lean` compiles a definition that uses it.
6. **Hand-written embeddings instead of `enc_structure`.** The auxiliary embeddings
   `encAtom`, `encCQ` and `encDataExample` are written directly as `encPair` of the
   fields, with injectivity proofs. This gives the same layout that the library's
   `enc_structure` command produces (a right-nested `encPair` of the fields in
   declaration order). The explicit form makes the length computations direct.

## Size bounds

The encoding length is linear in `Problem.size` in both directions:

- `instance_bounds : Problem.size i ≤ (enc i).length ∧ (enc i).length ≤ 58 * Problem.size i`.
- So `enc_length_le` holds with `c = 58`, `d = 1`, and `size_le_enc` holds with
  `c = 1`, `d = 1`.

The proof uses `Nat.size n ≤ bits n ≤ Nat.size n + 1`, which compares the length of
`n.bits` with `Problem.bits`. Each framing step then multiplies the length by at most
2 and adds 1. The per-type bounds are `atom_bounds` (factor 3), `atoms_bounds` (7),
`cq_bounds` (7), `dataExample_bounds` (14), `dataExamples_bounds` (29) and
`instance_bounds` (58). Each lower bound holds because every number, atom, query and
example adds at least one bit to its framed encoding for each unit it adds to `size`.

## Auxiliary declarations

`Spec` also contains the encodings `encAtom`, `encCQ`, `encDataExample`, and the lemmas
`size_le_bits`, `bits_le_size`, `length_encNat`, `one_le_bits`, `length_encList_le`,
`sum_le_length_encList`, `nats_bounds`, `one_le_atom_size`, and the `*_bounds` lemmas
above. All of them are proved in full. `MainStatement` is only stated: it is neither
proved nor assumed.
