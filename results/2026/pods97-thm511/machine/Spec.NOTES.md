# Notes on `Spec.lean` (Theorem 5.11, #ADORNMENTS is #P-hard)

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
```

`SharpPMetricHard encB encZ g` (cslib-frontier,
`Computability/Complexity/Classes/SharpP/Metric.lean`) says this: every function `f` in #P, with
any encoding of its instances, reduces to `g` by a *metric reduction*. A metric reduction is a
polynomial-time query map `r` and a polynomial-time recovery map `post` such that
`f a = post (a, g (r a))`. So it makes one oracle query and then post-processes the answer.
The instances of `g = Problem.count` are encoded by `Spec.enc`. Its values (natural numbers)
are encoded by the library's binary encoding `encNat`.

The form of the statement was fixed by the task. The only choice left to me was the encoding
`Spec.enc`.

## The encoding `Spec.enc`

Everything is built from the library's standard encodings in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`:

- `encNat n`: the binary digits of `n`, least significant first (`n.bits`). Its length is
  `Nat.size n`, so `encNat 0 = []`.
- `encBool b = [b]`.
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`. Here `frame w` writes each bit `x` of `w`
  as `true, x` and ends with `false`, so its length is `2·|w| + 1`.
- `encList e [a₁, …, aₖ] = frame (e a₁) ++ … ++ frame (e aₖ)`.

The components of an instance are encoded as follows:

| Value | Encoding |
|---|---|
| `Term` | `encTerm t = encPair encBool encNat (termToPair t)`. Here `termToPair (.var v) = (false, v)` and `termToPair (.const c) = (true, c)`. |
| `Atom` | `encAtom a = encPair encNat (encList encTerm) (a.pred, a.args)` |
| `Rule` | `encRule r = encPair encAtom (encList encAtom) (r.head, r.body)` |
| `Instance` | `enc i = encPair (encList encRule) encNat (i.program, i.query)` |

Each encoding is injective, because `encPair` and `encList` are injective and the structures
are determined by their fields. Each one is a plain computable definition.

### Choices

1. **Library building blocks only.** I used the standard library encodings (`encNat`,
   `encBool`, `encPair`, `encList`) rather than inventing a new bit format. These are the
   encodings that the library's polynomial-time machinery (`fun_prop`, `polytime`, the
   `PairEncoding`/`ListEncoding` capabilities) supports, so the statement uses the library's
   ordinary notion of an input string.
2. **Terms as tagged numbers.** A term is a pair (tag bit, index), with `false` for a variable
   and `true` for a constant. This mirrors the two constructors of `Problem.Term`.
3. **Binary numbers.** Predicate symbols, variables, constants and the query predicate `q` are
   all written in binary (`encNat`). This matches `Problem.size`, which charges each number its
   binary length (Problem.NOTES.md, choice 12). A unary encoding would make the input
   exponentially longer than `Problem.size` and would weaken the hardness claim.
4. **Field order.** The order of the fields follows `Problem.lean`: `(pred, args)`,
   `(head, body)`, `(program, query)`. The last field of each pair is the one that is not
   framed.
5. **No validity restriction in the encoding.** Every value of `Problem.Instance` gets an
   encoding, including invalid ones (unsafe rules, inconsistent arities, `q` not IDB).
   `Problem.count` is 0 on those. The encoding is an embedding of the whole type, as
   `SharpPMetricHard` requires.

## Size bounds

`Problem.size` and the length of `enc` are within a constant factor of each other:

- `enc_length_le`: `(enc i).length ≤ 46 · (Problem.size i + 1)`, so `c = 46` and `d = 1`.
- `size_le_enc`: `Problem.size i ≤ (enc i).length + 1`, so `c = 1` and `d = 1`.

The bounds are proved level by level, in the order term, atom, rule, instance. At each level
there is an upper bound of the form `2·|e x| + 1 ≤ K · size x`, with `K = 5, 11, 23` for
terms, atoms and rules. This is the length of the *framed* encoding. There is also a lower
bound `size x ≤ |e x| + 1`. Two generic lemmas lift these bounds to `encList`:
`length_encList_le_of` and `sum_le_length_encList_of`. The two number facts used are
`Nat.size n ≤ Nat.log2 n + 1` and `Nat.log2 n ≤ Nat.size n`, because
`Problem.bitLength n = Nat.log2 n + 1`.
