# Notes on `Spec.lean`

`Spec.lean` states the hardness part of Proposition 5.7 of the conference paper (Proposition 5.8
of the full version) as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

For every fixed part `q : Problem.Param` (an alphabet `Fin n` and a language `L` with a neutral
letter such that `reduce(L)` is not local), the set of yes-instances of `RES_set(L)` is NP-hard in
the library's sense. That is, every problem in `NP`, under any encoding of its instances, has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyTimeReducible`, multitape Turing
machines) to it, with respect to the encoding `Spec.enc` of the instances `(D, k)`.

## The encoding `Spec.enc`

An instance `I = (D, k)` is encoded as

```
encPair (encList encNat3) encNat (factList D, k)
  = frame (encList encNat3 (factList D)) ++ encNat k
```

The components, all library encodings from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`, are:

* `encNat x` is the binary representation of `x`, least significant bit first (`Nat.bits x`, with
  length `Nat.size x`, so `0` is the empty word).
* `encNat3 (v, a, v') = frame (encNat v) ++ frame (encNat a) ++ encNat v'` encodes one fact
  `v -a-> v'`.
* `frame w` writes each bit `b` of `w` as `true b` and ends with `false`. It is self-delimiting,
  with length `2|w| + 1`.
* `encList e [x₁, …, x_m] = frame (e x₁) ++ … ++ frame (e x_m)` encodes a list.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y` encodes a pair.

`factList D` lists the facts of `D` in increasing lexicographic order of `(v, a, v')`, with no
repetition. It sorts the image of `D` in `Lex (ℕ × Lex (ℕ × ℕ))` with `Finset.sort`, then maps
back to triples.

### Choices

1. **A canonical order for the set of facts.** A database is a `Finset`, which has no order, and
   `Finset.toList` is noncomputable. The encoding has to be a computable function of the set, so
   the facts are listed in one fixed order: sorted lexicographically by source node, label, then
   target node. That makes the encoding a function of the set and injective. Lexicographic
   sorting is a standard, polynomial-time-computable canonical form. Bit strings that list facts
   out of order, or that repeat a fact, are not encodings of any instance.
2. **Numbers in binary.** Node names, labels and the threshold `k` are all written in binary, as
   `Problem.size` counts them (`bitLength`). `k` is in binary, not unary, which matches the
   problem's size measure.
3. **Labels are encoded as given.** A label is the natural number stored in the fact, even when it
   is `≥ n`. The encoding does not depend on the fixed part `q`, as `MainStatement` needs (`Spec.enc`
   is one encoding for all `q`). Such instances are no-instances by `Problem.IsYes`, as
   `Problem.NOTES.md` explains.
4. **Library building blocks.** The encoding uses only `encNat`, `encPair` and `encList`, the
   library's standard encodings of numbers, pairs and lists. These come with `ListEncoding` and
   `PairEncoding` capabilities, so polynomial-time maps into instances can be certified with the
   library's tools.
5. **Computability.** `Spec.enc` is a computable definition; `scripts/CheckSpec.lean` compiles it.
   For example, `Spec.factList {(3,1,0), (0,2,5), (0,1,7)}` evaluates to
   `[(0,1,7), (0,2,5), (3,1,0)]`.

## Size bounds

`Spec.length_enc` computes the exact length:

```
|enc (D, k)| = 2 · Σ_{(v,a,v') ∈ D} (2 · (2|v| + 1 + 2|a| + 1 + |v'|) + 1) + 1 + |k|
```

Here `|x| = Nat.size x`. Since `Nat.size x ≤ bitLength x ≤ Nat.size x + 1`, this gives:

* `Spec.enc_length_le`: `|enc i| ≤ 11 · (size i + 1)`, i.e. `c = 11`, `d = 1`;
* `Spec.size_le_enc`: `size i ≤ |enc i| + 1`, i.e. `c = 1`, `d = 1`.

So the encoding length and `Problem.size` are linearly related. Both bounds are proved in full,
using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Auxiliary declarations (namespace `Spec`)

| Declaration | Role |
|---|---|
| `lexKey`, `unLex` | The embedding of facts into `Lex (ℕ × Lex (ℕ × ℕ))` used for sorting, and its inverse. |
| `factList` | The sorted list of the facts of a database. |
| `mem_factList`, `nodup_factList`, `toFinset_factList` | The list has exactly the facts of `D`, without repetition. |
| `length_encList`, `factLen`, `length_enc` | The exact length of the encoding. |
| `size_le_bitLength`, `bitLength_le` | Comparison of `Nat.size` with `Problem.bitLength`. |

`MainStatement` is neither proved nor assumed anywhere.
