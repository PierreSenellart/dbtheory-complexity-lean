# Notes on `Spec.lean`

`Spec.lean` states Theorem 25 of Oriol, *Conjunctive Query Containment with Safe Negation and
TGD One-Boundedness* (ICDT 2026): "Deciding whether a full-ded `t` is uniformly one-bounded is
EXPTIME-hard". It uses the problem `Problem.IsYes` of `Problem.lean`, an encoding `Spec.enc` of
its instances as bit strings, and the cslib-frontier notions of exponential time and
polynomial-time hardness:

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
```

`MainStatement` is stated only. It is not proved, and nothing in the file assumes it.

## What the statement says

* `Cslib.Complexity.EXP enc` is `⋃ k, DTIME enc (fun n => 2 ^ n ^ k)`: the problems that a
  deterministic multitape Turing machine decides in time `O(2 ^ n ^ k)` for some `k`, where `n` is
  the length of the encoded instance. This is the class EXPTIME of the paper.
* `PolyTimeHard C encB B` says that every problem `A ⊆ α` in `C enc`, for every type `α : Type`
  and every encoding `enc : α ↪ List Bool`, reduces to `B` by a polynomial-time many-one
  (Karp) reduction. The reduction is a function `f : α → Problem.Instance`, computable in
  polynomial time relative to `enc` and `Spec.enc`, with `a ∈ A ↔ f a ∈ B`. The paper says only
  "EXPTIME-hard". Polynomial-time many-one reductions are the standard notion for that phrase.
* `B = {i | Problem.IsYes i}`: the dependencies that are full, are deds, and are uniformly
  one-bounded (see `Problem.NOTES.md`).

## The encoding

The encoding is built from the library's primitive encodings (namespace `Turing.MultiTapeTM`):

* `encNat n = n.bits`: the binary digits of `n`, least significant first, with no leading zeros
  (`encNat 0 = []`). Its length is `Nat.size n`.
* `frame w`: each bit `b` of `w` becomes `true, b`, and a final `false` is appended. Its length is
  `2 |w| + 1`. The word is self-delimiting.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
* `encList e [x₁, …, xₖ] = frame (e x₁) ++ … ++ frame (e xₖ)`.

The three encodings below are produced by the library's `enc_inductive` and `enc_structure`
commands. These commands also produce injectivity proofs, `simp` lemmas that unfold the
encodings (`encTerm_apply`, `encAtom_apply`, `encInstance_apply`), and `fun_prop` rules that
compute and project in polynomial time under these encodings.

| Declaration | Type | Word |
|---|---|---|
| `Spec.encTerm` | `Problem.Term ↪ List Bool` | `var v ↦ false :: encNat v`, `const c ↦ true :: encNat c` |
| `Spec.encAtom` | `Problem.Atom ↪ List Bool` | `encPair encNat (encList encTerm) (pred, args)` |
| `Spec.encInstance` | `Problem.Instance ↪ List Bool` | `encPair (encList encAtom) (encList encAtom) (lhs, rhs)` |
| `Spec.enc` | `Problem.Instance ↪ List Bool` | `encInstance` |

`enc_inductive` tags constructor `i` of a two-constructor type with one bit: `false` for the
first constructor (`var`) and `true` for the second (`const`). A constructor with a single field
carries that field's encoding with no frame, so `encTerm` is exactly `encSum encNat encNat`
applied to the tagged index. `enc_structure` encodes a structure as the right-nested
`encPair` of its fields in declaration order.

`Spec.enc` is a computable `def`. `scripts/CheckSpec.lean` compiles a definition that uses it,
and `#eval` returns the expected words. For example, `encTerm (.var 2) = [false, false, true]`
and `encTerm (.const 0) = [true]`.

### Choices

1. **Binary indices.** Predicate names, variables and constants are natural numbers written in
   binary. This matches `Problem.size`, which charges `Nat.size` for each index. With binary
   indices, the encoding length and the size are within constant factors of each other (see
   below). Unary indices would make the encoding exponentially longer than `Problem.size`.
2. **Self-delimiting framing instead of separators.** Each atom inside a list, each term inside
   an argument list, and each component of a pair except the last is framed. This makes the
   encoding injective without a fixed alphabet of separators, at a cost of a factor of 2 per
   level of nesting.
3. **Arity is implicit.** The arity of an atom is the number of argument terms in its list, as in
   `Problem.Atom`. No arity is written separately, and no consistency between atoms that use the
   same predicate name is required. Arities are unbounded, as in the paper's setting.
4. **Lists, not sets.** The two sides of a dependency are encoded as lists, in order and with
   any repetitions, exactly as `Problem.Instance` represents them. The encoding is injective on
   `Problem.Instance`, so every instance has exactly one encoding.
5. **All instances are encoded.** Dependencies that are not full or not deds are encoded too.
   They are no-instances of `Problem.IsYes` (choice 1 of `Problem.NOTES.md`). Hardness is
   therefore stated for the whole set `{i | Problem.IsYes i}` over all of `Problem.Instance`.
   Words that encode no instance are irrelevant, because classes and reductions in the library
   are relative to the embedding.
6. **Reuse of library encodings.** Building only from `encNat`, `encPair` and `encList`, through
   the library's generators, ties the representation to the conventions under which the
   library's polynomial-time certificates are stated.

## Size bounds

The following are proved in `Spec.lean`:

* `length_encTerm`: `(encTerm t).length = t.size`. The tag bit accounts for the `1` in
  `Term.size`, and `encNat` accounts for the `Nat.size` of the index.
* `length_encAtom`:
  `(encAtom a).length = 2·Nat.size a.pred + 1 + Σ_{t ∈ args} (2·t.size + 1)`. Since every term
  has size at least 1, this gives `a.size ≤ (encAtom a).length ≤ 3·a.size`.
* `length_enc`:
  `(enc i).length = 2·Σ_{a ∈ lhs} (2|encAtom a| + 1) + 1 + Σ_{a ∈ rhs} (2|encAtom a| + 1)`.

From these:

* `enc_length_le` holds with `c = 14` and `d = 1`: `(enc i).length ≤ 14·(size i + 1)`.
* `size_le_enc` holds with `c = 1` and `d = 1`: `size i ≤ (enc i).length + 1`.

So the encoding length and `Problem.size` are linearly related. Both proofs are complete. The
axioms reported for them are only `propext`, `Classical.choice` and `Quot.sound`.
