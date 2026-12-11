# Notes on `Spec.lean`

## The statement

```lean
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
```

This is Theorem 3.5 of the published paper (Theorem 3.12 of the full version), combined
complexity: model checking of linear Boolean FC-Datalog is `PSPACE`-complete when both the
program `P` and the word `w` are input. The problem is `Problem.IsYes`, as defined in
`Problem.lean`: `P` is a well-formed Boolean, linear FC-Datalog program and `w ∈ L(P)`.

`Cslib.Complexity.PSPACEComplete` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Classes/Space.lean`) is `PolyTimeComplete @PSPACE`. It
holds when both of the following are true:

* the set is in `PSPACE Spec.enc`: some Boolean function deciding it is computable by a
  deterministic multitape Turing machine over a binary alphabet, using space polynomial in
  `(Spec.enc i).length`;
* it is `PSPACE`-hard: every problem in `PSPACE`, under any encoding of its instances, reduces
  to it by a polynomial-time many-one reduction.

`MainStatement` is stated, not proved and not assumed.

## The encoding `Spec.enc`

`Spec.enc` is built only from the library's encoding primitives in `Turing.MultiTapeTM`:

* `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`). The
  number `0` is the empty word.
* `frame w`: each bit `b` of `w` becomes `true, b`, and a final `false` is added, so the length
  is `2|w| + 1`. This makes the boundary of `w` self-delimiting.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`.

Each type of `Problem` is encoded as follows:

| Object | Encoding |
|---|---|
| `Sym.term a` / `Sym.var x` (`Spec.encSym`) | tag bit `false` / `true`, then `encNat a` / `encNat x` |
| `Atom.eq x α` (`Spec.encAtom`) | tag bit `false`, then `encPair encNat (encList encSym) (x, α)` |
| `Atom.rel R ys` (`Spec.encAtom`) | tag bit `true`, then `encPair encNat (encList encNat) (R, ys)` |
| `Rule` (`Spec.encRule`) | `encPair encNat (encPair (encList encNat) (encList encAtom))` of `(headRel, headArgs, body)` |
| `Program` (`Spec.encProgram`) | `encPair encNat (encPair (encList (encPair encNat encNat)) (encPair encNat (encList encRule)))` of `(univ, relations, ans, rules)` |
| `Instance` (`Spec.enc`) | `encPair encProgram (encList encNat)` of `(program, word)` |

Choices made:

1. **Binary numbers.** Terminals, variables, relation symbols, arities, `u` and `Ans` are all
   written in binary with `encNat`. This matches `Problem.size`, which counts each number by its
   binary length `numSize`. The empty encoding of `0` is not ambiguous, because every number
   sits inside a frame or comes right after a tag bit, and is the last component of its
   enclosing word.
2. **Field order.** Components appear in the order of the fields of the Lean structures:
   `Rule` is `(headRel, headArgs, body)`, `Program` is `(univ, relations, ans, rules)`, and
   `Instance` is `(program, word)`. The tuples are right-nested, as produced by `encPair`.
3. **Tags for sum types.** The two constructors of `Sym` and of `Atom` are distinguished by one
   leading tag bit, `false` for the first constructor and `true` for the second. This is the
   convention of the library's `encSum`.
4. **Lists stay in order.** Lists are encoded in their given order and with their repetitions:
   the rules of a program, the atoms of a body, the declared relations, the head arguments,
   the symbols of a pattern and the letters of the word. The encoding is therefore of the
   `Problem.Instance` data itself, not of a normalized program. Two instances that differ only
   in the order of their rules get different codes.
5. **Ill-formed inputs.** Every value of `Problem.Instance` has a code, including programs that
   are not well formed or not linear. As in `Problem.lean`, those are no-instances of
   `Problem.IsYes`. Every bit string that is not in the image of `Spec.enc` is outside the
   domain and plays no role in `PSPACEComplete`, which quantifies over instances.
6. **Injectivity and computability.** Injectivity follows from the injectivity of the library
   primitives (`encNat`, `frame`, `encPair`, `encList`), together with a case analysis on the
   tag bits. `Spec.enc` is a plain computable definition, since `Nat.bits` and list operations
   are computable.

## Size bounds

The length of the encoding is linear in `Problem.size`, in both directions:

* `Spec.enc_length_le`: `(enc i).length ≤ 32 * (Problem.size i + 1)`, with witnesses
  `c = 32`, `d = 1`.
* `Spec.size_le_enc`: `Problem.size i ≤ (enc i).length + 1`, with witnesses `c = 1`, `d = 1`.

The proofs use the following facts:

* `(encNat n).length ≤ numSize n ≤ (encNat n).length + 1`;
* the length of a framed list is `Σ (2|e a| + 1)`;
* each object's `size` adds 1 per constructor, which pays for the tag bits and frame
  terminators.

The auxiliary lemmas (`length_encNat_le`, `numSize_le_length_encNat`, `length_encList_le`,
`sum_le_length_encList`, and the per-type bounds for symbols, atoms, rules and programs) are in
the `Spec` namespace.
