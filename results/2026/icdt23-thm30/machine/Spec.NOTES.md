# Notes on `Spec.lean`

`Spec.lean` states Theorem 30 of X. Oriol, "CQ Containment with Safe Negation, and TGD
One-Boundedness" (ICDT 2026), for the problems defined in `Problem.lean`. It also provides the
bit-string encoding of the instances that the statement uses.

## The statement

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∃ q, NPHard Spec.enc {i | Problem.IsYes q i})
```

* `NP` is `Cslib.Complexity.NP` (cslib-frontier, `Computability/Complexity/Classes/NP.lean`).
  It is defined by verifiers that run in polynomial time on multi-tape Turing machines, with
  certificates whose length is a polynomial in the length of the encoded instance.
* `NPHard` is `Cslib.Complexity.NPHard` (`Computability/Complexity/Reduction.lean`). Every
  problem in `NP`, under any encoding of its instances, reduces to the target problem by a
  polynomial-time many-one reduction.
* The fixed part `q : Problem.Param` is the bound `k` from the paper. The first conjunct gives
  membership in NP for every `k`. The second gives NP-hardness for some `k`. Together they are
  the paper's claim that the problem is NP-complete when `k` is bounded.
* Both classes are relative to `Spec.enc`. Since the library's `NP` and `NPHard` take a problem
  as a set of values of the instance type, bit strings that are not codewords are not inputs at
  all, and no convention for them is needed.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is built only from cslib-frontier's encoding combinators (namespace
`Turing.MultiTapeTM`):

* `encNat n` is the binary digits of `n`, least significant first (`Nat.bits`). Its length is
  `Nat.size n`, so `0` is the empty word.
* `frame w` doubles each bit `b` of `w` into `true, b` and appends `false`. Its length is
  `2 * |w| + 1`.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
* `encList e [x₁, …, xₙ] = frame (e x₁) ++ … ++ frame (e xₙ)`.
* `encSum e₁ e₂` writes the tag bit `false` before `inl x` and `true` before `inr y`.
* `encBits` is the identity on bit strings.

The levels are as follows.

1. **Names** (variables, constants and predicate names, all natural numbers in `Problem`) use
   `encNat`.
2. **Terms** (`Spec.encTerm`) use `encSum encNat encNat` after the map `Term.var v ↦ inl v`,
   `Term.const c ↦ inr c`. So a term is a tag bit (`false` for a variable, `true` for a constant)
   followed by the binary digits of its name.
3. **Atoms** (`Spec.encAtom`) use `encPair encNat (encList encTerm)` on `(pred, args)`. This is the
   framed predicate name, then the framed terms in argument order. The arity is the number of
   framed terms, as in `Problem.lean`, where the arity of an atom is the length of its argument
   list.
4. **Finite sets of atoms** (`Spec.encAtoms`). A `Finset` has no order, so a canonical list is
   needed. The set is mapped to the set of codewords of its atoms (`Finset.map encAtom`). That set
   is sorted in increasing lexicographic order on `List Bool`: Mathlib's `List` linear order, with
   `false < true` and a proper prefix before its extensions. The sorted list is encoded with
   `encList encBits`, so each codeword is framed. Sorting keeps the encoding computable, since no
   choice of a representative is involved. It is also injective: the sorted list determines the
   set of codewords, and `encAtom` is injective.
5. **Queries** (`Spec.enc`) use `encPair encAtoms encAtoms` on `(pos, neg)`. This is the framed
   encoding of the positive atoms followed by the encoding of the negated atoms.

`enc` is an ordinary computable `def`. Its injectivity follows from the injectivity of each
level. The check script compiles a definition that calls it, and `#eval` of `enc` on sample
queries returns bit strings.

## Size bounds

Exact length formulas are proved at every level:

* `|encTerm t| = 1 + size(name)`;
* `|encAtom a| = 2·size(pred) + 1 + Σ_args (2·|encTerm t| + 1)`;
* `|encAtoms s| = Σ_{a ∈ s} (2·|encAtom a| + 1)`;
* `|enc q| = 2·|encAtoms pos| + 1 + |encAtoms neg|`.

Here `size` is `Nat.size`, the binary length. `Problem.numSize n = max 1 (Nat.size n)` differs
from it only at `n = 0`. The formulas give the following bounds.

* `enc_length_le`, with `c = 14` and `d = 1`. The chain is `|encTerm t| ≤ Term.size t`, then
  `|encAtom a| ≤ 3·Atom.size a`, then `|encAtoms s| ≤ 7·Σ Atom.size`, so
  `|enc q| ≤ 14·(size q + 1)`.
* `size_le_enc`, with `c = 1` and `d = 1`. The chain is `Term.size t ≤ 2·|encTerm t|`, then
  `Atom.size a ≤ 2·|encAtom a|`, then `Σ Atom.size ≤ |encAtoms s|`, so `size q ≤ |enc q| + 1`.

The encoding length and `Problem.size` are therefore linearly related.

## Choices

* **Library combinators instead of a hand-written serializer.** Built from `encNat`, `encSum`,
  `encPair`, `encList` and `encBits`, the encoding has the same shape as the encodings the
  library uses for its own problems.
* **Binary names.** Names are in binary, as in `Problem.size`. A unary encoding would not be
  polynomially related to `Problem.size`.
* **Canonical order of set elements.** The atoms of each set are ordered lexicographically by
  their codewords. Any fixed, computable order would do. This one needs no order on `Atom` and
  uses only Mathlib's `Finset.sort`.
* **Positive atoms before negated atoms.** This follows the field order of `Problem.Query`.
* **Imports.** `Spec.lean` imports `Problem` and the cslib-frontier modules that define `NP`,
  `NPHard` and the encodings: `Complexity.Classes.NP`, `Complexity.Reduction` and
  `Machines.Turing.MultiTape.Encodings.Sum`.
* **Comment on `MainStatement`.** The definition is the required text. A plain (non-doc) comment
  above it states what it says.
