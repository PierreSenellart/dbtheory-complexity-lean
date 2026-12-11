# Notes on `Spec.lean`

`Spec.lean` states Proposition 15 of Hanisch & Krötzsch (ICDT 2026) as

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

This is Mathlib's notion of undecidability, the one the library also uses (for example
`not_computablePred_solvable_bool` for PCP and `not_computablePred_finSat` for
Trakhtenbrot's theorem). `ComputablePred p` means that some `Computable` function
`Instance → Bool` decides `p`. Computability on `Instance` is computability of the
corresponding partial recursive function on codes, under the `Primcodable` instance
`Spec.primcodable`. The statement says that no such decision procedure exists.

`MainStatement` is neither proved nor assumed. Every other declaration in `Spec.lean` is
fully proved, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## The coding

The coding is a **bijection** `Problem.Instance ≃ ℕ`. It is given as a `Denumerable`
instance, and `Spec.primcodable` is Mathlib's `Primcodable.ofDenumerable Instance`.
Because every natural number decodes to an instance, the `Primcodable` condition that
`encode ∘ decode` is primitive recursive holds trivially: it is the identity on `ℕ`.
Encoding and decoding are ordinary computable Lean functions; `scripts/CheckSpec.lean`
compiles both.

The coding has three layers.

1. **Filter atoms** (`Spec.atomEquiv`, `Spec.denumerableFilterAtom`). An atom is sent to
   its argument tuple, tagged by its predicate, in the sum type
   `(ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ))`:
   - `add i j l ↦ inl (i, j, l)` (the atom `i ≈ j + l`),
   - `mul i j l ↦ inr (inl (i, j, l))` (the atom `i ≈ j · l`),
   - `eqNat n i ↦ inr (inr (n, i))` (the atom `i ≈ n`).

   The sum type is then coded by Mathlib's standard `Denumerable` instances: sums by
   even/odd numbers (`inl a ↦ 2a`, `inr b ↦ 2b + 1`) and products by `Nat.pair`.
   Markers and the constant `n` of `␣ ≈ n` are therefore coded as the natural numbers
   themselves.

2. **Filter formulas** (`Spec.formulaToNat`, `Spec.formulaOfNat`, `Spec.denumerableFormula`).
   They are coded by structural recursion, with `⟪a, b⟫ = Nat.pair a b`:
   - `⊤ ↦ 0`, `⊥ ↦ 1`,
   - `atom a ↦ 3 · code(a) + 2`,
   - `F ∧ G ↦ 3 · ⟪code F, code G⟫ + 3`,
   - `F ∨ G ↦ 3 · ⟪code F, code G⟫ + 4`.

   Decoding inverts this. `0` and `1` give `⊤` and `⊥`. For `m + 2`, the residue
   `m mod 3` gives the constructor and `m / 3` gives the payload. Decoding recurses on
   the components of `Nat.unpair (m / 3)`, which are smaller than `m + 2`. The
   theorems `formulaOfNat_formulaToNat` and `formulaToNat_formulaOfNat` prove that the
   two maps are mutually inverse. The construction follows the one the library uses for
   `Cslib.Logic.FO.RawFormula`.

3. **Instances** (`Spec.instanceEquiv`, `Spec.denumerableInstance`). An instance
   `⟨k, F, G⟩` is sent to the triple `(k, F, G) : ℕ × Formula × Formula`. The triple is
   coded with Mathlib's product coding: `⟪k, ⟪code F, code G⟫⟫`.

## Choices

- **A bijection rather than an injection.** Every natural number is the code of some
  instance, so there is no "junk" code to handle. Any reasonable injective coding with
  a primitive recursive range is computably equivalent to this one, so the choice does
  not affect the meaning of `ComputablePred`. It only makes the `Primcodable` instance
  immediate.
- **Codes of ill-formed instances.** The coding covers all of `Problem.Instance`,
  including instances with `k = 0` or with markers outside `{1, …, k}`. As fixed in
  `Problem.lean`, these are no-instances of `IsYes`. They are decidable from the code,
  so they add no difficulty.
- **Numbers as themselves.** Markers, `k` and the constants `n` enter the
  code as natural numbers, through `Nat.pair`. Computability does not depend on the size
  of codes, so `Problem.size` plays no role in this statement.
- **Order of constructors.** The tags (`⊤ = 0`, `⊥ = 1`, then atom/and/or by residue
  mod 3; `add`/`mul`/`eqNat` by the sum structure) are arbitrary. Any other fixed order
  gives a primitive recursively equivalent coding.
- **Imports.** `Spec.lean` imports only `Problem`, and through it Mathlib. The
  vocabulary used (`Primcodable`, `Denumerable`, `ComputablePred`) is Mathlib's, which
  is also how the library states its undecidability results. No library module was
  needed.
