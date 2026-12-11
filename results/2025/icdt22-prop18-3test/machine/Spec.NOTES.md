# Notes on `Spec.lean`

`Spec.lean` states Proposition 18, item 3 (testability part) of the paper: the set of
instances whose expression is testable (`Problem.IsYes`) is not computable,

    def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes

`ComputablePred` is Mathlib's notion (`Mathlib/Computability/Halting.lean`): a predicate on a
`Primcodable` type is computable if its Boolean decision function is `Computable`, i.e. given by
a partial recursive function on the codes. Mathlib and cslib-frontier state undecidability
results in this form (for example `ComputablePred.halting_problem`, and the undecidability
results for the Post correspondence problem, Wang tiles and finite satisfiability in cslib-frontier). The
statement is only defined here; it is neither proved nor assumed.

## The coding `Spec.primcodable`

The coding is a **bijection** between `Problem.Instance` and `ℕ` (a `Denumerable` instance),
turned into a `Primcodable` instance with Mathlib's `Primcodable.ofDenumerable`. Every natural
number therefore codes exactly one instance. Ill-formed instances (unknown predicates, arity
mismatches, positions out of range, access patterns outside `[ar(L)]`) are ordinary instances;
`Problem.IsYes` classifies them as no-instances (Problem.NOTES.md, item 4), so the coding does
not need to exclude them.

It is assembled from three parts.

### 1. Expressions: `Spec.Expr.toNat`, `Spec.Expr.ofNat`

An expression is coded as `8 * p + t`, where `t ∈ {0,…,7}` is the index of the constructor and
`p` codes its arguments with Cantor pairing `Nat.pair`:

| expression | code |
|---|---|
| `db r` | `8 * r` |
| `ext l` | `8 * l + 1` |
| `const a` | `8 * encode a + 2` |
| `union e₁ e₂` | `8 * pair ⌜e₁⌝ ⌜e₂⌝ + 3` |
| `diff e₁ e₂` | `8 * pair ⌜e₁⌝ ⌜e₂⌝ + 4` |
| `prod e₁ e₂` | `8 * pair ⌜e₁⌝ ⌜e₂⌝ + 5` |
| `select i j e` | `8 * pair i (pair j ⌜e⌝) + 6` |
| `proj s e` | `8 * pair (encode s) ⌜e⌝ + 7` |

Here `encode : List ℕ → ℕ` is Mathlib's coding of lists, which is bijective
(`Denumerable (List ℕ)`); its inverse is `Denumerable.ofNat (List ℕ)`. The decoder `ofNat`
reads the constructor from the code modulo `8` and recurses on the components of the code
divided by `8`, which are smaller than the code (well-founded recursion on `ℕ`). The theorems
`ofNat_toNat` and `toNat_ofNat` show that the two maps are mutually inverse, giving
`Spec.Expr.equivNat : Problem.Expr ≃ ℕ` and the instance `Spec.exprDenumerable`. This follows the
pattern of Mathlib's coding of `Nat.Partrec.Code` and of cslib-frontier's coding of
`Cslib.Logic.FO.RawFormula` (constructor index in the residue, paired arguments in the quotient).

### 2. Instances as triples: `Spec.instanceEquiv`

An instance is identified with the triple of its fields,

    Problem.Instance ≃ List ℕ × List (ℕ × List (Finset ℕ × Finset ℕ)) × Problem.Expr
    x ↦ (x.dbSchema, x.accessSchema, x.expr)

(`AccessPattern` is an abbreviation for `Finset ℕ × Finset ℕ`).

### 3. Mathlib's codings of the components: `Spec.instanceDenumerable`

The triple is coded with Mathlib's `Denumerable` instances, transported along `instanceEquiv`
with `Denumerable.ofEquiv`:

* natural numbers: the identity;
* pairs: Cantor pairing `Nat.pair` (`Denumerable.prod`), so a triple `(a, b, c)` is coded as
  `pair ⌜a⌝ (pair ⌜b⌝ ⌜c⌝)`;
* lists: Mathlib's bijective list coding (`Denumerable.denumerableList`);
* finite sets of positions `Finset ℕ`: Mathlib's bijective coding `Denumerable.finset`, which
  sorts the set increasingly and codes the list of gaps `[a₁, a₂ - a₁ - 1, …]`. This is *not*
  the coding of `Finset.encodable` (which is not surjective); it is the one selected by
  instance resolution for `Denumerable (Finset ℕ)`, and its choice keeps the whole coding
  bijective;
* expressions: `Spec.exprDenumerable` above.

Finally `Spec.primcodable := Primcodable.ofDenumerable Problem.Instance`. Its `encode` is the
coding just described and its `decode n` is `some` of the inverse bijection applied to `n`.
For a `Denumerable` type the composite `encode ∘ decode` is `some`-wrapping of the identity,
so the primitive-recursiveness condition of `Primcodable` holds trivially.

## Choices and their consequences

* **Bijectivity.** A bijective coding avoids having to decide which numbers are codes; with it,
  `ComputablePred Problem.IsYes` is equivalent to the computability of the set of codes of
  yes-instances as a subset of `ℕ`.
* **Naturalness.** All constructor and field operations (building an expression from its
  parts, projecting the fields of an instance, reading the constructor of an expression) are
  primitive recursive on codes, since they are compositions of `Nat.pair`, `Nat.unpair`,
  multiplication/division/remainder by `8`, and Mathlib's list and finset codings, which are
  themselves primitive recursive. The coding is thus equivalent, up to primitive recursive
  translations, to the usual codings of the syntax, and a predicate is computable for one of
  two such codings if and only if it is computable for the other.
* **Computability of the definitions.** `toNat`, `ofNat`, `instanceEquiv` and the Mathlib
  codings used are computable Lean definitions, so `encode` and `decode` of `Spec.primcodable`
  compile (this is checked by `scripts/CheckSpec.lean`). They were also evaluated on examples
  (round trips `decode (encode x) = some x` and `encode (decode n) = n`).
* **Instances.** `Spec.exprDenumerable` and `Spec.instanceDenumerable` are declared as
  instances (needed for Mathlib's `Denumerable` instances of lists and pairs to find the coding
  of expressions). `Spec.primcodable` is a definition (marked `@[instance_reducible]`), passed
  explicitly in `MainStatement`.
* **Size.** `Problem.size` is not used by `MainStatement` (undecidability is a statement about
  computability, not about resources).
* **Axioms.** `Spec.primcodable` and `MainStatement` depend only on `propext`,
  `Classical.choice` and `Quot.sound` (the first two through the Mathlib lemmas used in the
  proofs and through `Problem`); no `sorry` or new axiom is used.
