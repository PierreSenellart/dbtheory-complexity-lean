# Notes on `Spec.lean`

`Spec.lean` states Theorem 33 of Suciu, Wang, Zhang, *Semantic foundations of equality
saturation*:

> The following problem is undecidable: Instance: A term rewriting system R.
> Question: Does EqSat terminate with R and G for all E-graphs G?

It uses the problem `Problem.Instance` / `Problem.IsYes` of `Problem.lean`:

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

This is how Mathlib and cslib-frontier state undecidability: `ComputablePred p` means some
total computable `Bool`-valued function decides `p` (Mathlib's `ComputablePred`, through
`Computable`/`Partrec` on natural-number codes). For example, the library's Post
correspondence and Wang tiling undecidability results are stated this way. The only
choice left is the coding `Spec.primcodable : Primcodable Problem.Instance`.

## The coding

The coding is built bottom-up. Every level is a computable bijection with ℕ, or one of
Mathlib's standard `Primcodable` constructions.

1. **Patterns (`Problem.Pat`).** Mathlib has no `Primcodable` instance for this nested
   inductive type. `Spec.lean` defines an explicit bijection `patEquiv : Pat ≃ ℕ`:
   - `patToNat (var x) = 2 * x`
   - `patToNat (app f ps) = 2 * Nat.pair f (patListToNat ps) + 1`
   - `patListToNat [] = 0`
   - `patListToNat (p :: ps) = Nat.pair (patToNat p) (patListToNat ps) + 1`

   The even/odd bit tells variables from applications. `Nat.pair` is Mathlib's Cantor-style
   pairing bijection `ℕ × ℕ ≃ ℕ`. The list coding `patListToNat` is exactly Mathlib's coding of
   lists (`Encodable.encodeList`), applied to the codes of the elements. This is proved as
   `encode_patList`, so the code of `app f ps` is `2 * Nat.pair f ⌜ps⌝ + 1`, with `⌜ps⌝` the
   standard code of the list (`encode_pat_app`).

   The inverse, `natToPat` / `natToPatList`, is defined by well-founded recursion on the code.
   Both round trips are proved (`natToPat_patToNat`, `patToNat_natToPat`), so `Pat` is
   `Denumerable` (`Denumerable.mk' patEquiv`). Its `Primcodable` structure is Mathlib's
   `Primcodable.ofDenumerable`: `encode = patToNat` and `decode n = some (natToPat n)`.

   As a check that the coding is natural, the constructors `Pat.var` and `Pat.app` are proved
   primitive recursive under it (`primrec_var`, `primrec_app`).

2. **Rules (`Problem.Rule`).** A rule is coded as the pair `(lhs, rhs)`, through
   `ruleEquiv : Rule ≃ Pat × Pat` and `Primcodable.ofEquiv`. It uses Mathlib's product coding
   `Nat.pair ⌜lhs⌝ ⌜rhs⌝`.

3. **Instances (`Problem.Instance`).** An instance is coded as the pair `(sig, rules)`,
   through `instanceEquiv : Instance ≃ List ℕ × List Rule` and `Primcodable.ofEquiv`. The
   signature (a list of arities) and the list of rules use Mathlib's list coding. So
   `encode I = Nat.pair ⌜I.sig⌝ ⌜I.rules⌝` (`encode_instance`).

`Spec.primcodable` is a `def` (marked `@[instance_reducible]`), not a global instance on
`Problem.Instance`. `MainStatement` passes it explicitly. Instances are declared for `Pat` and
`Rule` because the product and list constructions need them.

## Choices and their justification

- **Every natural number codes a pattern.** The pattern coding is a bijection, not merely an
  injection. So decoding never fails at the level of patterns, and `Primcodable` holds
  directly by `ofDenumerable`. Decoding an instance never fails either: lists and pairs of
  denumerable types are decoded by Mathlib's bijective codings.
- **Raw data, not well-formed data.** The coding covers all values of `Problem.Instance`,
  including ill-formed ones: symbols outside the signature, wrong arities, or
  `Var(rhs) ⊄ Var(lhs)`. These are exactly the values that `Problem.lean` declares to be
  no-instances (Problem.NOTES.md, choice 2). Checking well-formedness is a decidable
  syntactic test on codes, so this does not change what is decidable about the
  well-formed instances.
- **Computability of the coding.** `patToNat` is defined by structural recursion, and
  `natToPat` by well-founded recursion that the compiler accepts. Both are compiled
  definitions, so the coding and its inverse are computable. The check script verifies this
  by compiling `encode` and `decode` for `Spec.primcodable`. The result is also a genuine
  `Primcodable` structure, so `decode ∘ encode` behaves correctly at the level of codes, and
  `ComputablePred` refers to computability of the function on codes.
- **Robustness.** Lean proves that the pattern constructors are primitive recursive under this
  coding. The decoder finds the head constructor and its fields with `n % 2`, `n / 2` and
  `Nat.unpair`, which are primitive recursive operations. For these reasons any other
  standard coding of these finite syntactic objects should translate to and from this one
  by computable maps, so `ComputablePred Problem.IsYes` should not depend on which of them
  is chosen. This last point is an informal remark. Only the primitive recursiveness of the
  constructors is proved in Lean.
- **Nothing beyond the coding.** `Spec.lean` adds no hypotheses and no axioms. It does not
  restrict the instance type. `MainStatement` is exactly the required definition. It is
  neither proved nor assumed. The axioms used are only `propext`, `Classical.choice` and
  `Quot.sound` (reported by `#print axioms`).
