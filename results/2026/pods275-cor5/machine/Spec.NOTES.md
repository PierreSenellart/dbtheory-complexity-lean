# Notes on `Spec.lean`

`Spec.lean` gives a coding `Spec.primcodable : Primcodable Problem.Instance` of the instances of
Corollary 5 as natural numbers. It also gives the top-level statement

    def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes

This says that no computable function, in Mathlib's sense of `Computable` (partial recursive
functions on the codes), decides `Problem.IsYes` for this coding. `Problem.IsYes` covers the
two input restrictions of the corollary (at most one inequality per query, and one schema) and
the containment `γ_s ≤∀ γ_b`. This is how Mathlib and cslib-frontier state undecidability: for
example, cslib-frontier's `Cslib.PostCorrespondence.not_computablePred_solvable_bool` and its
finite-satisfiability results are `¬ ComputablePred` statements over a `Primcodable` coding.

## The coding

Each syntactic type of `Problem.lean` is put in an explicit equivalence (`Equiv`) with a type
built from `ℕ` by `⊕`, `×` and `List`. It is then coded with `Primcodable.ofEquiv`, on top of
Mathlib's standard instances for `ℕ`, `Sum`, `Prod` and `List`:

| Type | Equivalence | Map |
|---|---|---|
| `Term` | `Spec.termEquiv : Term ≃ ℕ ⊕ ℕ` | `var x ↦ inl x`, `const c ↦ inr c` |
| `Atom` | `Spec.atomEquiv : Atom ≃ ℕ × List Term` | `⟨R, args⟩ ↦ (R, args)` |
| `CQ` | `Spec.cqEquiv : CQ ≃ List Atom × List (Term × Term)` | `⟨atoms, ineqs⟩ ↦ (atoms, ineqs)` |
| `Instance` | `Spec.instanceEquiv : Instance ≃ CQ × CQ` | `⟨γ_s, γ_b⟩ ↦ (γ_s, γ_b)` |

In concrete terms, with Mathlib's codings:
- a natural number `n` is coded as `n`;
- `inl a` is coded as `2·code(a)` and `inr b` as `2·code(b)+1`;
- a pair `(a, b)` is coded as `Nat.pair (code a) (code b)`;
- the empty list is coded as `0`, and `a :: l` as `Nat.pair (code a) (code l) + 1`.

Decoding reverses each step. Every natural number decodes to an instance, because each of these
codings is a bijection with `ℕ` and `ofEquiv` keeps that property (checked by evaluation on
`0, …, 1999`; it is not a stated theorem). `encode` and `decode` are compiled definitions, and
`scripts/CheckSpec.lean` checks this.

## Choices

1. **Coding of the syntax, not of a textual representation.** The coding is structural: it uses
   the tree of the instance as given by `Problem.Instance`, with names as natural numbers. It
   does not code a string of symbols. Every structural coding of this kind is primitive
   recursively equivalent to a reasonable textual one, so computability does not depend on this
   choice.
2. **Each name is coded by its number.** Variables, constants and relation symbols are natural
   numbers in `Problem.lean`. They are coded by Mathlib's identity coding of `ℕ`, with no
   renaming or normalization. Two instances that differ only by renaming variables have
   different codes.
3. **No restriction is built into the coding.** Instances with more than one inequality in a
   query, or with a relation symbol used at two arities, have codes like all other instances.
   As `Problem.NOTES.md` explains, they are no-instances of `IsYes`. So the decider in
   `ComputablePred` must answer on all pairs of CQ≠, which is the convention of
   `Problem.IsYes`.
4. **Order of fields.** The pair components follow the order of the structure fields: `rel`
   before `args`, `atoms` before `ineqs`, `small` before `big`. An inequality `t ≠ t'` is the
   pair `(t, t')` of `Problem.CQ.ineqs`, coded as a pair of terms.
5. **Intermediate instances.** `Spec.primcodableTerm`, `Spec.primcodableAtom` and
   `Spec.primcodableCQ` are global instances on the types of `Problem.lean`. They are the only
   codings of these types in scope. The coding of `Instance` itself, `Spec.primcodable`, is a
   plain definition (made a local instance inside `Spec.lean`), as the required statement
   passes it explicitly. It is marked `@[instance_reducible]`, as Lean recommends for
   definitions of class type.
6. **Sanity lemmas.** `Spec.lean` also proves that the constructors and projections of `Term`,
   `Atom`, `CQ` and `Instance` are primitive recursive for this coding (`Spec.primrec_var`,
   `Spec.primrec_const`, `Spec.primrec₂_atom_mk`, `Spec.primrec_atom_rel`,
   `Spec.primrec_atom_args`, `Spec.primrec₂_cq_mk`, `Spec.primrec_cq_atoms`,
   `Spec.primrec_cq_ineqs`, `Spec.primrec₂_instance_mk`, `Spec.primrec_small`,
   `Spec.primrec_big`). It also proves the round trip `Spec.decode_encode`. So the coding gives
   the usual primitive recursive access to the syntax.
7. **Imports.** `Spec.lean` imports only `Problem` (that is, Mathlib). `ComputablePred`,
   `Primcodable` and `Primcodable.ofEquiv` are Mathlib's definitions, and cslib-frontier uses
   them for its own undecidability results. So no library module is needed to state the
   result.
