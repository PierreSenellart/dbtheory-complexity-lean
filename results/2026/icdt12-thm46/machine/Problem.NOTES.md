# Notes on `Problem.lean`

Source: J. Comer, V. Tannen, *The Complexity of Finding Missing Answer Repairs*.
Formalized result: Theorem 4.6, item 1 (the problem `MA^PJ_bound` with the EDB schema Σ
containing a unary and a binary relation symbol). Σ is the fixed part, and there is one decision
problem for each Σ. In this problem the query is part of the input, so the paper calls it a
"combined complexity" problem (Section 4). Σ is fixed in every setting of the paper (end of
Section 2 and the paragraph after Definition 3.2).

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `Param` | The finite EDB schema Σ (Section 2, "We fix a finite schema Σ …"), with each relation symbol's arity. It is restricted, as the hypothesis of Theorem 4.6 requires, to schemas containing a relation symbol of arity 1 and one of arity 2 (fields `hasUnary`, `hasBinary`). |
| `Fact` | A fact: an extensional atom with no variables (Section 2). |
| `Atom` | An extensional atom `F(t₁,…,tₖ)` whose terms are all variables (Section 2). In a PJ query every term is a variable. |
| `Query` | A conjunctive query: a datalog program with a single rule `S(x̄) :- α₁,…,αₙ` whose body has only extensional atoms (Section 2, Eq. (1)). |
| `Instance` | An input `⟨Q, I, a, k⟩` of `MA^L_bound` (Definition 3.2, item 2). |
| `size` | The size of the input encoding. The paper does not define it; see below. |
| `WellTyped` | A relational atom `F(t₁,…,tₖ)` with `F ∈ Σ` and `arity(F) = k` (Section 2). |
| `IsDatabase` | "An instance is a finite set of facts" (Section 2), over the schema Σ. |
| `IsPJ` | Membership in PJ, the selection-free subclass of CQ (Section 2). A rule is selection-free if it has no constants, no equality atoms, and no atom with a duplicate variable. The definition also includes the datalog rule requirement `x̄ ⊆ ⋃ var(αᵢ)` (Eq. (1)), which is the same as safety here. |
| `InAnswer` | `a ∈ Q(J)`: the standard semantics of a conjunctive query. Some assignment `g : Var → Dom` has `g(x̄) = a` and sends every body atom to a fact of `J`. |
| `IsUpdate`, `applyUpdate` | Definition 3.1. An update is `U = (Ins, Del)` with `Ins ⊆ Facts(Dom) \ I` and `Del ⊆ I`, both finite, and `I^U = (I ∪ Ins) \ Del`. |
| `IsRepair` | Definition 3.1. `U` is a repair with respect to `⟨Q, I, a⟩` if `a ∈ Q(I^U)`. |
| `IsYes` | Definition 3.2, item 2 with `L = PJ`: some repair `U` with respect to `⟨Q, I, a⟩` has `|U| = |Ins ∪ Del| ≤ k`. This is added to the well-formedness conditions on the input (`Q ∈ PJ`, `I` an instance over Σ, `len(a) = arity(Q)`). |

## Modeling choices

1. **Relation symbols.** Σ is a list of arities. Relation symbol `i` is the index `i` in this
   list. Different symbols may have the same arity. Only arities matter for the problem: names of
   relation symbols do not.
2. **Constants and variables.** Both `Dom` and `Var` (countably infinite in the paper) are encoded
   as `ℕ`. They never mix, because PJ queries contain no constants: atoms hold only variables and
   facts hold only constants. Updates may insert facts over any constants, including ones outside
   the active domain. This follows the paper ("any data (even outside the active domain …) can
   appear in repairs").
3. **The answer predicate.** The head is stored only as its tuple of variables `x̄`. The name of
   the IDB symbol `ans` does not affect the problem, and its arity is `len(x̄)`.
4. **Selection-freeness also applies to the head.** The paper says "none of its atoms contain
   duplicate variables", and the head `ans(x̄)` is an atom of the rule, so the head variables must
   also be pairwise distinct (`Q.head.Nodup`). Body atoms likewise have no repeated variable.
   "No constants and no equality atoms" holds by construction, since the `Query` type cannot
   express them.
5. **Empty bodies.** The paper does not exclude a rule with an empty body. Safety then forces an
   empty head. Such a query is allowed (it is a Boolean query that is always true).
6. **Database encoding.** The input instance `I` is given as a list of facts and read as the set
   `I.toFinset`. Repeated facts are therefore harmless, though they still count toward `size`.
7. **Well-formedness conditions are in `IsYes`, not in `Instance`.** `Instance` carries data only.
   An input counts as a no-instance if any of the following fails:
   - `Q` is a PJ query over Σ: body atoms use symbols of Σ with the right arity, there are no
     duplicate variables in any atom, and every head variable occurs in the body;
   - every fact of `I` uses a symbol of Σ with the right arity;
   - `len(a) = arity(Q)`.
8. **Inserted facts must be facts over Σ.** `Facts(Dom)` in Definition 3.1 contains only facts,
   which are extensional atoms. These are well-typed atoms over Σ, so inserted facts are required
   to be well-typed. Deleted facts come from `I`, so they are already well-typed.
9. **Size of an update.** The size is `(Ins ∪ Del).card`, as in Definition 3.1. The condition
   `Disjoint Ins I` together with `Del ⊆ I` makes `Ins` and `Del` disjoint.
10. **Input size (`size`).** The paper does not specify an encoding. Every natural number (relation
    symbol indices, variables, constants, and the bound `k`) counts as the length of its binary
    representation, with 0 counted as 1 bit. The paper also states that `k` is represented in
    binary (proof of Proposition 3.7). Each list element and each list adds one unit, which plays
    the role of a delimiter. The schema Σ is fixed and not counted.
