# Notes on Problem.lean

Formalized problem: `MA^L_dec` (the missing answer decision problem, Definition 3.2 item 1 of
Comer & Tannen, "The Complexity of Finding Missing Answer Repairs") for
`L ∈ {Datalog, sp-Datalog}` (Corollary 4.3, item 2). The input is `⟨Q, I, a⟩`, and the
question is whether some repair `U` with respect to `⟨Q, I, a⟩` exists.

## Definitions and the paper's counterparts

| Lean | Paper |
|---|---|
| `QueryLang` (`datalog`, `spDatalog`) | the classes `Datalog` and `sp-Datalog` (Section 2) |
| `Schema`, `Param` | the fixed finite EDB schema `Σ` (Section 2; "In both the data and combined complexity settings, we consider the schema Σ … to be fixed") together with the class `L` |
| `Term` | terms, elements of `Var ∪ Dom` (Section 2) |
| `IdbSym` | intensional relation symbols in the infinite schema `S`, each with an arity |
| `Literal` | atoms/literals of datalog rules (Eq. (1)) and semi-positive datalog rules: extensional and intensional atoms, equality atoms `s = t`, negated extensional atoms, inequality atoms `s ≠ t` |
| `Rule` | a datalog rule `S(x) :- α₁, …, αₙ` |
| `Program` | a datalog program: a finite sequence of rules with a designated answer predicate `ans_P` |
| `Fact` | a fact (extensional atom with no variables) |
| `Instance` | the measured input `⟨Q, I, a⟩` (Definition 3.2) |
| `Literal.AllowedIn`, `Literal.ArityOk`, `Rule.WellFormed`, `Program.WellFormed` | syntactic conditions of Section 2: `len(x) = arity(S)`, arities, `x ⊆ var(body)`, safety, "every IDB in a body occurs in some head", and which literals each class allows |
| `FactWellFormed` | facts over `Σ` with the correct arity |
| `Term.eval`, `Literal.HoldsExt`, `Derives`, `InAnswer` | the semantics `Q(I)` of a (semi-positive) datalog program |
| `Update`, `Update.IsUpdateFor`, `Update.apply`, `Update.IsRepair` | Definition 3.1: update `U = (Ins, Del)` with `Ins ⊆ Facts(Dom) \ I` and `Del ⊆ I` both finite, `I_U = (I ∪ Ins) \ Del`, repair iff `a ∈ Q(I_U)` |
| `IsYes` | `MA^L_dec`: there exists a repair with respect to `⟨Q, I, a⟩` |
| `size` | the usual encoding length of `⟨Q, I, a⟩` |

## Modeling choices

1. **Fixed part.** `Param` holds the query class `L` and also the EDB schema `Σ`. The paper
   fixes `Σ` in both the combined and the data complexity settings, so `Σ` is not measured. It is
   a parameter (a list of arities, where the EDB symbol `R_i` has arity `Σ[i]`) rather than one
   arbitrarily chosen schema. So there is one problem for each pair `(L, Σ)`.
2. **Constants and variables.** `Dom` and `Var` are both modeled by `ℕ`; they are countably
   infinite, as in the paper. EDB symbols are indices into `Σ`. IDB symbols are pairs
   `(name, arity)`, so that `S` has infinitely many symbols of each arity.
3. **Input restrictions are placed in `IsYes`.** The paper requires `Q ∈ L`, `I` an instance
   over `Σ`, and `len(a) = arity(Q)`. `Instance` holds raw data only, and `IsYes` requires:
   - `Program.WellFormed L Σ Q`: for every rule, `len(x) = arity(S)` for the head; every body
     literal is allowed in `L` and has the arity given by `Σ` or by the IDB symbol;
     `x ⊆ var(body)`; safety; every IDB symbol used in a body occurs in the head of some rule.
   - every fact of `I` has an EDB symbol of `Σ` and the matching arity;
   - `len(a) = arity(ans_P)`.
   An input that violates any of these is a no-instance.
4. **Allowed literals.** Datalog rule bodies may contain extensional atoms, intensional atoms
   and equality atoms. The paper's Eq. (1) speaks of positive literals with `rel(α) ∈ Σ ∪ S`,
   but it explicitly uses equality atoms in Datalog rule bodies (e.g., to simulate constants in
   heads, and in the Appendix). sp-Datalog also allows negated *extensional* atoms and
   inequality atoms `s ≠ t`. Negated IDB atoms and negated equalities are not allowed (an
   inequality atom covers the latter).
5. **Safety.** The paper says "every variable in each rule appears in some positive literal in
   the body of the rule", and a positive literal is any atom. We follow this literally: a
   variable counts as covered if it occurs in an extensional, intensional or equality atom of the
   body. Negated atoms and inequalities do not cover a variable.
6. **Head.** The head arguments are variables, and repeated variables are allowed (`x` is "a
   tuple over Var"). Empty bodies are allowed; safety then forces a head with no variables.
   `ans_P` need not occur in a head; if it does not, the answer is empty.
7. **Semantics.** The paper gives no explicit semantics beyond the standard one and the
   equivalence with unfoldings (Theorem 5.7). We use the standard least-fixpoint (minimal-model)
   semantics, defined as the inductive predicate `Derives`. A rule fires under an assignment
   `ν : Var → Dom` when:
   - every positive EDB atom of the body is a fact of `J`;
   - every IDB atom of the body was already derived;
   - equalities hold;
   - negated EDB atoms are not facts of `J`;
   - inequalities hold.

   Assignments range over all of `Dom` (not only the active domain), as in the paper's
   definition of assignments as maps `Var → Dom`. A total `ν` is used in place of a partial one;
   only the rule's variables matter. Negation applies only to EDB atoms, so this is the usual
   semantics of semi-positive Datalog.
8. **Updates.** `Ins` and `Del` are `Finset`s of facts. Every inserted fact must be a fact over
   `Σ` with the correct arity ("Facts(Dom)") and must not be in `I`, and `Del ⊆ I`. The repaired
   instance is `(I ∪ Ins) \ Del`. A repair needs no size bound.
9. **Instance encoding.** The input instance `I` is given as a `List` of facts and read as the
   set `x.inst.toFinset`. Duplicate entries do not change the set and only increase `size`.
10. **Size.** `size` is the length of a straightforward encoding of `⟨Q, I, a⟩`:
    - every natural number (constants, variable names, EDB indices, IDB names and arities)
      counts as the length of its binary representation (`max 1 (Nat.size n)`);
    - every list, term, literal and fact adds a constant overhead.
