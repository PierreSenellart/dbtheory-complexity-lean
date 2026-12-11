# Notes on Problem.lean

The problem formalized is the one from Proposition 5.7, first sentence, of ten Cate,
Kolaitis, Lutz, *Query Repairs* (full version): on input `q₁, q₂, n`, decide whether
`edit-dist(q₁, q₂) ≤ n`. It is a decision problem as stated in the paper, so no
decision version had to be picked.

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `Fact` | A fact `R(a₁,…,a_m)` / relational atom (Sec. 2, "Database Schemas…", "Conjunctive Queries"). |
| `CQ` | A CQ `q(x) :- α₁,…,α_m` (Sec. 2, "Conjunctive Queries"): the answer-variable sequence `x` and the body atoms. Atoms have variables only as arguments (the paper allows no constants). |
| `Instance` | The input `(q₁, q₂, n)` of Prop. 5.7. |
| `numSize`, `factSize`, `cqSize`, `size` | The textbook size of the input: every relation symbol, variable and the bound `n` are counted by the length of their binary representations. The paper does not specify an encoding. |
| `DBInstance` | A database instance: a finite set of facts (Sec. 2). |
| `adom` | `adom(I)` (Sec. 2). |
| `IsHom`, `HomTo` | A homomorphism `h : (I, a) → (J, b)` of data examples (Sec. 2, "Canonical example, Homomorphism, Core"). |
| `IsCoreExample` | "A data example `e` is a core if every homomorphism `h : e → e` is surjective" (Sec. 2). |
| `IsCoreOf C I a` | `(C, a)` is a core of `(I, a)`: `C ⊆ I`, `(C, a)` is a core, and `(I,a)`, `(C,a)` are homomorphically equivalent (Sec. 2). |
| `canonInst` | The instance `I_q` of the canonical example `e_q = (I_q, ⟨x₁,…,x_k⟩)` (Sec. 2). |
| `mapInst` | Applying a variable renaming `ρ` to a set of facts, as in `ρ(core(e_{q₂}))`. |
| `EditDistLe` | `edit-dist(q₁, q₂) ≤ n` according to Definition 5.4. |
| `Safe` | The safety condition for CQs (Sec. 2). |
| `WellFormedCQ` | Safety plus Section 5's standing restriction that the answer-variable sequence has no repetitions. |
| `CommonSchema` | The queries are over one schema `S` in which each relation symbol has one arity (Sec. 2). |
| `WellFormed` | The input conditions of Def. 5.4: `q₁(x₁,…,x_k)` and `q₂(y₁,…,y_k)` are CQs of the same arity `k` over a common schema. |
| `IsYes` | Well-formed inputs with `edit-dist(q₁, q₂) ≤ n`. |

## Modeling choices

1. **Names.** Relation symbols and variables are natural numbers. An atom is a pair
   `(R, [a₁,…,a_m])`. The schema is not a separate part of the input. It is the set of
   relation symbols in the two queries, each with the arity it is used with. If a symbol
   is used with two different arities anywhere in `q₁` or `q₂`, the input is a
   no-instance (`CommonSchema`). Relation symbols of arity 0 are allowed.
2. **Body as a list.** The body of a CQ is a list of atoms. The canonical instance `I_q`
   is its set of atoms, so repeated atoms collapse, as they do in a set of facts. The
   body may be empty; safety then forces the arity to be 0.
3. **Input restrictions moved into `IsYes`.** The paper only defines `edit-dist` for
   inputs that meet these conditions. An input that violates any of them is a
   no-instance:
   - each query is safe;
   - each query's answer variables are repetition-free (Section 5's restriction);
   - both queries have the same arity;
   - both queries are over a common schema.
4. **Homomorphisms.** These are total maps `ℕ → ℕ`. Only their values on the active
   domain and on the distinguished tuple matter. The condition `h(a) = b` is
   `a.map h = b`. Surjectivity in the core definition means onto `adom(I)`.
5. **Cores.** The paper says `core(e)` is unique only up to isomorphism.
   `EditDistLe` quantifies existentially over the following:
   - a core `C₁` of `e_{q₁}`;
   - a core `C₂` of `e_{q₂}`;
   - a renaming `ρ`.

   Two cores of the same data example are isomorphic by a map that fixes the
   distinguished tuple. Such a map extends to a permutation of all variables. So the
   value `min_ρ |C₁ ⊕ ρ(C₂)|` does not depend on which cores are chosen. "Some choice of
   cores gives a value ≤ n" is therefore the same as Definition 5.4's
   `edit-dist(q₁, q₂) ≤ n`.
6. **Minimum vs. existence.** `min_ρ (…) ≤ n` is written as "there is a `ρ` with
   `(…) ≤ n`". For a well-formed input the set of admissible `ρ` is non-empty, because
   both answer sequences are repetition-free and have the same length. So the two
   formulations agree.
7. **Bijective variable renaming.** This is a permutation `ρ : Equiv.Perm ℕ` of the
   whole (infinite) variable set, with `ρ(yᵢ) = xᵢ` (`q₂.answerVars.map ρ = q₁.answerVars`).
   `⊕` is `symmDiff` on finite sets of facts.
8. **Size.** A number `m` takes `Nat.log2 m + 1` bits, so `0` takes one bit. Each atom
   and each query adds 1 for its delimiters. The bound `n` is given in binary, because
   the paper does not say it is unary.
