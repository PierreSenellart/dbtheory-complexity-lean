# Notes on `Problem.lean`

The formalized problem is `SVC_q^R` from Proposition 7.3 of the paper (Proposition 60 of the full
version, i.e. the claim on `q`). For a fixed Boolean CQ `q`, the input is a partitioned database
`D = Dn ⊎ Dx` and a fact `α ∈ Dn`. The output is the Shapley value `Sh(Dn, ξ^R_{q,Dx}, α)`, where `ξ^R_{q,Dx}(S)` is
"the size of the smallest `Γ ⊆ S` such that `(S \ Γ) ∪ Dx ⊭ q`". This definition is in §7.1 of
the paper and §8.1 of the full version. The Shapley value is defined in §3.2, Equations (1) and (2), and
`SVC_C^★` / `SVC_q^★` are defined at the end of §3.2.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Term`, `Atom`, `Fact` | Preliminaries (§2): terms are constants or variables; an atom is `R(t̄)`; a fact is an atom containing only constants. |
| `CQ`, `CQ.vars`, `consts` | A CQ `q = ∃x̄ φ` with `φ` a conjunction of atoms and `x̄ = vars(φ)`; `vars(·)` and `const(·)`. |
| `Term.apply`, `Atom.apply`, `extend` | The image of an atom under a mapping of terms that is the identity on constants. |
| `Models D q` | `D ⊨ q` iff there is a homomorphism `h : term(q) → term(D)` with `R(t̄) ∈ atoms(q) ⇒ R(h(t̄)) ∈ D` and `h(c) = c` on constants (full version, §2). |
| `xiR q Dx S` | The wealth function `ξ^R_{q,Dx}(S)` (analogue of `I_R`, §7.1). |
| `scaledShapley q I` | `|Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)`, computed with the subset form of the Shapley value (Equation (2) with `c(|B|,|P|) = |B|!(|P|-|B|-1)!/|P|!`, equivalent to Equation (1)), multiplied by `|P|! = |Dn|!`. |
| `Case` | The cases of the result. The description asks only for the claim on `q`, so there is one case: `Case.single`. |
| `Param` | The fixed part: the CQ `q` (data complexity: `SVC_q^R` has one problem per query `q`), plus the case component. |
| `caseOf` | Projection to the case. |
| `Instance` | The measured part: `endo` = `Dn`, `exo` = `Dx`, `alpha` = `α`. |
| `size` | Textbook size of the input (see below). |
| `Valid` | The conditions the paper puts on inputs (see below). |
| `count p I` | `|Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)` on valid inputs, and `0` otherwise. |

## From the rational value to the natural number `count`

On a valid input, the value asked for by `SVC_q^R` is the rational
`Sh(Dn, ξ^R_{q,Dx}, α) = count p I / |Dn|!`, and `count p I = |Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)`.
Both directions only need `|Dn|!`, where `|Dn|` is the number of endogenous facts in the instance
(at most `size I`). `|Dn|!` has `O(n log n)` bits, so it can be computed in polynomial time, and
so can one multiplication or division by it. Each value therefore determines the other.

`count` is a natural number: `ξ^R_{q,Dx}` is monotone (`q` is monotone), and adding one fact
raises it by at most 1. So each marginal contribution `ξ^R(B ∪ {α}) − ξ^R(B)` is 0 or 1, and
the integer sum in `scaledShapley` is non-negative. `Int.toNat` therefore does not change it. The
sum is computed in `ℤ` so that it matches the paper's formula exactly.

## Modeling choices

1. **Encoding of symbols.** Relation names, constants and variables are natural numbers.
   Variables and constants are told apart by the `Term` constructors, which matches the paper's
   disjoint sets `Const` and `Var`.
2. **Schema.** The paper fixes a finite schema `Σ` that gives each relation symbol an arity. Here
   a relation symbol is a name together with its arity, and the arity is read off as the length
   of the argument list. So `R(a)` and `R(a,b)` use different relation symbols, and nothing is
   ever ill-typed. Any finite database and query use finitely many symbols, so they lie over a
   finite schema, which is the one the paper speaks of. The schema is not a separate component of
   `Param`. Facts over symbols outside the query are allowed in the database (the paper's proofs
   also allow them, e.g. "all atoms in D_in have predicates in {R,S,T}" is only assumed w.l.o.g.).
3. **Queries.** `Param` ranges over all Boolean CQs, which may contain constants. The result says "there
   exists a CQ `q`", so the family of problems is indexed by all CQs, and no specific query from
   the proof is singled out. The atom list may be empty, which gives the always-true query; for
   it every input violates `Dx ⊭ q`, so `count` is 0 (see item 5).
4. **The homomorphism in `Models`.** Following the paper, a homomorphism is a map
   `term(q) → term(D)` that is the identity on constants. It is represented by its restriction to
   `vars(q)`, with values in `const(D)` (an element of `Finset.pi`), and extended by `0` outside
   `vars(q)`; that extension never affects the result. This makes `Models` decidable, so all
   definitions can be computed.
5. **Restrictions on inputs (`Valid`); `count = 0` when one fails.**
   - `Dn` and `Dx` must be disjoint, because `D` is *partitioned* into `Dn` and `Dx`.
   - `α ∈ Dn`, because the problem takes "a fact `α ∈ Dn`".
   - `Dx ⊭ q`. If `Dx ⊨ q`, no `Γ ⊆ S` gives `(S \ Γ) ∪ Dx ⊭ q`, so `ξ^R_{q,Dx}` is undefined.
     It also fails the requirement `ξ(∅) = 0` of a cooperative game (§3.2), so the Shapley value
     is undefined too. The paper gives no convention here for `ΞR`. (For `Ξdr` it sets the wealth
     to 0 when `Dx ⊨ q`. Applying the same convention here would also make the value, and hence
     `count`, equal to 0.)
   On inputs that violate any of these conditions, `count` is `0`. When `Dx ⊭ q`, `Γ = S` always
   qualifies, so the minimum in `xiR` exists. The default `0` in `WithTop.untopD 0` is reached
   only when `Dx ⊨ q`, which `count` never evaluates.
6. **Representation of the instance.** `Dn` and `Dx` are `Finset Fact` (databases are finite
   sets of facts). `α` is a separate `Fact` field; it must belong to `Dn` (item 5).
7. **Size.** `size I` is the sum over all facts of `Dn`, of `Dx`, and the fact `α`, of
   `1 + bitLength(relation name) + Σ bitLength(constant)`, where
   `bitLength n = max 1 (length of the binary representation of n)`. That is, it is the length of a
   standard encoding of the facts with constants written in binary, up to a constant factor. The paper does not
   give numbers in unary. The query is fixed, so it is not counted.
8. **Choice of Shapley formula.** `count` uses the subset form (Equation (2) with Shapley
   coefficients) rather than the permutation form (Equation (1)). The paper presents both, and
   they are equal: `Σ_σ (ξ(σ_{<α} ∪ {α}) − ξ(σ_{<α})) = Σ_{B ⊆ Dn∖{α}} |B|!(|Dn|−|B|−1)! (ξ(B∪{α}) − ξ(B))`.
