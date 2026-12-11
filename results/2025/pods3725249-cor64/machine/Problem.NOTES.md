# Notes on `Problem.lean`

Formalized family: `SVC^w_ACQ` from Corollary 6.4 of the published paper (Corollary 32 of the
full version), with one counting problem `count w` for each weight function `w`. The query is
part of the measured input.

## The problem in the paper

A WSMS (weighted sum of minimal supports) is defined by Eq. (3) of the paper and Eq. (5) of the
full version, for a weight function `w : ℕ × ℕ → ℝ`:

    φ^w_{q,D}(α) = ∑_{M ∈ MS_q(D), α ∈ M} w(|M|, |D|)   if Dx ⊭ q,   and 0 otherwise.

Proposition 4.4 (full version: Proposition 13) defines the wealth function family `Ξ^w` so that
`Sh_{ξ^w_{q,D}}(α) = φ^w_{q,D}(α)`. `SVC^w_C` is the problem of computing this value for a
given query `q ∈ C`, a partitioned database `D = Dn ⊎ Dx`, and a fact `α ∈ Dn` (Section 3.2 of
the full version). In Corollary 6.4, `C = ACQ`, and `SVC^ms_ACQ` is the case `w = invw`,
`invw(k, n) = 1/k` (Proposition 4.3 of the paper, Proposition 12 of the full version).

## Declarations and the paper definitions they formalize

| Lean | Paper |
|---|---|
| `Param := ℕ → ℕ → ℚ` | weight function `w : ℕ × ℕ → ℝ` (Section 4.2 / 5.1), curried, with rational values (see below) |
| `Term`, `Atom`, `Fact` | terms (variables or constants), atoms `R(t)`, facts (Section 2, Preliminaries) |
| `CQ`, `CQ.atoms`, `Atom.vars`, `CQ.vars`, `consts` | Boolean CQ `∃x̄ φ` with `x̄ = vars(φ)`; `atoms(q)`, `vars(·)`, `const(·)` |
| `Atom.ground`, `Sat S q` | the semantics of CQs through homomorphisms: `S ⊨ q` iff some `h` with `h(c) = c` on constants maps every atom of `q` into `S` |
| `IsMinimalSupport`, `minimalSupports q D` | minimal support; `MS_q(D)` |
| `AtomVertex`, `IsJoinTree`, `IsAcyclic` | ACQ: a tree whose vertices are `atoms(q)` such that `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the unique simple path between `α` and `α'` |
| `Instance` (`query`, `endo`, `exo`, `fact`) | input of `SVC^w_ACQ`: query `q`, partitioned database `Dn`, `Dx`, fact `α` |
| `Instance.Dn`, `Instance.Dx`, `Instance.D` | `Dn`, `Dx`, `D = Dn ⊎ Dx` |
| `Instance.WellFormed` | the conditions on the input listed below |
| `Instance.value w I` | `Sh_{ξ^w_{q,D}}(α) = φ^w_{q,D}(α)` (Eq. (5)) |
| `intCode`, `ratCode` | encoding of the rational value as a natural number (see below) |
| `bitLength`, `Term.size`, `Atom.size`, `Fact.size`, `size` | size of the input |
| `count w I` | `ratCode (value w I)` on well-formed inputs and `0` otherwise |

The lemmas `sat_iff_finite`, `isTree_iff_finite`, `isJoinTree_iff_finite`, `isAcyclic_iff_finite`,
the auxiliary `extendAssignment` and `mk'DecidableAdj`, and the `Decidable` instances only exist
so that the definitions can be compiled (the check script needs `count` to be computable). They
show that `Sat` and `IsAcyclic`, stated as in the paper, are equivalent to finite searches. They
do not change the meaning of the definitions.

## The natural number computed (`count`) and the polynomial-time transformation

The value of `SVC^w_ACQ` is the rational `v = value w I`. `count w I = ratCode v` where, writing
`v = num/den` in lowest terms with `den > 0` (`Rat.num`, `Rat.den`):

    intCode(z) = 2z if z ≥ 0,   2|z| − 1 if z < 0          (a bijection ℤ → ℕ)
    ratCode(v) = Nat.pair(intCode(num), den)
    Nat.pair(a, b) = b·b + a if a < b,   a·a + a + b otherwise

* **From the value to the number:** reduce the fraction, apply `intCode`, then `Nat.pair`. This
  uses a gcd and a constant number of arithmetic operations, so it takes polynomial time in the
  bit length of `num` and `den`.
* **From the number to the value:** `Nat.unpair n = (a, b)`, which takes an integer square root
  `s = ⌊√n⌋`: if `n − s² < s` then `(a, b) = (n − s², s)`, else `(s, n − s² − s)`. Then
  `num = a/2` if `a` is even and `num = −(a+1)/2` if `a` is odd, and `v = num/b`. This also
  takes polynomial time.

`ratCode` is injective. Because `den ≥ 1`, its values are `≥ 1`, so `count w I = 0` holds exactly
on inputs that are not well-formed. On well-formed inputs, `count` and the value determine each
other through these maps. For example, value `0` has code `Nat.pair 0 1 = 1`.

## Inputs that violate the paper's conditions (`count = 0`)

`Instance` holds only data: lists of atoms and facts, and the fact `α`. `Instance.WellFormed`
collects the paper's conditions on the input, and `count` is `0` when one of them fails:

1. **Schema.** Every relation name is used with the same number of arguments throughout the
   query, `Dn`, `Dx` and `α`, and that arity is positive. The schema is not given explicitly. It
   is the one these occurrences induce. The paper says "each associated with a (positive)
   arity".
2. **Partition.** `Dn` and `Dx` are disjoint, since `D` is partitioned into `Dn ⊎ Dx`.
3. **`α ∈ Dn`.** The fact must be endogenous.
4. **`q` is an ACQ**, i.e. `IsAcyclic q`.

## Modeling choices

* **Rational-valued weight functions.** The paper writes `w : ℕ × ℕ → ℝ`. `SVC^w` is a
  computational problem whose output is the value, so the value must be a finite object. All
  the paper's weight functions are rational (`invw = 1/k`, `w_s = 2^{−kn}`, `w_# = 1 + w_s`), and
  the task states that the value is rational. So `Param` is `ℕ → ℕ → ℚ`.
* **Reversibility is not encoded in `Param`.** Corollary 6.4 is about *reversible* weight
  functions. The paper defines reversibility as: the total number of minimal supports of any
  query in any database can be computed in polynomial time with an oracle for the values
  `Sh_{ξ^w_{q,(D,∅)}}(α)`. This is a computational-complexity condition (polynomial-time
  oracle computation). The task forbids stating anything about computational complexity, so
  this condition cannot be expressed here. `Param` therefore ranges over all rational weight
  functions, and `count w` has the same definition for every `w`. The family in Corollary 6.4 is
  the subfamily `{count w | w reversible}`. In particular, `SVC^ms_ACQ` is `count invw` with
  `invw k n = 1/k` (the paper's Remark 5.4 / Lemma 24 states that `invw` is reversible). This is
  the one place where `Param` is wider than the paper's restriction for this result.
* **Names.** Constants, variables and relation names are natural numbers. `Term` keeps
  variables and constants apart (`Const` and `Var` are disjoint in the paper).
* **Queries.** A Boolean CQ is a list of atoms. All its variables are existentially quantified,
  and its body is the conjunction of the atoms. `atoms(q)` is the *set* of list elements, so
  repeated atoms count once. Constants may appear in queries, as in the paper's definition of CQ.
  The "absence of constants" in Theorem 6.3 is a strengthening of the hardness result, not a
  restriction of the problem.
* **Homomorphisms.** The paper uses `h : term(q) → term(D)` with `h(c) = c` for `c ∈ const(q)`.
  `Sat` uses a map `h : ℕ → ℕ` on variable names, extended by the identity on constants. The two
  are equivalent: `h` only matters on `vars(q)`, and any variable occurring in a matched atom is
  sent into `const(S)` (see `sat_iff_finite`).
* **Acyclicity.** "Tree" is Mathlib's `SimpleGraph.IsTree` on the vertex type `atoms(q)`. "β lies
  on the unique simple path between α and α′" is expressed as: β is in the support of every
  path (`Walk.IsPath`) from α to α′. In a tree there is exactly one such path. The degenerate
  case α = α′ is the trivial path `[α]`. A query with no atoms has no tree (Mathlib trees are
  nonempty), so it is not treated as an ACQ and gets `count = 0`. Its WSMS value would in any
  case be `0`, since `Dx ⊨ q` holds for the empty conjunction.
* **Databases.** `Dn` and `Dx` are given as lists; repeated facts count once (`List.toFinset`).
  `D = Dn ∪ Dx`, and `|D|` is its cardinality as a set. As in Eq. (5), the weight's second
  argument is `|D|` (the whole database, endogenous and exogenous).
* **Value.** `value` is Eq. (5) verbatim: if `Dx ⊨ q` it is `0`; otherwise it is the sum of
  `w(|M|, |D|)` over the minimal supports `M ⊆ D` of `q` that contain `α`. A minimal support
  must satisfy `q` and have no proper subset that satisfies `q`. Since CQs are monotone, this
  is the paper's notion. The Shapley-value formulation `Sh_{ξ^w}` equals this value by the
  paper's definition of `Ξ^w` (Proposition 13 of the full version).
* **Size.** `bitLength n = max(⌊log₂ n⌋ + 1, 1)` is the length of the binary representation of
  `n` (`Nat.size`, with `1` for `0`). A term costs `1 + bitLength(name)` (one tag bit). An atom
  or fact costs `1 + bitLength(relation name) + ∑ (sizes of the arguments)`. The size of an
  instance is the sum over the atoms of the query, the facts of `Dn` and `Dx`, and the fact `α`.
  This is linear in any standard textbook encoding of a query and a database.

## Addition by the experimenters (2026-11-20)

The result assumes that the weight function is reversible, a condition of computational
complexity that this file does not state (see above). So that a statement file can state it
where its library allows, the experimenters added `MSInstance`, `msSize`, and `msCount`: the
problem of counting the minimal supports, for the queries of this file. The hypothesis is then
that `msCount q` is computable in polynomial time with an oracle for `count q`. Nothing else
in Problem.lean is changed, and the statement and the report of the descriptive arm, made
before the addition, are about the file without it.
