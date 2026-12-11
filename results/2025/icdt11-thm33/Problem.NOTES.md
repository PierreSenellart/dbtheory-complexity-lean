# Notes on `Problem.lean`

The problem is from Theorem 33 of Suciu, Wang, Zhang, *Semantic foundations of equality
saturation*:

> Instance: A term rewriting system R.
> Question: Does EqSat terminate with R and G for all E-graphs G?

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Signature` (`List ℕ`; symbol `f` has arity `sig[f]`) | signature Σ: a finite set of function symbols with arities (Sec. 2.1) |
| `Pat` | patterns `T(Σ, V)`; ground terms `T(Σ)` are the patterns with no variable (Sec. 2.1) |
| `Pat.WF`, `Pat.GroundWF` | membership in `T(Σ, V)` and in `T(Σ)` |
| `Pat.Occurs` | `Var(u)` |
| `Pat.subst` | `u[σ]`, applying a substitution |
| `Rule`, `Rule.WF` | a rewrite rule `lhs → rhs` with `Var(rhs) ⊆ Var(lhs)` (Sec. 2.1) |
| `FinAutomaton`, `Accepts` | a (finite) tree automaton without final states, and `t →*_A q` (Sec. 2.2) |
| `Deterministic`, `Reachable` | deterministic and reachable automata (Sec. 2.2) |
| `FinAutomaton.IsEGraph` | Definition 3 (E-graph), restricted to finite E-graphs (see below) |
| `FinAutomaton.pcr` | the PCR `≈_G` (Definition 5) |
| `IsPCR` | partial congruence relation on `T(Σ)` (Sec. 3.1): symmetric, transitive, congruent, reachable |
| `pcrClosure` | the PCR of the congruence closure `CC(A)` (Lemma 15) |
| `ico` | `ICO_R = CC ∘ T_R` (Eq. (2)), with `T_R` the match/apply operator |
| `icoIter` | the sequence `ICO_R^(i)(G)` of Theorem 19 |
| `EqSatTerminates` | "EqSat terminates with R and G" |
| `Instance` | a TRS R, together with its signature Σ |
| `size` | binary length of every arity, plus the number of nodes of every rule side, with the binary length of each symbol/variable index |
| `IsYes` | the question of Theorem 33 |

## Modeling choices

1. **Signature in the instance.** The paper's instance is "a TRS R"; a TRS is over a fixed
   signature Σ (Sec. 2.1), and the E-graphs that are quantified over are E-graphs over Σ
   (Sec. 3: "Throughout this section we fix the signature Σ"). The instance therefore holds Σ
   explicitly (as a list of arities) along with the list of rules. Function symbols are the
   natural numbers `0, …, |Σ|-1` and variables are natural numbers.

2. **Well-formedness goes into `IsYes`.** `Instance` is raw data. An instance is a
   yes-instance only if every rule is a rewrite rule over Σ: both sides are patterns over Σ,
   with every symbol applied to as many arguments as its arity, and `Var(rhs) ⊆ Var(lhs)`.
   An instance that violates this is a no-instance. The rules form a finite list (the paper
   uses finiteness of R in the proof of Theorem 19). A rule may have a variable as its
   left-hand side or right-hand side, as the paper allows (Sec. 4.3).

3. **Only finite input E-graphs.** "EqSat terminates with R and G" is about the procedure
   that starts at G and repeatedly applies matching, insertion, and rebuilding. The paper
   speaks of termination only for finite G (Sec. 3.3: "Let G be a finite E-graph. If
   EqSat(R, G) is infinite, then EqSat does not terminate…"; Corollary 27). So "for all
   E-graphs G" ranges over finite E-graphs over Σ. An input E-graph is a concrete automaton
   with states `0, …, m-1` and a finite list of transitions `f(q₁,…,qₖ) → q`. These
   transitions must use symbols of Σ with the correct number of arguments, and the
   automaton must be deterministic and reachable (Definition 3). The empty E-graph is
   included.

4. **E-graphs represented by their PCRs.** Congruence closure `CC(A)` is defined in the
   paper only up to isomorphism, through a universal property (Lemma 15). To make each
   iterate canonical, every E-graph produced by EqSat is represented by its semantics, the
   PCR `≈_G` (Definition 5). This loses no information, by the following results of the
   paper:
   - By Theorem 6, every PCR is `≈_G` for exactly one E-graph `G` up to isomorphism. So
     equality of PCRs is the same as isomorphism of E-graphs.
   - By Lemmas 2, 10 and 12, `G ⊑ H` holds exactly when `≈_G ⊆ ≈_H`. The converse
     direction (inclusion gives a homomorphism) holds because a state `c` can be sent to
     the state of `H` that accepts the terms accepted by `c`.

   Under this correspondence, `CC(A)` for a reachable automaton `A` is the least E-graph
   above `A`. Its PCR is therefore the smallest PCR containing the relation "t₁ and t₂ are
   accepted by a common state of A". This is what `pcrClosure` computes (an intersection of
   PCRs is a PCR).

5. **The match/apply step `T_R`.**
   - An E-match `(σ, c)` of `lhs → rhs` (with `σ : Var(lhs) → Q` and `lhs[σ] →*_G c`) is
     described by ground terms `s x`, where `s x` is represented by `σ x`. Then `lhs[s]` is
     represented by `c`.
   - Inserting `FL(rhs[σ] →* c)` and rebuilding makes `rhs[s']` equivalent to `lhs[s']` for
     every choice of such representatives `s'`.
   - So `ico P` is the smallest PCR containing `P` and every pair `(lhs[s], rhs[s])` with
     `lhs[s]` in the support of `P`.

   This also fixes the meaning of a variable right-hand side `rhs = x`, which the
   flattening definition (Definition 14) leaves implicit: the E-class `σ x` is identified
   with `c`. This matches the EGD encoding of such rules in Sec. 4.3. Substitutions are
   total maps from all variables to ground terms over Σ. Values on variables outside
   `Var(lhs)` play no role, because `Var(rhs) ⊆ Var(lhs)`.

6. **Termination.** The paper says EqSat terminates "when no new terms can be added"
   (Sec. 1) and calls the procedure convergent when the sequence `ICO_R^(i)(G)` stops
   changing (Theorem 19, Corollary 27). `EqSatTerminates` therefore asks for some `n` with
   `ICO_R^(n+1)(G) = ICO_R^(n)(G)`, an equality of PCRs, i.e. isomorphic E-graphs. This is
   the procedural notion. It is **not** replaced by the equivalent condition "EqSat(R, G) is
   finite" (Corollary 27).

7. **Size.**
   - The binary length of `n` is `⌊log₂ n⌋ + 1` (taken as 1 for `n = 0`).
   - The size of a pattern counts one per node, plus the binary length of the symbol or
     variable index stored at that node.
   - The size of an instance adds up the binary lengths of the arities in Σ and the sizes
     of the two sides of every rule.
