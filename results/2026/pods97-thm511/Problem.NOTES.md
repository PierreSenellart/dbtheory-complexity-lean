# Notes on `Problem.lean` (#ADORNMENTS, Theorem 5.11)

The problem: given a datalog program Π and an IDB predicate q of Π, count the adorned
relations q^ρ in the EDB-bounded program Π′ that Algorithm 1 (Section 3.2.1) produces with
the relaxation function g_out (Example 3.8) and the membership checking function h_eq
(Definition 3.10).

The check script rejects `noncomputable` definitions. So `count` cannot be written as an
abstract `Set.ncard` over a least fixpoint. It is written as a direct implementation of
Algorithm 1 instead. The problem itself is defined through that algorithm, so this is close to
the paper's own definition.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Term`, `Atom`, `Rule`, `Program` | Datalog syntax (Section 2): atoms `p(t̄)` whose terms are variables or constants; rules `q(s̄) ← p₁(s̄₁),…,p_μ(s̄_μ)`; a program is a finite list of rules. |
| `Instance` | The input of #ADORNMENTS: a program Π and a predicate q. |
| `isIDB` | Section 2: p is IDB if it is the head of a rule with a non-empty body; every other predicate is EDB. |
| `termVars`, `Rule.safe` | vars(t̄); safe rule (Section 2). |
| `arityConsistent` | Each predicate has one arity ar(p), as a schema requires. |
| `Instance.valid` | The input restriction: Π is a datalog program (safe rules, consistent arities) and q is an IDB relation of Π. |
| `Term.subst`, `bindVar`, `unify` | Substitutions and the simultaneous most general unifier (Section 2, "Unification"). This is the standard unification procedure for function-free terms. It returns `none` when no unifier exists (Algorithm 1, lines 8–10). |
| `AdAtom`, `Adornment` | Definition 3.1: an adornment ρ is a rule `q(t̄) ← B₁,…,B_m`. Its head arguments are variables or constants. Its body atoms are EDB atoms whose arguments are variables or `_` (encoded as `none`). |
| `Term.rename`, `Adornment.rename` | Variable renaming. |
| `Adornment.canon` | Identification of adornments up to variable renaming (see choice 2 below). |
| `keepArg` | The construction of ρ₀ (Section 3.2.1, "Adornment propagation"): an argument `σ(a)` stays if it is a variable of `σ(s̄)` and becomes `_` otherwise. |
| `argsLe` | "e(t̄) imposes less restrictions than e(t̄′)": for every i, `tᵢ = t′ᵢ` or `tᵢ = _` (Example 3.8). |
| `gout` | The relaxation function g_out (Example 3.8). |
| `Rule.maxVar`, `propagate` | Lines 4–13 of Algorithm 1 for one rule R and one choice (ρ₁,…,ρ_λ) of adornments for its IDB body atoms. It covers renaming apart (line 6), the mgu (line 8), ρ₀ (line 11) and ρ = g_out(ρ₀) (line 12). λ = 0 is the base case. |
| `choices` | The `foreach (ρ₁,…,ρ_λ)` loop of line 5. |
| `round` | One pass of the `repeat` loop (lines 3–15). New adornments are kept only up to renaming, which is the effect of h_eq. |
| `iterate`, `roundBound`, `adornments` | `repeat … until fixpoint for Π′` (line 16), starting from the empty Π′ (line 1). |
| `bitLength`, `Term.size`, `Atom.size`, `Rule.size`, `size` | The size of the input. |
| `count` | #ADORNMENTS: the number of distinct adornments ρ (up to renaming) with head predicate q in Π′. It is 0 on invalid inputs. |

## Modeling choices

1. **Π′ is tracked through its adornments only.** In Algorithm 1, the only thing a rule R_i of
   Π′ contributes to later steps is its head atom `p_i^{ρ_i}(v̄_i)`. The head of the new rule R′
   is `q^ρ(σ(s̄))`, and the head of ρ = g_out(ρ₀) is `q(σ(s̄))`. So the head atom of every rule of
   Π′ is determined by its adornment. The implementation therefore keeps the set of adornments
   that occur in Π′ and not the rules themselves. The adorned relations q^ρ are exactly these
   adornments with head predicate q.
2. **Adornments are taken up to variable renaming.** h_eq compares rules up to renaming.
   Example 3.11 treats the results of the two mgus σ₁ and σ₂ as the same adornment. The proof of
   Theorem 5.12 renames the variables of adornments without loss of generality. So two adorned
   relations q^ρ and q^ρ′ count as the same when ρ′ is a variable renaming of ρ.
   - `canon` renames each variable to the index of its first occurrence in the head.
   - After g_out, every body variable of an adornment is a head variable, so `canon` is a
     complete invariant for renaming.
3. **Bodies of adornments are sets.** Duplicate body atoms merge, as Example 3.11 says ("we
   can delete one"). The body atoms of R′ itself do not matter, because only adornments are
   counted.
4. **g_out.**
   - The first step replaces every body argument that is not a head variable by `_`, including
     constants. This follows Definition 3.1(2), where body arguments are variables or `_`, and
     the explicit construction of ρ₀ in Section 3.2.1.
   - The second step removes every atom with only `_` arguments, as stated in Example 3.8 and
     the proof of Theorem 5.12. This also removes 0-ary atoms, for which the condition holds
     vacuously.
   - It also removes every atom that imposes less restrictions than a *different* atom of the
     same predicate. "Imposes less restrictions" is a partial order, so the atoms that remain
     are exactly the maximal ones.
   - The head is never changed.
5. **Wildcards in Π.** Section 2 defines `_` in a rule of Π as a fresh existentially
   quantified variable. Instances therefore have no wildcard term: an `_` in Π is written as a
   variable that occurs nowhere else.
6. **Renaming apart (line 6).** Variable v of the i-th chosen adornment becomes
   `maxVar(R) + 1 + Nat.pair i v`. This makes the renamed adornments pairwise variable-disjoint
   and disjoint from R, as Example 3.11 requires (the same rule chosen twice is renamed apart).
   Any other choice gives the same adornments up to renaming.
7. **"some mgu" (line 8).** `unify` computes one particular mgu. Different mgus give results
   that differ only by a renaming, so after `canon` the result does not depend on the choice.
8. **Fixpoint.**
   - Algorithm 1 adds rules to Π′ while it loops. Here each round works on the set from the
     previous round. Both give the same final fixpoint, since every step is monotone.
   - `iterate` stops as soon as a round adds nothing new.
   - Its fuel `roundBound P + 1` is an upper bound on the number of possible canonical
     adornments, in the spirit of Theorem 5.12. The bound counts: heads of length at most n
     over n variables and the constants of Π, times subsets of the possible body atoms. Every
     round before the fixpoint adds at least one new adornment, so the fuel is never the
     reason the loop stops.
9. **IDB atoms in rule bodies** are taken in their order of occurrence in the body. EDB atoms
   form the conjunction E (line 4, "w.l.o.g.").
10. **Input restrictions** (count = 0 if violated):
    - q must be an IDB predicate of Π ("Given an IDB relation q").
    - Every rule of Π must be safe. Algorithm 1 needs this, because g_out must return a safe
      rule (Definition 3.6).
    - Every predicate must be used with a single arity (the schema of Definition 3.1).

    Rules with an empty body (facts) are allowed. They are processed like any other rule,
    with λ = 0.
11. **Predicate symbols, variables and constants** are natural numbers. Predicates share one
    namespace, and a predicate is EDB or IDB according to `isIDB`.
12. **Size.**
    - Each number (predicate symbol, variable, constant, q) counts as its binary length
      (`Nat.log2 n + 1`). The paper gives no unary encoding.
    - Each term, atom and rule also costs one unit, so the size is the length of a standard
      encoding of the program plus the encoding of q.
