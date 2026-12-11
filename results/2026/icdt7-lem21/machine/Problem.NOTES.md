# Notes on Problem.lean (Lemma 21: Shapley value in the positive CNF game)

## The problem in the paper

Section 6.2 (full version, p. 17): given a positive CNF formula
ϕ = D₁ ∧ … ∧ D_ℓ with variable set X₁, …, X_m and clauses Dᵢ = X_{j₁} ∨ … ∨ X_{j_{rᵢ}},
the *positive CNF game* has player set [m] and valuation
ν_CNF(C) = 1 if α[C] ⊨ ϕ, and 0 otherwise. Here α[C] is the assignment that sets the variables with
index in C to true and all others to false (Section 5.2). Lemma 21 is about computing the Shapley value
of a player of this game, Shapley(p, ν_CNF), defined by Equation (1) (Section 2):

  Shapley(p, ν) = Σ_{C ⊆ P \ {p}} |C|! (|P| − |C| − 1)! / |P|! · (ν(C ∪ {p}) − ν(C)).

So the input is the formula ϕ (with its variable set) and a player p ∈ [m]. The output is the rational
number Shapley(p, ν_CNF).

## Declarations

- `Instance`: `numVars` = m, `clauses` = the clauses of ϕ, each clause given as the list of the indices j
  of the variables X_j it contains (positive literals only, so a clause is determined by these indices),
  and `player` = p. Variables and players are numbered 1, …, m, as in the paper.
- `players I` = [m] = {1, …, m} (`Finset.Icc 1 m`).
- `WellFormed I`: p ∈ [m], and every variable index that occurs in a clause is in [m].
- `Models I C`: α[C] ⊨ ϕ, i.e. every clause contains some variable whose index is in C.
- `nu I C`: ν_CNF(C) ∈ {0, 1}.
- `scaledShapley I`: m! · Shapley(p, ν_CNF), written as the integer
  Σ_{C ⊆ [m] \ {p}} |C|! (m − |C| − 1)! · (ν_CNF(C ∪ {p}) − ν_CNF(C)).
  This is Equation (1) multiplied by |P|! = m!.
- `count I`: `scaledShapley I` (converted to ℕ) if the instance is well formed, and 0 otherwise.
- `size I`: m + (binary length of p) + Σ over clauses of (1 + Σ of the binary lengths of the variable indices).

## Relation between `count` and the Shapley value (the polynomial-time transformation)

For a well-formed instance, **Shapley(p, ν_CNF) = count / m!**, and conversely **count = m! · Shapley(p, ν_CNF)**.

- `count` is a natural number. ν_CNF is monotone because ϕ has only positive literals: if α[C] ⊨ ϕ,
  then α[C ∪ {p}] ⊨ ϕ. So every marginal contribution ν(C ∪ {p}) − ν(C) is 0 or 1, and the integer sum is
  nonnegative. As a result, `Int.toNat` loses nothing.
- Both directions can be computed in polynomial time. m is counted in unary in `size`, so m ≤ size, and m!
  has O(m log m) bits. Computing m! and then multiplying or dividing (and reducing the fraction) takes
  polynomial time.

## Modeling choices

1. **Invalid inputs.** In the paper, the player is in [m] and the clauses use only the variables X₁, …, X_m.
   If an input violates either condition, `count` is 0 (`WellFormed`). This also covers m = 0, where
   there are no players at all.
2. **Encoding of the formula.** A clause is a list of variable indices. Repeated indices and the order of
   indices do not matter for `Models`. The paper does not say whether clauses may be empty. Empty clauses
   are allowed: an empty clause is an empty disjunction and is never satisfied, so ϕ is unsatisfiable and
   every Shapley value is 0. Repeated clauses are allowed too, and they do not change ν_CNF.
3. **Formula with no clauses.** In this case ν_CNF(∅) = 1, which goes against the paper's convention
   ν(∅) = 0 for a cooperative game. Such inputs are not excluded: Equation (1) is applied as written, and
   it gives 0 because ν_CNF is then constant. This matches the paper's own derived formulas, which are
   used for every positive CNF formula.
4. **Size.** The variable set X₁, …, X_m is part of the input formula, so m counts in unary: each
   variable is a symbol of the formula. Each variable index in a clause and the player index p count
   with their binary length (`Nat.size`). Each clause adds one unit for its delimiter. Up to a polynomial,
   this is the standard size of a CNF formula with m variables and ℓ clauses.
5. **Scaling.** The paper defines the Shapley value with the factor 1/|P|!. Since |P| = m, `count` is that
   value multiplied by m!, which clears every denominator in Equation (1).
