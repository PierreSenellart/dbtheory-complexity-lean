# Notes on `Problem.lean`

Problem formalized: Lemma 6.1, first sentence, of Im, Moseley, Ngo, Pruhs, *Efficient
Algorithms for Cardinality Estimation and Conjunctive Query Evaluation With Simple Degree
Constraints*. The sentence reads: "Given a degree constraint set DC and a vector
δ̂ ∈ ℝ_{≥0}^{|DC|}, checking if δ̂ ∉ Δ(DC) is NP-complete". The yes-instances are the pairs
(DC, δ̂) with δ̂ ∉ Δ(DC).

## Definitions and what they formalize

- `DegreeConstraint`: a degree constraint (X, Y, c) with X ⊆ Y ⊆ [n] (Section 1). Only
  the pair (X, Y) is stored. The reason is under "Modeling choices" below.
- `Instance`: the input of the problem, which consists of
  - `n`, the number of variables. Variables are `0, …, n-1`, which stand for the paper's [n].
  - `dc`, the list DC = ((X₁,Y₁), …, (X_k,Y_k)). A constraint's position in the list is its
    index i ∈ [k], as in the paper's DC = {(X_i, Y_i, c_i) | i ∈ [k]}.
  - `delta`, the vector δ̂ ∈ ℝ_{≥0}^{|DC|}. Entry i is the rational number num_i / den_i.
- `WellFormed`: the conditions the paper places on inputs. Each constraint must satisfy
  X_i ⊆ Y_i ⊆ [n] (definition of a degree constraint). δ̂ must have exactly |DC| entries.
  Each entry must be a well-defined rational, so its denominator is nonzero.
- `Delta n dc`: the paper's Δ(DC), "the convex region over δ defined by the constraints in
  DC" (Section 6). This is the feasible region of the LP D^simple_δ, equation (14), which
  Section 6 restates. It is the set of δ ∈ ℝ^k such that
  Σ_{i ∈ [k] : X_i ⊆ V, Y_i ⊈ V} δ_i ≥ 1 for every V ⊊ [n]. It also requires δ ≥ 0,
  following the paper's convention in Section 3.1 that "all variables in our LPs are
  constrained to be non-negative unless explicitly mentioned otherwise".
- `deltaHat`: the real vector δ̂ described by the instance.
- `IsYes`: `WellFormed I ∧ deltaHat I ∉ Delta I.n I.dc`.
- `size`: the length of a standard binary encoding of the instance. It adds up:
  - the bit length of n;
  - for each constraint, the bit lengths of all elements of X_i and Y_i, plus one separator
    unit per element and per constraint;
  - for each entry of δ̂, the bit lengths of its numerator and denominator, plus one unit.

  `bitLength a = max 1 (Nat.size a)`, so the number 0 counts as one bit.

## Modeling choices

1. **Bounds c_i are omitted.** In the paper a degree constraint is a triple (X, Y, c). But
   Δ(DC), the set of constraints of (14) over δ, depends only on the pairs (X_i, Y_i). The
   c_i appear only in the objective Σ c_i δ_i. When the paper builds instances of this
   membership problem in Section 6, it also leaves c unspecified: "here we do not specify
   the value of c associated with each degree constraint (X, Y) as it can be arbitrary and
   we're concerned with the hardness of the membership test". So the instance contains only
   the pairs (X_i, Y_i).
2. **δ̂ has rational entries.** The paper says δ̂ ∈ ℝ_{≥0}^{|DC|}. A finite instance cannot
   carry arbitrary reals, so each entry is a nonnegative rational, given as a pair of
   naturals (numerator, denominator) written in binary. Nonnegativity follows automatically
   from using naturals. The vectors the paper constructs in Section 6, with entries
   1/(k+1) and m, are of this form.
3. **Input restrictions are in `IsYes`.** These are X_i ⊆ Y_i ⊆ [n], |δ̂| = |DC|, and nonzero
   denominators. An instance that violates any of them is a no-instance. The paper's
   definition requires X ⊆ Y but does not forbid X = Y, so such constraints are allowed;
   they never contribute to any sum in Δ(DC).
4. **DC is a list.** δ̂ is indexed by the constraints of DC, so DC is modeled as a list
   indexed by i ∈ [k]. Duplicate pairs are allowed. Each copy is a separate constraint with
   its own entry of δ̂, which matches the paper's indexing DC = {(X_i, Y_i, c_i) | i ∈ [k]}.
5. **Variables.** Variables are the naturals `0, …, n-1` rather than `1, …, n`, which is
   only a renaming. n is part of the input because Δ(DC) quantifies over V ⊊ [n], and the
   variable set cannot always be recovered from the constraints. For example, a variable
   may occur in no constraint at all. When n = 0 there is
   no V ⊊ [n], so δ̂ ∈ Δ(DC) always holds and every instance is a no-instance.
6. **Subset convention.** "V ⊊ [n]" is formalized as `V ⊂ Finset.range n`, which ranges
   over all proper subsets, including ∅.
