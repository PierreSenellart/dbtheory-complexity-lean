# Notes on Problem.lean

The source is Lemma 6.1 of the published paper, which is Lemma B.1 in its Appendix B and Lemma 6.1 in the full version: "Given a set DC of degree constraints and a vector δ̂ ∈ ℝ_{≥0}^{|DC|}, checking if δ̂ ∉ Δ(DC) is NP-complete. Further, this remains the case under the extra condition that λδ̂ ∈ Δ(DC) for some λ > 1."

## The definitions and the parts of the paper they formalize

- **`DegreeConstraint n`**: a degree constraint (X, Y, c) from the introduction (Sect. 1). X and Y are sets of variables in [n], and 2^c is a positive integer. The variables [n] are modeled as `Fin n`. The constraint stores the positive integer 2^c in `bound`, not the real number c.
- **`Entry n`**: one constraint (X_i, Y_i, c_i) of DC, together with its coordinate δ̂_i = `num / den` of the input vector.
- **`Instance`**: the input of the lemma. It consists of the number n of variables and the list of entries (a list of constraints of DC, each with its δ̂ coordinate). The i-th entry gives the i-th constraint, so DC = {(X_i, Y_i, c_i) | i ∈ [k]} with k = |DC|. This is the indexing the paper uses in (2) and (9).
- **`Instance.dc`**: the list of constraints of DC, indexed by `Fin k`.
- **`Delta DC`**: the region Δ(DC). The paper defines it as "the convex region over δ defined by the constraints" of the LP D^simple_δ (equation (9), reproduced at the start of Sect. 6 / App. B). That region is the set of δ ∈ ℝ^k such that, for every V ⊊ [n], ∑_{i ∈ [k] : X_i ⊆ V, Y_i ⊈ V} δ_i ≥ 1. It also requires δ ≥ 0, because Sect. 3.1 states the convention that "all variables in our LPs are constrained to be non-negative unless explicitly mentioned otherwise". In the formalization, V ranges over all `Finset (Fin n)` different from `univ`. Note that Δ(DC) does not depend on the values c_i.
- **`Instance.deltaHat`**: the vector δ̂ ∈ ℝ_{≥0}^{|DC|}, with coordinates `num / den` read as reals.
- **`WellFormed`**: the conditions the paper puts on inputs, apart from the promise:
  - X ⊆ Y for each degree constraint (Sect. 1: "X ⊆ Y are sets of variables").
  - 2^c is a positive integer (`bound ≥ 1`).
  - DC is a *set*, so its constraints are pairwise distinct (`Nodup` on the list of triples).
  - Each coordinate of δ̂ has a positive denominator.
- **`IsYes`**: `WellFormed I ∧ δ̂ ∉ Δ(DC)`. This is the question of the lemma, "checking if δ̂ ∉ Δ(DC)". An input that is not well-formed is a no-instance.
- **`Promise`**: ∃ λ ∈ ℝ, λ > 1 ∧ λ·δ̂ ∈ Δ(DC). This is the "extra condition" of the lemma's second sentence. It is not part of `IsYes`.
- **`size`**: the standard binary encoding size (see below).

## Modeling choices where the paper leaves details open

1. **Encoding of δ̂.** The lemma takes δ̂ ∈ ℝ_{≥0}^{|DC|}, but an instance cannot contain real numbers. The coordinates are therefore nonnegative rationals, each given as a pair (numerator, denominator) of natural numbers in binary. Nonnegativity holds automatically. The vectors δ̂ the paper itself builds (entries 1/(k+1) and m) are of this form.
2. **Encoding of c.** The paper says 2^c is a positive integer, so each constraint stores the positive integer N = 2^c in binary. The paper's construction states that c "can be arbitrary". Since Δ(DC) does not depend on c, this field only affects `size` and well-formedness. It is kept so that an instance is a genuine set of degree constraints.
3. **Duplicates and the set DC.** DC is a list in which repeated triples (X, Y, c) are not allowed, which is part of `WellFormed`. Two constraints that share (X, Y) but have different c are still distinct, and each gets its own coordinate.
4. **Variables.** The variables are `Fin n` = {0, …, n−1}, standing for the paper's [n]. "V ⊊ [n]" means a subset V of `Fin n` with V ≠ `Fin n`. When n = 0 there is no such V, so Δ(DC) is the nonnegative orthant.
5. **Size.** The size is n (variables counted in unary, as the number of query variables, which also bounds the length of a characteristic vector of a set), plus, for each constraint:
   - 1;
   - (|X| + |Y|)·⌈log₂(n+1)⌉ for listing the elements of X and Y;
   - the binary lengths (`Nat.size`) of 2^c and of the numerator and denominator of δ̂_i.
6. **λ.** λ ranges over all real numbers greater than 1, as in the paper. λ·δ̂ is the coordinatewise scaling.
