# Notes on `Problem.lean`

Source: Kaminsky, Kimelfeld, Livshits, Naumann, Wajc, *Repairing Databases over Metric
Spaces with Coincidence Constraints*. Published version: Proposition 17, case 1
(`paper.txt`, §4.2). The full version numbers it Proposition 16 (`full-version.txt`, §4.2
and Appendix D).

The problem: does any (δ ≤ τ)-repair exist, given a finite metric (M, δ), a coincidence
constraint Γ, an inconsistent database D and a threshold τ? The instances are restricted
to case 1: the signature has a single attribute `A = (A₁)`, and Γ is uniform.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Instance` | The input (M, δ), Γ, D, τ (Prop. 17; §2.5 "Computational Problem"), restricted to case 1. |
| `Instance.dist`, `numPoints`, `δ` | The finite metric space (M, δ) (§2.1), given explicitly as a distance matrix over M = {0,…,n−1}. |
| `Instance.DistIsSquare`, `Instance.IsMetric` | The metric axioms of §2.1: δ ≥ 0, δ(x,y) = 0 iff x = y, symmetry, triangle inequality. |
| `Instance.gamma` | A uniform coincidence constraint (§2.3: "Γ is uniform if Γ(v) = Γ(u) for all u, v … treat Γ simply as a set of coincidence profiles"). With q = 1, a profile (i₁) is one natural number. |
| `Instance.cells`, `numCells`, `D` | The metric database D : Cells(D) → Vals (§2.2). Every cell has label A₁. |
| `Instance.DatabaseOverM` | "D is a database over M": Vals(D) ⊆ M (§2.2). |
| `Instance.profile` | The coincidence profile p_E(v) = (\|E[A₁]⁻¹(v)\|) (§2.3). |
| `Instance.Satisfies` | E ⊨ Γ: p_E(v) ∈ Γ(v) for all v ∈ M (§2.3). |
| `Instance.Inconsistent` | "An inconsistent database is a database D over M such that D ⊭ Γ" (§2.4). |
| `Instance.IsBoundedRepair` | A repair (§2.4: Cells(E) = Cells(D), E ⊨ Γ, E over M) that is a (δ ≤ τ)-repair (§4.2: δ(D(c), E(c)) ≤ τ for every cell c). |
| `IsYes` | Well-formedness of the input, together with "a (δ ≤ τ)-repair exists". |
| `size` | The standard binary encoding size of the instance. |

## Modeling choices

1. **Which definition of (δ ≤ τ)-repair.** The published version (the one that numbers the
   result Proposition 17) defines it as δ(D(c), E(c)) ≤ τ for every cell c. The full
   version uses δ(D(c), E(c)) ≤ w(λ(c))·τ, where w is the attribute weight function. I
   follow the published definition. The weight function w then only affects the cost κ,
   which plays no part in whether a repair exists, so w is not part of the instance. With a
   single attribute, the full version's condition is the same as the published one with
   threshold w(A₁)·τ.
2. **Numbers are rational.** The paper's distances and τ are real numbers. An instance must
   be finite data, so distances and τ are rationals (`ℚ`). This is the usual finite
   encoding of real-valued inputs. The paper's reduction uses only integer distances and
   τ = 1.
3. **The metric is given as a distance matrix.** The paper's input is "a (finite) metric
   (M, δ)". I represent it by its full n × n matrix of distances, with M = {0,…,n−1}. Point
   names are irrelevant, so this loses nothing. Its proof describes metrics as shortest-path
   distances in weighted graphs. That is only a way of specifying δ, and the matrix is the
   general form.
4. **Uniform Γ is a single set.** Following §2.3, a uniform Γ is given as one finite set of
   profiles. Since q = 1, each profile is one natural number (`Finset ℕ`). The paper's input
   is "a finite coincidence constraint" (§2.5), so Γ is a finite set. A general,
   per-point Γ would repeat this set for every point of M. That changes the size only by a
   factor of |M|.
5. **Cells.** Cells are abstract in the paper. Here the cells of D are the positions of the
   list `cells`, and `cells[i]` is the value D(i). Since there is only one attribute, the
   labelling λ is implicit. A repair E is any assignment `Fin numCells → ℕ` with values in
   M, so Cells(E) = Cells(D) holds by construction.
6. **Input conditions go into `IsYes`.** The instance carries data only. The paper's
   conditions on the input are part of `IsYes`, so an input that violates any of them is a
   no-instance. These conditions are:
   - the matrix is square (`DistIsSquare`);
   - the matrix is a metric (`IsMetric`);
   - D is over M (`DatabaseOverM`);
   - τ > 0 (§4.2: "for a threshold τ > 0");
   - D is inconsistent, D ⊭ Γ (Prop. 17: "an inconsistent database D").
7. **Size.** The size is the sum of the binary lengths of these numbers:
   - every entry of the distance matrix;
   - every profile in Γ;
   - the point index of every cell;
   - τ.

   A rational counts as the binary lengths of its numerator and denominator, plus a sign
   bit. Every number counts at least one bit. Each matrix row and the instance as a whole
   also get +1, so that empty structures still count. The paper gives no number in unary.
