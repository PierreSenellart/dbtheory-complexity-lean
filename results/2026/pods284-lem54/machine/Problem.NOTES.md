# Notes on `Problem.lean` (Lemma 5.4 of Standke & Kimelfeld, "Tractability Frontiers of the Shapley Value for Aggregate Conjunctive Queries")

Lemma 5.4: for `A = Avg ∘ τ_ReLU ∘ Q_xyy` and `A = Qnt_q ∘ τ_{>0} ∘ Q_xyy` (fixed `q ∈ (0,1)_ℚ`),
computing `Shapley(f, A)` given a database `D` and a fact `f`. Data complexity: `A` is fixed
(`Param`), and `(D, f)` is the measured input (`Instance`).

## Declarations and the paper's definitions they formalize

- `Param`: the fixed aggregate query. `avg` is `Avg ∘ τ_ReLU ∘ Q_xyy`; `qnt q` is
  `Qnt_q ∘ τ_{>0} ∘ Q_xyy` with `q ∈ Set.Ioo (0 : ℚ) 1`, i.e. a rational with `0 < q < 1`, as
  in the statement ("fixed `q ∈ (0,1)_ℚ`"). There is one counting problem `count p` for each `p`.
- `Fact`: facts over the schema `{R/2, S/1}` of `Q_xyy(x) ← R(x, y), S(y)` (Eq. (7); Section 2
  "Relational databases").
- `Instance`: a database `D = Dⁿ ∪ Dˣ` given as its endogenous facts `endo` (`Dⁿ`) and
  exogenous facts `exo` (`Dˣ`), plus the fact `fact` (`f`). This follows Section 2, "Shapley value
  for AggCQs".
- `answers D`: `Q_xyy(D) = {h(x) | h ∈ Hom(Q_xyy, D)} = {a | ∃ b, R(a,b) ∈ D ∧ S(b) ∈ D}`, a
  set as in the paper's CQ semantics.
- `tauReLU`, `tauPos`: `τ_ReLU` (Eq. (4)) and `τ_{>0}` (Eq. (3) with `b = 0`), for `k = 1`.
- `avg`: `Avg` on finite bags, with `Avg(∅) = 0` (convention `α(∅) = 0`, Section 2).
- `qnt q`: `Qnt_q(B) = ½(x_{⌈q|B|⌉} + x_{⌊q|B|+1⌋})` with `Qnt_q(∅) = 0`.
- `aggQuery p D`: `A(D) = α({{τ(t) | t ∈ Q(D)}})`, the bag being `Multiset.map τ` over the
  set of answers. Answers with equal `τ`-values are kept as duplicates.
- `utility`: `ν(C) = A(C ∪ Dˣ) − A(Dˣ)` for `C ⊆ Dⁿ`.
- `shapley`: Eq. (1) with player set `P = Dⁿ`:
  `Σ_{C ⊆ P∖{f}} |C|!(|P|−|C|−1)!/|P|! · (ν(C ∪ {f}) − ν(C))`.
- `size`: the sum over all facts of `Dⁿ`, all facts of `Dˣ`, and `f`. Each fact contributes
  1 for the relation symbol plus the binary sizes of its constants. A rational `r = num/den`
  in lowest terms has size `1 + Nat.size |num| + Nat.size den`: a sign bit plus the
  binary-representation lengths. No number is given in unary in the paper.
- `count p I`: the natural number encoding of `Shapley(f, A)[D]` (see below). It is 0 if
  the input violates the paper's requirements.

## Natural number encoding of the rational value

Let `v = Shapley(f, A)[D] ∈ ℚ`, written `v = num/den` in lowest terms with `den > 0`
(Lean's canonical `ℚ` representation). Then `count = Nat.pair (zz(num), den)`, where:

- `zz` is the zigzag code `Encodable.encode : ℤ → ℕ`, with `n ↦ 2n` for `n ≥ 0` and
  `−(n+1) ↦ 2n+1`;
- `Nat.pair a b = if a < b then b² + a else a² + a + b`.

Both directions are polynomial-time:
- **Value to number:** reduce the fraction (gcd), apply the zigzag code, then compute the
  quadratic pairing.
- **Number to value:** `Nat.unpair` (an integer square root and subtractions), invert the
  zigzag code, then divide.

The encoding is injective on `ℚ`, so the number determines the value and the value
determines the number.

## Modeling choices where the paper leaves details open

1. **Constants are rationals.** The paper has an abstract infinite domain `Const`, and it
   assumes that the constants `τ` reads are numbers (with `τ : Const^k → ℝ`). Real numbers
   cannot be part of a finite instance, so every constant (in both columns of `R` and in
   `S`) is a rational number. This covers the integer constants used in the paper's
   constructions. The `y` column is only compared for equality, so a countably infinite
   domain is enough for it.
2. **Quantile order.** Section 2 defines `x_i` as "the `i`-th largest value of `B`".
   Section 5.1 and the proof of Lemma D.4 use the `i`-th *smallest* value, which is also the
   usual convention ("As usual"). `qnt` uses ascending order (`i`-th smallest).
   - The two readings give the same family of problems. With `n = |B|`, the `i`-th largest
     is the `(n+1−i)`-th smallest. Also `n+1−⌈qn⌉ = ⌊(1−q)n+1⌋` and
     `n+1−⌊qn+1⌋ = ⌈(1−q)n⌉`. So "largest" `Qnt_q` equals "smallest" `Qnt_{1−q}`, and
     `q ↦ 1−q` maps `(0,1)_ℚ` onto itself.
   - Indices: for `n ≥ 1` and `0 < q < 1`, both are in `{1,…,n}`.
3. **Empty bag.** `Avg(∅) = Qnt_q(∅) = 0`, following the paper's assumption `α(∅) = 0`.
4. **Input validity.** The paper requires `Dⁿ` and `Dˣ` to be disjoint and `f ∈ Dⁿ`. The
   instance carries no proofs of this. `count` is 0 when `f ∉ endo` or when `endo` and `exo`
   intersect. (On valid inputs, the encoding of the value 0 is `Nat.pair 0 1 = 1`, so 0 never
   encodes a valid input's value.)
5. **Schema.** The schema is exactly `{R/2, S/1}`, the relations of `Q_xyy`. A database
   contains only facts of these relations.
6. **Database as finite sets.** `Dⁿ` and `Dˣ` are `Finset Fact`, matching the paper's view of
   a database as a finite set of facts.
7. **Size measure.** As described above, the size counts each fact with the binary lengths
   of its constants. Any textbook encoding of the fact list differs from it by at most a
   constant factor.
