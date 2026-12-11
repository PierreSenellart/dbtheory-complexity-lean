# Notes on `Problem.lean`

The result is Theorem 1.4 of Im, Moseley, Ngo, Pruhs, *Efficient Algorithms for Cardinality
Estimation and Conjunctive Query Evaluation With Simple Degree Constraints* (PODS 2025):
"Given a collection DC of degree constraints, it is NP-hard to compute the polymatroid bound
DC[Γ_n] when the functions are additionally restricted to be normal". In Section 6 (full version)
and Appendix B (published version), this quantity is called the *normal bound* DC[N_n].

## Definitions and what they formalize

| Lean declaration | Paper definition |
|---|---|
| `DegreeConstraint n` | A degree constraint `(X, Y, c)` with `X ⊆ Y` sets of variables (Sec. 1.1). The variables are `[n]`, modeled as `Fin n`. |
| `DegreeConstraint.c` | The constant `c` of the constraint, as a real number. |
| `DegreeConstraint.WellFormed` | The paper's requirement `X ⊆ Y`, plus a nonzero denominator for `c`. |
| `Instance` | A collection `DC` of degree constraints over `[n]`, plus a threshold `B` (see "Decision version" below). |
| `stepFn W X` | The step function `s_W(X)`, which is `0` if `X ⊆ W` and `1` otherwise (eq. (4), eq. (18)). |
| `IsNormal h` | `h` is normal: a non-negative linear combination of the step functions `s_W`, `W ⊊ [n]` (Sec. 2.1, Sec. 6). The sum ranges over exactly the `W ≠ [n]`. |
| `SatisfiesDC h d` | `h` satisfies the constraint: `h(Y) − h(X) ≤ c` (the constraints "over set-functions", Sec. 1.1). |
| `normalBound n DC` | `DC[N_n] := sup{h([n]) | h ∈ N_n ∩ DC}` (eq. (1) with `F = N_n`, Sec. 2.3). It is a supremum in `EReal`, so it is `⊤` when the set is unbounded. |
| `size` | The instance size (see below). |
| `IsYes` | The yes-instances of the decision version (see below). |

## Modeling choices

1. **Decision version.** The paper states Theorem 1.4 as hardness of *computing* the value
   DC[N_n]. Its proof (Lemma 6.3 / B.3) assumes an algorithm that solves the optimization
   problem exactly. It gives no explicit decision problem. We use the standard decision version
   of this maximization problem: given `DC` and a rational threshold `B`, decide whether
   `B ≤ DC[N_n]`. `IsYes` encodes exactly this, with `DC[N_n]` defined literally as a supremum.
   If the supremum is unbounded, every threshold gives a yes-instance.

2. **The constants `c`.** In Sec. 1.1 the paper says `2^c` is a positive integer. However, the
   LP (2) and the formulation `D′`/`D_δ^simple` in the hardness proof treat the `c_i` as
   arbitrary non-negative weights (Lemma 6.3 solves `D′` "for any `w ≥ 0`"). Reals cannot be
   part of a finite instance, so each `c` is a non-negative rational, given as a pair of natural
   numbers `cNum / cDen`. This allows every value the hardness proof uses, and it is
   non-negative as the paper requires. A zero denominator makes the instance a no-instance.

3. **Threshold.** `B = bNum / bDen` is a non-negative rational. A negative threshold would
   always give a yes-instance, because the zero function is normal and satisfies every
   constraint with `c ≥ 0`. A zero denominator makes the instance a no-instance.

4. **Input conditions moved into `IsYes`.** `Instance` holds data only. The paper's condition
   `X ⊆ Y` for each degree constraint is not enforced in the type. An instance where some
   constraint has `X ⊄ Y` is a no-instance. The same applies to an instance where some
   denominator (of a `c` or of `B`) is zero.

5. **Representation of `DC`.** `DC` is a `List`, which matches the paper's indexing
   `{(X_i, Y_i, c_i) | i ∈ [k]}`. Repeated constraints are allowed and do not change the bound.
   `X` and `Y` are `Finset (Fin n)`, so every variable automatically lies in `[n]`.

6. **Codomain of set functions.** Set functions are maps `Finset (Fin n) → ℝ`. The paper writes
   `h : 2^[n] → R_+`, but any normal function is automatically non-negative, so this changes
   nothing.

7. **Size.** `size` is the sum of:
   - `n`, the number of variables, counted in unary (each variable is an object of the input);
   - for each degree constraint, `|X| + |Y|` (the number of listed variables) plus the binary
     lengths of `cNum` and `cDen`;
   - the binary lengths of `bNum` and `bDen`.

   Binary length is `max 1 (⌊log₂ m⌋ + 1)`, so `0` takes one bit. Charging `log n` bits per
   listed variable instead would change the size only by a polynomial factor.
