# Notes on `Problem.lean`

Paper: Arenas, Merkl, Pichler, Riveros, *Towards Tractability of the Diversity of Query
Answers: Ultrametrics to the Rescue* (full version, arXiv:2408.01657). Result: Theorem 6.3,
decision variant of `DiversityImplicit[δ_sum-min]`. The fixed part is an implicit schema
`(ℐ, ⟦·⟧)` and an ultrametric `u` over a common universe `𝒰` that admit an implicit
ultrametric tree. The measured part is `(I, k, th)`.

## Correspondence between definitions and the paper

| Lean | Paper |
|---|---|
| `IsUltrametricOn U u` | Metric (Sec. 2: `d : 𝒰 × 𝒰 → ℚ≥0`, `d(a,b)=0 ⟺ a=b`, symmetry, triangle inequality) plus the strong triangle inequality (Sec. 4, "Ultrametrics") |
| `ball u S a r` | `B_S(a, r) = {b ∈ S ∣ u(a,b) ≤ r}` (Sec. 4) |
| `IsBall u S B` | `B ∈ 𝔅_S = {B_S(a,r) ∣ a ∈ S, r ∈ ℚ≥0}` (Sec. 4) |
| `IsChildBall u S B B'` | `(B, B') ∈ E_S`, i.e. `B = parent(B')`, i.e. `B' ∈ children(B)` in the ultrametric tree `T_S` (Sec. 4) |
| `pairWord`, `runAt`, `IsHalted`, `outputWord`, `outputItems`, `itemsAt` | Auxiliary machinery used to state the conditions on the algorithms Root/Children/Member. The paper has no counterpart. |
| `AdmitsImplicitUltrametricTree reprs sem u` | "implicit ultrametric tree (Root, Children, Member)" for `(ℐ, ⟦·⟧)` and `u` (Sec. 6, items 1–3, with IDs representing balls) |
| `Param` | implicit schema `(ℐ, ⟦·⟧)` over `𝒰` (Sec. 6) and ultrametric `u` over `𝒰`, admitting an implicit ultrametric tree (hypothesis of Thm. 6.3) |
| `distToSet u a T` | `d(a, S) = min_{b∈S} d(a,b)` (Sec. 2) |
| `deltaSumMin u S` | `δ_sum-min` (Sec. 6, just before Prop. 6.2): `0` if `|S| = 1`, else `∑_{a∈S} d(a, S∖{a})` |
| `Instance` | input of `DiversityImplicit[δ]` (Sec. 2): an implicit representation `I`, `k > 1`, plus the threshold `th` of the decision variant (Sec. 2, "By slight abuse of notation …") |
| `size` | size of the input |
| `IsYes p x` | decision variant: `I ∈ ℐ`, `k > 1`, and there is `S' ⊆ ⟦I⟧` with `|S'| = k` and `δ_sum-min(S') ≥ th` |

## Modeling choices

1. **Decision variant.** `DiversityImplicit[δ]` is defined as an optimisation problem
   (`arg max_{S'⊆S, |S'|=k} δ(S')`). Section 2 says that NP-hardness statements refer to the
   decision variant "a set `S' ⊆ S` with `δ(S') ≥ th` exists". The task statement makes this
   explicit: `|S'| = k` and `δ_sum-min(S') ≥ th`. That is the problem defined here.

2. **Binary words as the representation of all objects.** The paper uses an abstract
   universe `𝒰` and an abstract set `ℐ` with a size function `|·|`. Elements of `𝒰`,
   implicit representations `I ∈ ℐ`, and ball IDs are all binary words (`List Bool`).
   - `Param.U : Set (List Bool)` is the universe. It is required to be infinite (Sec. 2:
     "Let 𝒰 be an infinite set"; the paper also says `𝒰` is always countably infinite).
   - `Param.reprs : Set (List Bool)` is `ℐ`.
   - The size `|I|` of an implicit representation is the length of its word. The paper
     leaves the size function to each schema. `size : Instance → ℕ` cannot depend on the
     parameter, so the size is fixed to the encoding length.
   - Because the elements of `𝒰` are words, Member can output an element directly.

3. **`⟦·⟧`.** `Param.sem : List Bool → Finset (List Bool)`. Its values matter only on `ℐ`,
   where they are required to be subsets of `U` (`sem_subset`) and non-empty
   (`sem_nonempty`). Non-emptiness follows Sec. 2: `S ∈ finite(𝒰)` is "a candidate finite set
   of solutions that cannot be empty", and `finite(A)` consists of non-empty sets. It also
   ensures that `T_⟦I⟧` has a root, as item 1 of the implicit-ultrametric-tree definition
   assumes.

4. **Ultrametric.** `u : List Bool → List Bool → ℚ≥0` (the paper's codomain is `ℚ≥0`).
   The metric and ultrametric axioms are required on `U`. The values of `u` outside `U` play
   no role.

5. **Implicit ultrametric tree.** The paper defines this with algorithms on a RAM with
   uniform cost: Root and Member run in time polynomial in `|I|`, and Children enumerates
   with delay polynomial in `|I|`. Balls are passed as IDs. This restriction is part of the
   hypothesis on the fixed part, so `Param` has to state it. It is stated with Mathlib's
   multi-stack Turing machines (`Turing.FinTM2`, `Turing.TM2ComputableAux`,
   `Turing.TM2OutputsInTime`):
   - **IDs.** IDs are binary words. A function `idBall I id` gives the ball that `id`
     represents for `I`, and this function is existentially quantified together with the
     machines. An ID "of a ball" is any `id` such that `idBall I id ∈ 𝔅_⟦I⟧`. The paper
     assumes each ID fits in one register or a few registers. No separate length bound is
     imposed here: the IDs produced by Root and Children have length polynomial in `|I|`
     because of their time bounds.
   - **Polynomial.** A single polynomial `p` bounds all three algorithms. This is equivalent
     to separate bounds, since one can take their sum. It matches the paper's `O(f_T(I))`
     with `f_T(I) ≤ |I|^ℓ`.
   - **Root.** On input `I`, the machine halts within `p(|I|)` steps. Its output is an ID
     whose ball is `⟦I⟧`, the root of `T_⟦I⟧`.
   - **Member.** On input `(I, id)`, encoded as `pairWord I id` over `Option Bool`, the
     machine halts within `p(|I|)` steps. It outputs an element of the ball
     `idBall I id`.
   - **Children.** The machine runs on input `(I, id)`. Its output alphabet is
     `Option Bool`: each ID is written bit by bit and terminated by the marker `none`. The
     conditions are:
     - the output stack is write-only, meaning the machine never removes anything it wrote;
     - from every time point at which the machine has not halted, within `p(|I|)` further
       steps it either completes a new output item or halts. This is polynomial delay:
       before the first output, between consecutive outputs, and after the last output;
     - the machine halts, and the IDs it output represent exactly the children of `B` in
       `T_⟦I⟧`, each child exactly once.
   - Root, Member and Children are only required to behave correctly, and within these
     bounds, for `I ∈ ℐ` and for IDs of balls of `𝔅_⟦I⟧`, which is the scope of the paper's
     definition. Delay and running time are measured in `|I|`, as in the paper.
   - **Difference from the paper's model.** The machine model is Turing machines, not the
     paper's RAM with uniform cost. For running time the two models agree up to a
     polynomial. For delay, a Turing machine with delay polynomial in `|I|` is a requirement
     at least as strong as the RAM one. This is the standard robust formalisation, and the
     paper does not pin down more details.
   - **Scope.** This definition is only the restriction on the fixed part. It makes no claim
     about the complexity of the problem defined by `IsYes`.

6. **Instance as plain data.** `Instance` has four fields: `repr : List Bool` (the word
   `I`), `k : ℕ`, and the threshold `th = thNum / thDen` with `thNum : ℤ` and `thDen : ℕ`.
   `th` is stored as a numerator and a denominator rather than as a `ℚ`, which contains
   proof fields. The paper does not say what values `th` ranges over. Any rational is
   allowed; negative thresholds are trivially met.

7. **Restrictions moved into `IsYes`.** Three restrictions on the measured part are not
   built into the `Instance` type. An input that violates any of them is a no-instance:
   - `I ∈ ℐ` (`x.repr ∈ p.reprs`);
   - `k > 1`;
   - the threshold denominator is non-zero (`thDen ≠ 0`).

8. **`size`.** The size is the sum of four parts:
   - `|I|`, the length of the binary word;
   - the binary length of `k` (`Nat.size k`);
   - the binary length of `|thNum|`, plus one sign bit;
   - the binary length of `thDen`.

   The paper does not say whether `k` is given in unary for `DiversityImplicit` or
   Theorem 6.3. It writes "a value k (in unary)" only for Corollary 5.3 and Theorems
   7.1–7.3. So `k` is counted in binary, following the default convention.

9. **`δ_sum-min`.** It is defined from `u` exactly as in Sec. 6: `0` on singletons, and
   otherwise the sum over `a ∈ S` of `min_{b∈S, b≠a} u(a,b)`. The minimum is taken with
   `Finset.inf'` on the non-empty set `S ∖ {a}`. The fallback value `0` for an empty set is
   never used when `|S| ≥ 2`. `δ` is only evaluated on sets `S'` with `|S'| = k > 1`. The
   comparison `δ_sum-min(S') ≥ th` is done in `ℚ`.

## Corrections by the experimenters (2026-11-20)

The proof run passed and reported that its proof went through
two faults of this file, which are corrected here; stages 2 and 3 are run again.

1. **Prefix, not suffix.** In `AdmitsImplicitUltrametricTree`, the condition that Children
   only appends to its output was written `outputWord c <:+ outputWord c'` (the earlier
   output is a suffix of the later one). `outputWord` lists the output in chronological
   order, so that appending keeps the earlier output as a prefix: `<+:`. With the suffix,
   the construction of the paper could not satisfy the definition.
2. **The ultrametric is computable.** `Param` did not require `u` to be computable, so that
   the hardness could be put in `u` itself. The paper assumes (Section 2) that the value of
   a metric on a pair can be computed efficiently. `Param` now has the field `u_polyTime`:
   a multi-stack Turing machine computes `u` on `U` in polynomial time
   (`IsPolyTimeComputableOn`, with `natOfBits` for the output).
