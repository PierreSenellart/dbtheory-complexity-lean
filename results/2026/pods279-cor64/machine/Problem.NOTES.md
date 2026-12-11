# Notes on `Problem.lean`

The result formalized is Corollary 6.4: "the evaluation problem for PGQext is NL
complete", in data complexity. The evaluation problem is the one in Section 2.4 ("Query
Evaluation Problem"): given a query `Q`, a database `D` and a candidate tuple `ā`, decide
whether `ā ∈ ⟦Q⟧_D`. In data complexity the query is fixed (`Param`). The database and the
tuple are measured (`Instance`).

## Declarations and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Cond`, `Cond.Sat` | pattern conditions `θ` (Fig. 1) and `μ ⊨ θ` (§2.3.1) |
| `Pattern`, `Pattern.fv`, `Pattern.WF` | patterns, free variables and side conditions (Fig. 1) |
| `OutItem`, `OutItem.Val`, `outSem` | output patterns `ψ_Ω` (Fig. 1) and `⟦ψ_Ω⟧_G` (Fig. 2) |
| `Assignment`, `.empty`, `.bindOpt`, `.Compatible`, `.join` | variable mappings, `μ_∅`, `{x ↦ n}`, `μ₁ ∼ μ₂`, `μ₁ ⋈ μ₂` (§2.3.1) |
| `Chain`, `power` | `⟦ψ⟧^i_G` (Fig. 2) |
| `Pattern.sem` | `⟦ψ⟧_G` (Fig. 2) |
| `SelCond`, `SelCond.Sat` | selection conditions `$i₁ = $i₂ …` (Fig. 3) and `t̄ ⊨ θ` (§3.2) |
| `ViewKind`, `Query` | the PGQro, PGQrw and PGQext syntax (Fig. 3) |
| `Query.HasArity`, `RawParam`, `RawParam.WellFormed`, `Param` | a PGQext query over a schema `S` (§2.1, Fig. 3) |
| `View`, `EncodesFun`, `View.Valid` | the k-ary property graph view (Def. 3.1 for k = 1, Def. 5.1), and "relations as (partial) functions" (§2.1) |
| `ViewKind.Defined` | the domains of `pgView` (Def. 3.2) and `pgViewext = ⋃_{k≥1} pgView^{=k}` (Defs. 5.2, 5.3) |
| `View.Src/Tgt/Lab/Prop` | `src, tgt, lab, prop` of `pgView(R₁,…,R₆)` (Defs. 3.2, 5.2: `src := R₃`, …) |
| `Database`, `Database.adom`, `Conforms` | a database over a schema and `adom(D)` (§2.1) |
| `Query.Denotes` | `⟦Q⟧_D` (Fig. 4) |
| `Instance`, `size` | the measured input `(D, ā)` |
| `IsYes` | `ā ∈ ⟦Q⟧_D` |

## Modeling choices

1. **Domains.** The set `C` of domain elements is `ℕ`. Labels `L`, keys `K` and property
   values `P` are also natural numbers, as are node and edge identifiers. The paper assumes
   `N ∪ E ∪ P ⊆ C`, and Definition 3.1 makes labels and keys entries of `R₅`/`R₆`, so they are
   elements of `C` too. Variables (`Vars`) are natural numbers. Relation names are the indices
   `0, 1, …` of the schema list `schema`, where `schema[r] = arity(r)`. The paper requires
   arities to be positive, and `WellFormed` checks this.
2. **Order (Remark 2.1).** The paper assumes ordered structures but never says how the
   order enters the syntax: no order predicate appears in Figs. 1–4. The domain `ℕ` is
   ordered. No order predicate is added to the language and no order relation is required in
   the database. A query can still use an order if the schema has a relation for it.
3. **Identifiers as tuples.** Node and edge identifiers are lists of naturals: 1-tuples
   under `pgView`, k-tuples under `pgViewext` (§5, "each output triple (s,t,μ) has s and t as
   k-tuples, valuations μ map variables to k-tuples"). The paper uses tuple concatenation for
   the encodings: `(e, n) ∈ R₃` is the list `e ++ n`, `R₅` holds `x ++ [ℓ]` and `R₆` holds
   `x ++ [key, value]`.
4. **Output of an identifier.** In the output `Ω`, a variable bound to a k-tuple contributes
   k columns, and the output tuple is the concatenation (`flatten`). This matches the use of
   `((x̄) →* (ȳ))_{x̄,ȳ}` returning `{(ā, b̄)}` in Lemma 9.4. An item `x.k` contributes the
   single value `prop(μ(x), k)`. If that value is undefined, or if `x` is unbound, no output
   tuple is produced from that `μ`. The paper does not say what happens in this case.
   Example 5.1's notation `x.bank` for a component of a composite identifier is not part of
   the grammar of Fig. 1, so it is not modeled.
5. **Anonymous elements.** "x ∈ Vars is optional" is modeled with `Option ℕ`. An anonymous
   node or edge pattern binds nothing (mapping `μ_∅`, `fv = ∅`).
6. **Repetition.** `ψ^{n..m}` takes `n : ℕ` and `m : Option ℕ`, where `none` means `∞`.
   `ψ*` is `ψ^{0..∞}`. `⟦ψ⟧^0_G = {(n,n,μ_∅) | n ∈ N}`. `⟦ψ⟧^i_G` for `i > 0` is literally the
   chain definition of Fig. 2 (`Chain`), and it records the empty mapping.
7. **"Encodes a function".** The paper defines this by the arity condition plus "for every
   `x ∈ X` there is a unique `y ∈ Y` with `(x,y) ∈ R_f`". `EncodesFun` also requires
   `R_f ⊆ X × Y`: an encoding of `f : X → Y` is read as the graph of `f`. Condition (4)
   likewise requires `R₆ ⊆ (R₁ ∪ R₂) × C × C`, with at most one value per (identifier, key).
   The arity conditions of Defs. 3.1/5.1 are stated explicitly.
8. **`pgViewext`.** Its domain is "satisfies the k-ary view conditions for some k ≥ 1"
   (Def. 5.3). The graph does not depend on which `k` is chosen (Def. 5.2 is the identity on
   the six relations), so it is given by the six relations directly. Pattern semantics are
   read off them (`View.Src` etc.).
9. **Partiality.** `⟦·⟧_D` is partial, and `Query.Denotes D q R` means "`⟦q⟧_D` is defined
   and equals `R`".
   - A pattern-matching query is undefined when its six subquery results fail the view
     conditions, since `pgView`/`pgViewext` is a partial function on that domain.
   - A constant `c` (`⟦c⟧_D := c where c ∈ adom(D)`) denotes `{(c)}` when `c ∈ adom(D)` and
     is undefined otherwise. This reads the side condition literally.
   - If `⟦Q⟧_D` is undefined, the instance is a no-instance.
10. **`ψ_Ω(R̄)` of PGQro.** This is the special case of `ψ_Ω(Q̄)` with each `Qᵢ` a relation
    name, and the semantics are the same. It is therefore not a separate constructor:
    `Query.pm .unary` covers both, and `Query.pm .ext` is `ψ^ext_Ω(Q̄)`.
11. **Well-formedness of the fixed part (`Param` is a subtype).** A query over `S` must:
    - use only relation names of `S`;
    - give union and difference arguments of equal arity, as in the proof of Thm. 6.1;
    - give the six subqueries of `ψ_Ω(Q̄)` the arities `1,1,2,2,2,3`, and those of
      `ψ^ext_Ω(Q̄)` the arities `k,k,2k,2k,k+1,k+2` for some `k ≥ 1` (the schemas of Defs. 3.1
      and 5.1);
    - satisfy the side conditions of Fig. 1: `fv ψ₁ = fv ψ₂` for `ψ₁ + ψ₂`, `n ≤ m` for
      repetition, and pairwise-distinct `ωᵢ`.

    Projection and selection indices are not checked statically. The semantics of Fig. 4 /
    §3.2 already handle the range explicitly (`1 ≤ i ≤ n`): a tuple with an out-of-range index
    is not produced, and `$i = $i'` is false. `Ω` may mention variables outside `fv(ψ)`; such
    items produce no tuples (item 4).
12. **Measured part.** The database (`List (Finset (List ℕ))`, one relation per schema
    entry, in order) and the candidate tuple `ā` are measured. `IsYes` additionally requires
    the database to be over the schema: one relation per relation name, with tuples of the
    right arity (`Conforms`). A database that violates this is a no-instance. The candidate
    tuple is part of the measured input because it is part of the input in §2.4 and not part
    of the fixed query.
13. **Size.** `size` sums, for each relation, one unit plus the size of each tuple, and adds
    the size of the candidate tuple. A tuple costs one unit plus the binary length of each
    entry (`Nat.log2 n + 1`, i.e. 1 for 0). Numbers are counted in binary because the paper
    does not give them in unary.
14. **Not added.** Constructs used informally in proofs or examples but absent from
    Figs. 1–4 are not added to the language:
    - intersection;
    - selections with constants (`σ_{p̄=c̄}`);
    - comparisons such as `t.amount > 100`.
