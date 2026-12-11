# Notes on `Problem.lean`: the problem `MA^RA_dec`

Source: J. Comer and V. Tannen, *The Complexity of Finding Missing Answer Repairs*,
Corollary 4.3 item 3 ("MA^RA_dec is undecidable"). The problem is MA^L_dec from
Definition 3.2 item 1 with L = RA, and it uses the notions of update and repair from
Definition 3.1 and the basic notions of Section 2 ("Basic notation and definitions").

## Correspondence between definitions

| Lean | Paper |
|---|---|
| `Const := ℕ` | The countably infinite set of constants `Dom` (Section 2). |
| `Schema := List ℕ` | The finite EDB schema `Σ` with the arities `arity(F)` of its symbols (Section 2). Symbol `R` is the index `R < Σ.length` and has arity `Σ[R]`. |
| `Fact`, `IsFact` | A fact is an extensional atom with no variables, `R(c₁,…,cₖ)` with `R ∈ Σ` and `k = arity(R)`. `Facts(Dom)` is the set of `f` with `IsFact Σ f`. |
| `Database`, `IsDatabase` | An instance is a finite set of facts (Section 2). |
| `RAExpr`, `RAExpr.arity`, `RAExpr.WellTyped`, `RAExpr.eval` | Queries of the relational algebra RA and their answers `Q(I)`. The paper does not define RA itself; it cites Abiteboul, Hull and Vianu [1]. See the modeling choices below. |
| `Update`, `Update.IsUpdateFor`, `Update.apply` | Definition 3.1: an update for `I` is `U = (Ins, Del)` with `Ins ⊆ Facts(Dom) \ I` and `Del ⊆ I` finite, and `I_U = (I ∪ Ins) \ Del`. |
| `IsRepair` | Definition 3.1: `U` is a repair with respect to `⟨Q, I, a⟩` if `a ∈ Q(I_U)`. |
| `Instance` | An input `⟨Q, I, a⟩` of MA^L_dec (Definition 3.2), together with the schema `Σ`. |
| `IsYes` | Definition 3.2 item 1: a repair with respect to `⟨Q, I, a⟩` exists. This includes the input conditions `Q ∈ RA`, "`I` is an instance", and `len(a) = arity(Q)`. |
| `size` | The usual textbook encoding length of the input. |

## Modeling choices

1. **The schema is part of the input.** The paper fixes a finite EDB schema `Σ` but does
   not say which one (Sections 1 and 3: "we consider the schema Σ … to be fixed").
   `Problem.Instance` has to be a single type, so `Σ` is carried as a list of arities in
   the field `schema`. For any fixed `Σ`, the paper's problem for `Σ` is exactly the
   restriction of `IsYes` to the inputs with `schema = Σ`. Relation symbols are the
   natural numbers `0, …, Σ.length − 1`.
2. **Domain.** `Dom = ℕ`. Inserted facts may use any constant, including constants
   outside the active domain of `Q` and `I`, as Definition 3.1 requires
   (`Ins ⊆ Facts(Dom)`).
3. **Which relational algebra.** The paper does not fix a presentation of RA. I use the
   unnamed (positional) relational algebra of Abiteboul–Hull–Vianu (the SPC algebra
   extended with union and difference). Its operators are:
   - base relations `R`;
   - constant singletons `{⟨c⟩}`;
   - selections `σ_{i=j}` and `σ_{i=c}`;
   - projections `π_{i₁,…,iₖ}`, where positions may be repeated or reordered and the
     empty projection is allowed (so Boolean, arity-0 queries exist);
   - cartesian product `×`;
   - union `∪`;
   - difference `−`.

   This algebra is equivalent to the named algebra (SPJRU with difference) and to
   domain-independent relational calculus. Its semantics does not depend on an ambient
   domain, so `Q(I)` is a finite set computed directly. Positions are 0-based.
4. **Ill-formed inputs are no-instances.** The paper assumes the following input
   conditions, and `IsYes` requires them instead of the types enforcing them:
   - the query is well-typed over `Σ`: its relation symbols are in `Σ`, selection and
     projection positions are smaller than the argument's arity, and the arguments of
     `∪` and `−` have equal arity;
   - `I` contains only facts over `Σ` with the correct arities;
   - `len(a) = arity(Q)`.

   An input that violates any of these is a no-instance. `RAExpr.eval` is total. For
   well-typed queries over well-formed instances it never reads an out-of-range position,
   so the default value used by `List.getD` does not matter.
5. **Updates.** Updates are pairs of `Finset`s, so they are finite. `Ins` must consist of
   facts over `Σ` (`Facts(Dom)` contains only extensional atoms of the correct arity) that
   are not in `I`, and `Del ⊆ I`. The size of an update plays no role in MA_dec.
6. **Size.** A natural number `n` counts as `⌊log₂ n⌋ + 1` bits (1 bit for `0`). A list of
   numbers costs 1 plus the bit lengths of its entries. A query costs 1 per syntax-tree
   node plus the bit lengths of its relation symbols, positions and constants. The
   instance costs 1 plus, for each fact, the bit length of the relation symbol plus the
   size of its tuple. The total size is the sum of the sizes of the schema, the query,
   the instance and the tuple. The paper gives no number in unary.
