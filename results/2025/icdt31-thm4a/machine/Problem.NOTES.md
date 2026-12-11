# Notes on Problem.lean

Formalised problem: Theorem 4, first claim. This is the answering problem for
datalog^○◇ queries (not necessarily linear), in data complexity. There is one decision
problem for each fixed query `(π, G)`. Section numbers below refer to the full version
(`paper/full-version.txt`). The published version has the same definitions.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Op` (`next`, `prev`, `future`, `past`) | the temporal operators ○, ○⁻, ◇, ◇⁻ (Sect. 2, BNF (5) and the text after it) |
| `Atom`, `Literal` | an atom `R(Z₁,…,Zₘ)` over variables, and a temporalised atom `O* R(U)` with an arbitrary sequence `O*` of operators (rule form (11)) |
| `Rule` | a datalog^○◇ rule `C(X) ← O* R₁(U₁) ∧ ⋯ ∧ O* Rₛ(Uₛ)` (11) |
| `Query` | a datalog^○◇ query `(π, G)`: a program (a finite set of rules) and a goal predicate (Sect. 2.1) |
| `Query.idb`, `Query.IsEDB` | `IDB(π)` (relations in rule heads) and `EDB(π)` (the remaining relations) |
| `Query.HasArity` | the arity of a relation symbol in the schema |
| `Query.WellFormed` | the syntactic conditions on queries: each relation symbol has one arity; head variables appear in the body; `G` is an IDB atom |
| `GroundAtom` | a ground atom `R(d₁,…,dₘ)` |
| `Instance` | the measured input: a temporal database `D = ⟨D_l,…,D_r⟩` (Sect. 2), a tuple `(d₁,…,d_k)`, and a timestamp `ℓ` |
| `Instance.last` | `r`, so `tem(D) = [l, r]` |
| `Instance.Fact` | `R(d̄) ∈ D_t`. A slice outside `tem(D)` is empty, as in clause (6) |
| `Instance.InDomain` | `d ∈ Δ_D`, the objects that occur in `D` |
| `evalOps` | the semantics of the operators: clauses (8) and (9), and their symmetric versions for ○⁻ and ◇⁻ |
| `Holds` | membership of an atom in a slice `E_t` of an enrichment `E`. EDB atoms are exactly those of `D`, and IDB atoms are given by `E` |
| `IsModel` | "E is a model of π and D" (Sect. 2.1): (i) `E` is an enrichment of `D` (over `EDB(π) ∪ IDB(π)`, with `Δ_E = Δ_D`, and its EDB atoms are those of `D`); (ii) `E ⊨` every rule, for every `ℓ ∈ ℤ` and every assignment of objects of `Δ_E` to the rule's variables |
| `CertainAnswer` | `D, π, ℓ ⊨ G(d̄)`: `E, ℓ ⊨ G(d̄)` for every model `E` of `π` and `D` |
| `Param` | the fixed part, a well-formed datalog^○◇ query `(π, G)` |
| `IsYes` | the answering problem for `(π, G)`: given `D`, `d̄ ∈ Δ_D^k` and `ℓ ∈ tem(D)`, is `⟨d̄, ℓ⟩` a certain answer to `(π, G)` over `D`? |
| `size` | the size of the input (see below) |

## Modelling choices

1. **Which queries.** The theorem says "(monadic) datalog^○◇", meaning the claim holds
   both for the full language and for its monadic fragment. `Param` covers all
   datalog^○◇ queries: programs need not be monadic, linear or connected. The monadic
   variant of the claim is the subfamily of these problems where every rule head of `π`
   has arity 1.
   - The paper says that its results are about connected programs. However, Theorem 4
     is stated for datalog^○◇ as defined in Sect. 2.1, without the connectedness
     condition. Elsewhere in the paper (for example Theorem 13), connectedness is
     always stated explicitly. So connectedness is not imposed here.
2. **Symbols as numbers.** Relation symbols, variables and domain objects are natural
   numbers. A program is a list of rules, and its order and repetitions do not matter.
   A slice of a temporal database is a list of ground atoms, read as a set.
3. **Well-formedness of queries** (a subtype in `Param`, since the parameter is fixed):
   - Each relation symbol is used with a single arity throughout `π`. This is the
     schema with fixed arities.
   - Every rule body is non-empty (`s ≥ 1` in (11)).
   - Every head variable occurs in the body.
   - `G ∈ IDB(π)`.
   - Rule heads may repeat variables. The paper does not forbid this.
   - There are no constants in rules. The paper does not mention any.
4. **Operator sequences.** A sequence `O*` is a list, with the outermost operator first.
5. **The schema of the database.** The paper assumes that temporal databases are
   defined over `EDB(π)`. `EDB(π)` is read as the relation symbols that occur in `π`
   but not in a rule head, with the arity they have in `π`. An input whose database
   contains any other atom is a no-instance. This condition is placed in `IsYes`.
6. **Conditions on the measured input that are placed in `IsYes`.** An input that
   violates any of these is a no-instance:
   - `l < r`. The paper requires this of a temporal database, so a database must have
     at least two slices.
   - The database is over `EDB(π)` (item 5).
   - `ℓ ∈ tem(D) = [l, r]`.
   - The tuple has length equal to the arity of `G`.
   - Every object of the tuple lies in `Δ_D`.
7. **Enrichments.** An enrichment `E` is represented by its IDB atoms only, as a
   predicate on (time, relation, tuple). Its EDB atoms are exactly those of `D` at
   every `ℓ ∈ ℤ`, and none exist outside `tem(D)`.
   - `IsModel` requires every IDB atom of `E` to use an IDB symbol with its arity and
     objects from `Δ_D`. This is the condition `Δ_E = Δ_D`.
   - The variables of a rule range over `Δ_E = Δ_D`. The quantification is over
     assignments of the rule's variables only, so a rule without variables is still
     checked when `Δ_D` is empty.
8. **Size.** The paper's `|D|` is the maximum of `|tem(D)|` and the largest slice. That
   is a measure of the database, not an encoding length. `size` instead uses the
   textbook encoding length. It is the sum of:
   - the binary lengths of `l` and `ℓ` (a sign bit plus the bits of the absolute value);
   - one unit per slice, so the length `|tem(D)|` of the timeline is counted, as in the
     paper's `|D|`;
   - for every atom of every slice, one unit plus the binary lengths of its relation
     symbol and of each argument (each with a delimiter unit);
   - the binary lengths of the objects of the tuple.

   Each natural number counts for at least one bit.
