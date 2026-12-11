# Notes on `Problem.lean`

Formalized result: Theorem 4 (second claim) of Artale, Gnatenko, Ryzhikov,
Zakharyaschev, *Deciding the Data Complexity of LTL Monadic Datalog Queries*:
"answering linear (monadic) datalog^○◇ queries is NL-complete" (data complexity).
For each fixed linear query `(π, G)` there is one decision problem: the answering
problem of Section 2.1 (full version, p. 7).

## Correspondence with the paper

| Lean | Paper (full version) |
|---|---|
| `RelSym` | relation symbol `R` with associated arity `m ≥ 0` (Preliminaries, "relational schema") |
| `GroundAtom` | ground atom `R(d₁,…,dₘ)`; `dᵢ` are domain objects |
| `Atom` | atom `R(Z₁,…,Zₘ)` over variables (BNF (5)) |
| `TOp` | operators `○`, `○⁻`, `◇`, `◇⁻` |
| `TAtom` | temporalised atom `O* R(U)` in rule bodies, form (11) |
| `Rule` | rule `C(X) ← O* R₁(U₁) ∧ ⋯ ∧ O* Rₛ(Uₛ)`, form (11) |
| `Program` | program: finite set of rules |
| `Query` | datalog^○◇ query `(π, G)`, `G` the goal predicate |
| `IsIDB`, `IsEDB` | `IDB(π)` (relations in rule heads) and `EDB(π)` (the rest) |
| `Query.WellFormed` | syntactic conditions of Section 2.1: atoms respect arities, all head variables appear in the body, `G` is an IDB predicate |
| `Rule.IsLinear`, `Query.IsLinear` | "a rule is linear if its body contains at most one IDB atom"; a program is linear if all its rules are |
| `TemporalDB` | temporal database `⟨D_l,…,D_r⟩` (Preliminaries) |
| `TemporalDB.Holds` | `R(d̄) ∈ D_ℓ` with `ℓ ∈ [l,r]` (clause (6)) |
| `TemporalDB.InTem` | `ℓ ∈ tem(D) = [l,r]` |
| `TemporalDB.InDomain` | `Δ_D`, the objects occurring in `D` |
| `TemporalDB.OverEDB` | "temporal databases … are defined over `EDB(π)`", together with `l < r` |
| `Interp` | infinite temporal database `E = ⟨E_ℓ⟩_{ℓ∈ℤ}` |
| `evalOps` | semantics (8), (9) and their symmetric versions for `○⁻`, `◇⁻` (with `ℓ' > ℓ` / `ℓ' < ℓ` strict) |
| `IsEnrichment` | enrichment of `D`: over `EDB(π) ∪ IDB(π)`, `Δ_E = Δ_D`, EDB atoms of `E` are exactly those of `D` at every `ℓ ∈ ℤ` |
| `SatisfiesRule` | `E ⊨ C(X) ← ψ(X,U)`: for all `ℓ ∈ ℤ` and tuples from `Δ_E`, body implies head |
| `IsModel` | model of `π` and `D` |
| `Entails` | `D, π, ℓ ⊨ C(d̄)` (holds in every model) |
| `Param` | linear datalog^○◇ queries `(π, G)` (well-formed and linear) |
| `Instance` | input of the answering problem: `D`, `d̄`, `ℓ` |
| `size` | encoding length of the instance |
| `IsYes` | `⟨d̄, ℓ⟩` is a certain answer to `(π, G)` over `D` |

## Modeling choices

- **Parameter class.** The claim is stated for "linear (monadic)" queries. `Param`
  is the class of all linear datalog^○◇ queries of arbitrary arity (rules need
  not be monadic); linear monadic queries form a subclass of it. No connectedness
  or other restriction is imposed. All four operators may be used, nested
  arbitrarily, in front of any body atom (EDB or IDB).
- **Param is a subtype.** Well-formedness and linearity are proof components of
  `Param` (the fixed part as the paper restricts it); `Instance` is pure data.
- **Relation symbols** are pairs (name, arity) with natural-number names, so a
  symbol carries its arity and arities are automatically consistent across the
  program and the database. Variables and objects are natural numbers.
- **Rule bodies** are non-empty lists of temporalised atoms, following form (11)
  and the BNF (5), which only produces non-empty conjunctions. Repeated variables
  in heads and repeated atoms in bodies are allowed (the paper does not exclude
  them). "At most one IDB atom" counts occurrences in the body list.
- **A program** is a list of rules (a finite set; duplicates are harmless).
- **EDB(π)** is the set of relation symbols occurring in rule bodies that do not
  occur in any head; IDB(π) those occurring in heads.
- **Conditions on the instance placed in `IsYes`** (inputs violating them are
  no-instances): `D` has `l < r`, i.e. at least two slices, as the paper requires
  in its definition of temporal database; every atom of `D` uses a symbol of
  `EDB(π)` with the right number of arguments; the tuple `d̄` has length equal to
  the arity of `G` and its entries are in `Δ_D`; `ℓ ∈ tem(D)`.
- **Temporal database encoding.** `D` is given by its first timestamp `l ∈ ℤ` and
  the list of slices `D_l, D_{l+1}, …, D_r` (each a `Finset` of ground atoms), so
  `r = l + (number of slices) − 1`; this is the "finite sequence of databases" of
  the paper.
- **Enrichments** are modeled as arbitrary predicates `ℤ → GroundAtom → Prop`;
  the condition `Δ_E = Δ_D` is expressed as "every argument of every atom of `E` is
  in `Δ_D`" (the inclusion `Δ_D ⊆ Δ_E` is automatic, since the EDB atoms of `E`
  are those of `D`). Assignments of rule variables range over `Δ_D`.
- **Size.** The paper defines `|D|` as `max(|tem(D)|, max_i |D_i|)`, which ignores
  the bit length of objects and timestamps. `size` uses instead the textbook
  encoding length: binary length (`Nat.size n + 1`) of every natural number,
  binary length plus a sign bit for the integers `l` and `ℓ`, one unit per slice
  (so `|tem(D)|` is counted), and for every atom the bit lengths of its relation
  name, arity and arguments, plus the tuple `d̄`. For a fixed schema this is
  polynomially related to the paper's measure up to logarithmic factors from the
  binary object names and timestamps.
