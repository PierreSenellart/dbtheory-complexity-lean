# Notes on `Problem.lean`

The formalized problem is the one in Lemma 17 of the paper (full version, Section 5 and
Appendix D): **given a connected linear monadic query `(π, G)` in plain datalog, decide whether
it is bounded.**

## Correspondence with the paper

| Lean declaration | Paper definition |
|---|---|
| `Atom` | an atom `R(Z₁,…,Zₘ)` (Section 2). In a rule its arguments are variables, and in a database they are objects. |
| `Rule` | a rule (11) `C(X) ← R₁(U₁) ∧ ⋯ ∧ Rₛ(Uₛ)` with no temporal operators. This is what *plain datalog* means (Section 2.1). |
| `Instance` | a query `(π, G)`: a program `π` (a finite set of rules) and a goal predicate `G` (Section 2.1). |
| `IsIDB`, `IsEDB` | `IDB(π)` is the set of relations that appear in rule heads. `EDB(π)` is "the rest", i.e. the relations of the program that occur in no head. |
| `ConsistentArities` | the program is over a relational schema Σ, where each relation symbol has one arity (Section 2). |
| `RuleSafe` | "All variables from the head must appear in the body" (Section 2.1). |
| `RuleMonadic` | "monadic if the arity of its head is 1". |
| `RuleLinear` | "linear if its body contains at most one IDB atom". |
| `GaifmanAdj`, `bodyVars`, `RuleConnected` | the Gaifman graph of a rule body and its connectedness. A program is connected when all of its rules are connected. |
| `WellFormed` | `(π, G)` is a connected linear monadic plain datalog query, with `G` an IDB atom ("G an IDB atom, called the goal predicate"). |
| `Database`, `IsDatabaseOver` | a database is a finite set of ground atoms. When π is fixed, databases are over `EDB(π)`. |
| `domain` | `Δ_D`, the set of objects that occur in `D`. |
| `IsModel` | a model `E` of π and `D` (Section 2.1), specialised to the atemporal case. `E` is an enrichment of `D`: its EDB atoms are exactly those of `D`, and `Δ_E = Δ_D`. `E` also satisfies every rule under every assignment. |
| `Entails` | `D, π ⊨ C(d)`: `C(d)` holds in every model of π and `D`, i.e. `d` is a certain answer. |
| `stage` | the stages of bottom-up evaluation of π on `D`. |
| `Bounded` | predicate (query) boundedness of `(π, G)`. |
| `IsYes` | `WellFormed I ∧ Bounded I.rules I.goal`. |
| `size` | the size `|π|`, i.e. the number of symbols needed to write the program down, plus the goal. |

## Modeling choices

1. **Definition of boundedness.** The paper does not define boundedness formally. It writes
   "Plain datalog queries are either in AC⁰ (called bounded), or L-hard (unbounded)", refers to
   [14] (Cosmadakis, Gaifman, Kanellakis, Vardi), and says that "query boundedness" is also called
   "predicate boundedness", as opposed to program boundedness. I use the standard predicate
   boundedness of [14]: some constant `N` exists such that, for every finite database `D` over
   `EDB(π)`, every certain answer `G(d)` is already produced by the `N`-th stage of bottom-up
   evaluation.
   - The full answer is taken from the paper's model-based semantics (`Entails`). It coincides
     with the least fixpoint, i.e. the union of all stages.
   - For linear programs, `G(d)` is in stage `k` exactly when some expansion `w ∈ expand(π, G)`
     of length at most `k` satisfies `D ⊨ w(d)`. So this definition agrees with the
     expansion-based reading used in the paper (Section 2.1.1 and Example 7).
   - Program boundedness (every IDB bounded) is *not* the property used here. The paper stresses
     that Lemma 17 is about query boundedness.

2. **Input restrictions are in `IsYes`.** The following conditions are part of `WellFormed`, so an
   instance that violates any of them is a no-instance: safety, monadic heads, linearity,
   connectedness of every rule body, consistent arities, and `G ∈ IDB(π)`.

3. **Linearity with repeated atoms.** The body is a list. "At most one IDB atom" is read as "all
   IDB atoms of the body are equal". A conjunction that repeats the same IDB atom therefore still
   counts as linear, since as a conjunction it contains a single atom.

4. **Names are natural numbers.** Relation symbols, variables and database objects are natural
   numbers. A program is a list of rules; duplicate rules have no effect on the semantics.
   Databases range over finite sets of ground atoms whose objects are natural numbers. This loses
   nothing, because boundedness is invariant under renaming objects.

5. **EDB schema and databases.** `EDB(π)` is taken to be the set of relation symbols that occur
   in some rule body and in no rule head. Databases may contain only atoms over `EDB(π)`, each
   with the arity the relation has in π.

6. **Enrichments.** In the atemporal setting an enrichment is a set of atoms. Its EDB atoms are
   exactly those of `D`, and its other atoms are unary IDB atoms over `Δ_D` (all IDB relations are
   unary because the program is monadic). Rule satisfaction quantifies over all assignments
   `ℕ → ℕ`. Because rules are safe and every body variable occurs in a body atom, this is the same
   as quantifying over assignments into `Δ_E = Δ_D`.

7. **Size.** The paper defines `|π|` as the number of symbols needed to write π down, with each
   relation symbol counted as one symbol. Because the names here are natural numbers, `size`
   counts each occurrence of a relation symbol or variable by the length of its binary
   representation (at least 1 bit), and adds the binary length of the goal. Under a canonical
   renaming of symbols this is within a logarithmic factor of `|π|`.
