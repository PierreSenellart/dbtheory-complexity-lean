# Notes on `Problem.lean`

The problem is the one in Theorem 25 of Oriol, *Conjunctive Query Containment with Safe
Negation and TGD One-Boundedness* (ICDT 2026): **given a full-ded `t`, is `t` uniformly
one-bounded?** (Definition 20).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Term` | Sec. 2, "A term is either a variable, a constant, or a labelled null". Dependencies contain only variables and constants (see choices below). |
| `Atom` | Sec. 2, "An atom is an n-ary predicate with n terms". A predicate is a name together with an arity; here the arity is the length of the argument list. |
| `Instance` | Sec. 2, a (full-)dependency `∀x. ϕ(x) → ∨_{i=1..n} P_i(x_i)`: `lhs` is the conjunction `ϕ` = LHS(t), `rhs` is the disjunction = RHS(t). |
| `GAtom`, `Database` | Sec. 2, ground atom; "A database D is a finite set of ground atoms". Models are also represented as finite sets of ground atoms. |
| `Subst`, `Term.subst`, `Atom.subst` | Sec. 2, ground substitution and its application `a[σ]`. |
| `IsFull` | Sec. 2, "with x_i ⊆ x … we do not consider existential variables (i.e. all the variables appearing in the RHS also appear in the LHS)". |
| `IsDed` | Sec. 2, "when it contains several [atoms in its RHS], we call it a ded"; Sec. 1, "a full-ded when n > 1". |
| `LhsHolds` | Sec. 2, homomorphism `σ` from a conjunction of atoms to `D`, `D ⊨ LHS(t)[σ]`. |
| `Satisfies` | Sec. 2, `D ⊨ t` iff for any homomorphism `σ` from LHS(t) to `D`, `D ⊨ P_i(x_i)[σ]` for some `P_i(x_i) ∈ RHS(t)`. |
| `IsModel` | Sec. 2, model of an ontology `⟨T, D⟩` with `T = {t}`: a homomorphism from `D` to `M`, and `M` satisfies every dependency of `T`. |
| `IsUniversalModelSet` | Sec. 2, universal model set: a finite set of models `M_1,…,M_n` such that (1) every model `M'` has some `M_i ⇝ M'` and (2) no two members `M_i, M_j` with `M_i ⇝ M_j`. |
| `ObtainedInOneStep` | Obtaining an atom "in at most one chase step" (Sec. 2 for tgds: "either A(c) ∈ D, or there exists a substitution σ s.t. D ⊨ LHS(t)[σ] and A(c) = RHS(t)[σ]"; Def. 20: `a ∈ RHS(t)[σ]`). |
| `UniformlyOneBounded` | Definition 20. |
| `IsYes` | The yes-instances of the problem of Theorem 25: full-deds that are uniformly one-bounded. |
| `size` | Standard size of a dependency (see below). |

## Modeling choices

1. **Input restrictions in `IsYes`.** The problem's inputs are full-deds. `Instance` is any
   pair of lists of atoms; an instance that is not full (`IsFull`) or not a ded (`IsDed`) is a
   no-instance.
2. **"Several" atoms in the RHS.** A ded is taken to be a dependency whose RHS contains at least
   two *distinct* atoms (the RHS is a disjunction, so repeating an atom does not make a tgd a
   ded). Denials (empty RHS) and tgds (one atom) are therefore no-instances.
3. **Empty LHS.** The paper does not require the conjunction `ϕ` to be non-empty; an empty LHS is
   allowed (fullness then forces the RHS atoms to be variable-free).
4. **Names.** Predicate names, variables and constants are natural numbers. A predicate is a
   name together with an arity; two atoms with the same name and different numbers of
   arguments never match, so no arity-consistency condition is needed on instances.
5. **Constants in dependencies.** Dependencies may contain constants (as in the paper's examples,
   e.g. `Train`, and in the dependency `t2` built in Section 6.1, whose LHS contains ground atoms).
   They contain no labelled nulls.
6. **Ground terms are constants; no labelled nulls in databases.** Databases and models are
   finite sets of ground atoms over constants. Consequently a homomorphism between two such sets
   (a substitution on variables and labelled nulls, which leaves constants unchanged) exists iff
   the first is included in the second; this is how `⇝` and "a homomorphism from D to M" appear
   in `IsModel` and `IsUniversalModelSet`. Full dependencies never create nulls, and a null of a
   database behaves in the chase exactly like a fresh constant. Allowing nulls with
   homomorphisms that move them would make "the universal model set" of Definition 20 not
   unique (e.g. renaming the nulls of a universal model set yields another one, whose atoms are
   not of the form `RHS(t)[σ]` with `D ⊨ LHS(t)[σ]`), so that Definition 20 would not express
   the intended chase-based notion; with constants only, the universal model set is unique
   (it is the set of inclusion-minimal models of `⟨t, D⟩`, which always exists), and
   `UniformlyOneBounded` quantifies over it.
7. **Finite models.** Models are finite sets of ground atoms (the paper: "Since we only work with
   full-dependencies, all models are finite"). For full dependencies, every model contains a
   finite model, so condition (1) of the universal model set is unaffected by this choice.
8. **Atoms of `D` itself.** Definition 20 literally asks every atom `a ∈ M` to satisfy
   `a ∈ RHS(t)[σ]` for some `σ` with `D ⊨ LHS(t)[σ]`. Since every model contains `D`, read
   literally this would fail for every ded (take `D` containing an atom whose predicate does
   not occur in RHS(t)). The paper presents Definition 20 as the extension of the classical
   notion for tgds, which states "either A(c) ∈ D, or there exists a substitution σ …"; we use
   that disjunction (`ObtainedInOneStep`), i.e. atoms obtained in *at most* one chase step.
9. **Size.** Each term counts 1 (for its kind) plus the binary length (`Nat.size`) of its
   index; each atom counts 1 plus the binary length of its predicate name plus the sizes of its
   arguments; the size of the dependency is 1 plus the sum of the sizes of the atoms of both
   sides.
