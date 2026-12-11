# Notes on `Problem.lean`

Formalized result: Theorem 3.4, item (2) of Calautti, Livshits, Pieris and Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024). For each PT ∈ {ALL, NR, UN} and each linear Datalog
query Q, the paper considers the problem WhyMinimal_PT[Q] (Section 3.2):

> INPUT: a database D over edb(Σ), a tuple t̄ ∈ dom(D)^{ar(R)}, and a database D′ ⊆ D.
> QUESTION: D′ ∈ whymin_PT(t̄, D, Q)?

## Correspondence between declarations and the paper

| Lean declaration | Paper |
|---|---|
| `Pred` | relation name with arity, `R/n` (Section 2, "Relational Databases") |
| `Atom τ`, `Fact`, `Const`, `Var` | atoms `R(t̄)`, facts (atoms with only constants), the sets C and V |
| `Atom.WellFormed` | "t̄ is an n-tuple" for `R/n` |
| `Database`, `DatabaseOver` | database = finite set of facts; "database over S" |
| `dom` | active domain dom(D) |
| `Rule`, `Rule.WellFormed` | Datalog rule `R₀(x̄₀) :- R₁(x̄₁),…,Rₙ(x̄ₙ)`, n ≥ 1, constant-free, every head variable occurs in the body |
| `Program`, `Program.WellFormed` | Datalog program = finite set of rules |
| `idb`, `sch`, `edb` | idb(Σ), sch(Σ) = edb(Σ) ∪ idb(Σ), edb(Σ) |
| `Program.Linear` | linear Datalog program (at most one atom of body(σ) over idb(Σ)) |
| `base` | base(D, Σ) |
| `Atom.subst` | applying h : ⋃ x̄ᵢ → C to an atom |
| `LabeledTree`, `LabeledTree.IsTree`, `Edge` | finite labeled rooted tree T = (V, E, λ) |
| `LabeledTree.IsLeaf`, `support` | leaves; support(T) (Section 3) |
| `LabeledTree.IsProofTree` | Definition 2.1 (proof tree), including λ : V → base(D, Σ) |
| `LabeledTree.NonRecursive` | Definition 2.3 (non-recursive proof tree) |
| `LabeledTree.InSubtree`, `SubtreeIso` | T[v] and isomorphism T[v] ≈ T[u] (Section 2.2) |
| `LabeledTree.Unambiguous` | Definition 2.5 (unambiguous proof tree) |
| `Case`, `Case.Mem` | the classes ALL, NR, UN of proof trees |
| `Param` | the fixed part: the class PT plus a linear Datalog query Q = (Σ, R) with R ∈ idb(Σ) (class LDat) |
| `caseOf` | the class PT of the fixed part |
| `Instance` | the measured part: D, t̄, D′ |
| `size` | size of (D, t̄, D′) |
| `IsMinimal` | PT-minimal proof tree (Section 3.2) |
| `InWhyMin` | Definition 3.3: D′ ∈ whymin_PT(t̄, D, Q) |
| `IsYes` | the question of WhyMinimal_PT[Q], together with the input restrictions |

## Modeling choices

1. **Constants, variables, relation names** are natural numbers. A predicate is a pair (name, arity);
   two predicates with the same name and different arities are simply different predicates. This
   avoids a separate schema S: the schema is implicit, and every atom is required to have as many
   arguments as the arity of its predicate (`Atom.WellFormed`). The schema S of the paper plays no role
   beyond sch(Σ), which is what proof trees use.
2. **Rule bodies are lists** `R₁(x̄₁), …, Rₙ(x̄ₙ)`, as written in the paper; a node using a rule with n body
   atoms has exactly n children (Example 2.2 shows two children with the same label `A(a)`, so duplicate
   body atoms are kept apart). For **linearity** the body is "treated as the set of its atoms", as the
   paper allows: a rule is linear when all of its body atoms over idb(Σ) are equal (at most one distinct
   intensional atom). This differs from counting list positions only for rules with a repeated
   intensional body atom.
3. **Well-formedness of the query (in `Param`)**: the program is well-formed (each rule satisfies the
   conditions of the paper's syntax), linear, and the answer predicate is in idb(Σ). These are the
   restrictions the paper places on the fixed part (Q ∈ LDat) and are proof fields of `Param`.
4. **Trees.** A finite rooted tree is represented with node set `Fin size`, a designated root, a parent
   function and a labeling. `IsTree` requires that the root is the only node with no parent and that
   there is a rank strictly decreasing along parent links (no cycles); this characterizes finite rooted
   trees. Edges go from parent to child. Every notion used (support, non-recursiveness, unambiguity,
   minimality) is invariant under renaming nodes, so taking `V = Fin n` loses no generality.
5. **Condition (3) of Definition 2.1.** The children of a node are unordered; the paper's enumeration
   u₁,…,uₙ of them is formalized as the existence of a bijection between body positions `Fin n` and the
   children, with child `e i` labeled by the instantiated i-th body atom. The function h is taken total
   (`Var → Const`); only its values on the rule's variables matter.
6. **Labels in base(D, Σ).** Definition 2.1 types λ as V → base(D, Σ); this is imposed explicitly
   (predicate in sch(Σ), correct arity, constants in dom(D)).
7. **Non-recursive trees.** "There exists a path from v to u" is a non-empty directed path
   (`Relation.TransGen` of the edge relation); with the empty path the condition would be unsatisfiable.
8. **Isomorphism of subtrees.** T[v] is the set of nodes reachable from v (reflexive–transitive closure),
   with the edges and labels of T restricted to it. T[v] ≈ T[u] is a bijection between these node sets
   preserving labels and the edge relation in both directions, as in the paper's definition.
9. **Minimality and whymin.** `IsMinimal pt` quantifies over proof trees T′ of the same fact, w.r.t. the same
   D and Σ, belonging to the class PT, with support(T′) ⊊ support(T). `InWhyMin` asks for a tree T in PT
   that is PT-minimal and has support exactly D′ (as a set).
10. **Input restrictions put into `IsYes`.** `Instance` contains only data (`database : Finset Fact`,
    `tuple : List ℕ`, `candidate : Finset Fact`). The input conditions of the paper are conjuncts of `IsYes`,
    so an input that violates them is a no-instance:
    - D is a database over edb(Σ): every fact has a predicate in edb(Σ) and the right number of arguments;
    - t̄ ∈ dom(D)^{ar(R)}: `tuple` has length ar(R) and all its constants occur in D;
    - D′ ⊆ D.
11. **Size.** A natural number n counts as its binary length `Nat.log2 n + 1` (so 0 has length 1). A fact
    counts 1 plus the binary lengths of its predicate's name and arity plus those of its constants. The
    size of an instance is the sum of the sizes of the facts of D, the binary lengths of the constants of
    t̄, and the sizes of the facts of D′. The paper gives no number in unary.
12. **Problem kind.** The paper defines WhyMinimal_PT[Q] directly as a decision problem; nothing else had
    to be chosen there.
