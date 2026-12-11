import Problem

/-!
# The reduction from #PerfMatch (0/1 permanent) to `eval-#ms_ACQ`

This is the construction of the proof of Theorem 6.3 of Bienvenu, Figueira, Lafourcade
(PODS 2025) (full version: Theorem 30), in its first form with an instance-dependent schema
of binary relations, simplified as follows. The bipartite graph `G` with sides
`{a_0, …, a_{n-1}}` and `{b_0, …, b_{n-1}}` is given by a Boolean table `A` (`a_i` and `b_j`
are adjacent iff entry `j` of row `i` is `true`).

* Schema: `n` binary relations `E_0, …, E_{n-1}` (relation `i` is the natural number `i`).
* Query `q_G` (variables: `x = 0` and `y_i = i + 1`):
  `E_i(x, y_i)` for every `i` (the branch of `a_i`), and the "parallel loops"
  `E_k(y_i, y_i)` for every `k ≠ i` (the paper's `R_{I \ {i}}(y_i, y_i)`).
* Database `D_G` (constants: `a = 0` and `b_j = j + 1`):
  `E_i(a, b_j)` for every edge `{a_i, b_j}`, and the loops `E_k(b_j, b_j)` for all `k, j`
  (the paper's `R_I(b_j, b_j)`).

In the paper the variables `x_i` are pinned to `a_i` by a spine reading `R_n ⋯ R_1`, and the
branch `x_i → y_i` reads `R_1 ⋯ R_n`; here the relation name `E_i` of the branch plays the role
of the source vertex `a_i`, so a single variable `x` and a single constant `a` suffice. As in the
paper, the minimal supports are the `n` sets `S_j = E_I(b_j, b_j)` and one support per perfect
matching, so `#ms_{q_G}(D_G) = n + #PerfMatch(G)`.
-/

namespace Proof

open Problem

/-- The main atoms `E_i(x, y_i)`. -/
def mainAtoms (n : ℕ) : List Atom :=
  (List.range n).map fun i => (i, [0, i + 1])

/-- The loop atoms `E_k(y_i, y_i)`, `k ≠ i`. -/
def loopAtoms (n : ℕ) : List Atom :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun k => k ≠ i).map fun k => (k, [i + 1, i + 1])

/-- The query `q_G`. -/
def queryOf (n : ℕ) : Query := mainAtoms n ++ loopAtoms n

/-- The edge facts `E_i(a, b_j)`. -/
def edgeFacts (A : List (List Bool)) : List Atom :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => (A.getD i []).getD j false).map fun j =>
      (i, [0, j + 1])

/-- The loop facts `E_k(b_j, b_j)`. -/
def loopFacts (n : ℕ) : List Atom :=
  (List.range n).flatMap fun j => (List.range n).map fun k => (k, [j + 1, j + 1])

/-- The facts of `D_G`, as a list. -/
def dbList (A : List (List Bool)) : List Atom := edgeFacts A ++ loopFacts A.length

/-- The schema: `n` binary relations. -/
def schemaOf (n : ℕ) : Schema := List.replicate n 2

/-- The instance `(q_G, D_G)`. -/
def reduce (A : List (List Bool)) : Instance :=
  ⟨schemaOf A.length, queryOf A.length, (dbList A).toFinset⟩

/-- Recovery of the permanent from the count of minimal supports. For `n = 0` the permanent is
`1` (and the query is empty, hence not acyclic). -/
def post (p : List (List Bool) × ℕ) : ℕ :=
  if p.1.length = 0 then 1 else p.2 - p.1.length

end Proof
