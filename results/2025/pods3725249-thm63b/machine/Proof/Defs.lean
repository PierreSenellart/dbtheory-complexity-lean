import Spec

/-!
# The reduction from counting bipartite perfect matchings

From a Boolean table `A` with `n` rows (the biadjacency matrix of a bipartite graph with left
vertices `a₀, …, aₙ₋₁` and right vertices `b₀, …, bₙ₋₁`) we build

* the database `D_A = { R(2i, 2j+1) : i, j < n, A[i][j] = true }` (one binary relation `R = 0`;
  the constant `2i` stands for `aᵢ`, the constant `2j+1` for `bⱼ`);
* the query `q_n = ⋀ᵢ R(2i, yᵢ) ∧ ⋀ⱼ R(zⱼ, 2j+1)` with pairwise distinct variables
  `yᵢ = 2i`, `zⱼ = 2j+1`;
* the size `k = n`.

A subset of `D_A` satisfies `q_n` iff it covers every left and every right vertex (an edge
cover), and an edge cover with `n` edges of a bipartite graph with `n + n` vertices is a perfect
matching. So `#^fms_{q_n}(n, D_A)` is the number of perfect matchings of `A`.
-/

namespace Reduction

open Problem

/-- The atom `R(2i, yᵢ)`. -/
def rowAtom (i : ℕ) : Atom := ⟨0, [.const (2 * i), .var (2 * i)]⟩

/-- The atom `R(zⱼ, 2j+1)`. -/
def colAtom (j : ℕ) : Atom := ⟨0, [.var (2 * j + 1), .const (2 * j + 1)]⟩

/-- The query `q_n`. -/
def query (n : ℕ) : CQ := (List.range n).map rowAtom ++ (List.range n).map colAtom

/-- The fact `R(2i, 2j+1)`: the edge `{aᵢ, bⱼ}`. -/
def edge (i j : ℕ) : Fact := ⟨0, [2 * i, 2 * j + 1]⟩

/-- Entry `(i, j)` of a table, `false` when missing. -/
def entry (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false

/-- The facts of `D_A`, row by row. -/
def factList (A : List (List Bool)) : List Fact :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => entry A i j).map (edge i)

/-- The database `D_A`. -/
def db (A : List (List Bool)) : Database := (factList A).toFinset

/-- The instance `(q_n, n, D_A)` built from the table `A`. -/
def inst (A : List (List Bool)) : Instance := ⟨query A.length, A.length, db A⟩

/-- The recovery map: the empty table has one perfect matching (the empty query is not
acyclic, so its count is `0`); otherwise the answer is returned unchanged. -/
def post (p : List (List Bool) × ℕ) : ℕ := if p.1.isEmpty then 1 else p.2

end Reduction
