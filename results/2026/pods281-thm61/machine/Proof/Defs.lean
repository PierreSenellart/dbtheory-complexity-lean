import Spec
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.IndependentSet

/-!
# The reduction from `ThreeSATThree` to `CQEval[Σ, V, Q]`

This follows the reduction of the paper (proof of Theorem 6.1), which starts from Independent
Set on 3-regular graphs: every vertex becomes one answer tuple, consisting of the vertex and
its incident edges, each edge being placed at the same position in the tuples of both of its
endpoints. Here the graph is Karp's conflict graph of a CNF formula with at most three
occurrences per variable (one vertex per literal occurrence, edges between occurrences of the
same clause and between complementary occurrences), which has bounded degree:

* the first entry of the tuple of an occurrence is its clause, which realizes all the
  same-clause edges at once;
* the two other entries are the complementary edges of the occurrence. A variable has at most
  three occurrences, so an occurrence has at most two complementary ones. An edge between two
  occurrences that are both the first occurrence of their literal goes to slot `1`; every
  other complementary edge goes to slot `2`. Each occurrence has at most one edge in each
  slot, so the edges are placed consistently (this is the edge colouring of the paper's
  `V_pos` reduction);
* unused slots carry fresh values (`dummy`).

All values are tagged with `Nat.pair` so that the three kinds never collide.
-/

open Cslib.Logic.PL Cslib.Complexity

namespace Thm61

abbrev Occ := Occurrence ℕ

/-- `a` comes strictly before `b` in the formula. -/
def before (a b : Occ) : Bool :=
  decide (a.clause < b.clause) || (decide (a.clause = b.clause) && decide (a.pos < b.pos))

/-- `o` is the first occurrence of its literal. -/
def isFirst (occs : List Occ) (o : Occ) : Bool :=
  !(occs.any fun o' => decide (o'.lit = o.lit) && before o' o)

/-- Complementary occurrences. -/
def compl (o o' : Occ) : Bool := decide (o.lit.1 = o'.lit.1) && (o.lit.2 != o'.lit.2)

/-- Complementary edges placed in slot `1`. -/
def slot1 (occs : List Occ) (o o' : Occ) : Bool :=
  compl o o' && isFirst occs o && isFirst occs o'

/-- Complementary edges placed in slot `2`. -/
def slot2 (occs : List Occ) (o o' : Occ) : Bool :=
  compl o o' && !(isFirst occs o && isFirst occs o')

/-- The value of a complementary edge (symmetric in its endpoints). -/
def token (o o' : Occ) : ℕ :=
  Nat.pair 1 (if o.lit.2 then Nat.pair o.vertex o'.vertex else Nat.pair o'.vertex o.vertex)

/-- A fresh value for the unused slot `s` of `o`. -/
def dummy (o : Occ) (s : ℕ) : ℕ := Nat.pair 2 (Nat.pair o.vertex s)

def s1 (occs : List Occ) (o : Occ) : ℕ := (occs.find? (slot1 occs o)).elim (dummy o 1) (token o)
def s2 (occs : List Occ) (o : Occ) : ℕ := (occs.find? (slot2 occs o)).elim (dummy o 2) (token o)

/-- The answer tuple of an occurrence. -/
def tup (occs : List Occ) (o : Occ) : List ℕ := [Nat.pair 0 o.clause, s1 occs o, s2 occs o]

/-- The tuples of the database: `R(tuple)` (relation `0`) for each occurrence, and `U(v)`
(relation `1`) for each value `v` used in them. -/
def facts (φ : CNF ℕ) : List (ℕ × List ℕ) :=
  (occurrences φ).map (fun o => (0, tup (occurrences φ) o)) ++
    ((occurrences φ).flatMap (tup (occurrences φ))).map (fun v => (1, [v]))

/-- The syntactic conditions of `ThreeSATThree`. -/
def syntaxOK (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) && (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))

/-- The schema: `R` (name `0`) of arity `3` and `U` (name `1`) of arity `1`. -/
def schema : Problem.Schema := ⟨{0, 1}, fun r => if r = 0 then 3 else 1⟩

/-- `Q(x, y, z) ← R(x, y, z), U(x), U(y), U(z)`. -/
def query : Problem.CQ := ⟨[0, 1, 2], [(0, [0, 1, 2]), (1, [0]), (1, [1]), (1, [2])]⟩

theorem query_isOver : query.IsOver schema := by
  constructor
  · intro a ha
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [schema]
  · intro x hx
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨(0, [0, 1, 2]), by simp [query], by rcases hx with rfl | rfl | rfl <;> simp⟩

def param (V : Problem.VolumeAssignment) : Problem.Param := ⟨schema, V, query, query_isOver⟩

/-- A fixed yes-instance (for the empty formula). -/
def yesI : Problem.Instance := ⟨{(0, [0, 1, 2]), (1, [0]), (1, [1]), (1, [2])}, 1, 0⟩

/-- A fixed no-instance. -/
def noI : Problem.Instance := ⟨∅, 1, 0⟩

/-- The reduction, with threshold `r · m` for `m` clauses. -/
def red (r : ℕ) (φ : CNF ℕ) : Problem.Instance :=
  if syntaxOK φ then
    (if φ.isEmpty then yesI else ⟨(facts φ).toFinset, φ.length, (((r * φ.length : ℕ) : ℤ) : ℚ)⟩)
  else noI

/-! ## Sorting by rank -/

/-- The number of elements of `L` strictly below `w`. -/
def rank (L : List (List Bool)) (w : List Bool) : ℕ := L.countP (fun w' => !decide (w ≤ w'))

/-- The distinct elements of `L` in increasing order. -/
def sortW (L : List (List Bool)) : List (List Bool) :=
  (List.range L.length).flatMap (fun i => (L.filter (fun w => decide (rank L w = i))).take 1)

/-- The fields of an encoded instance, with the database given by its sorted tuple codes. -/
def toG (i : Problem.Instance) : List (List Bool) × ℕ × ℚ := (Spec.dbWords i.db, i.k, i.th)

/-- The reduction, computed with `sortW`. -/
def redG (r : ℕ) (φ : CNF ℕ) : List (List Bool) × ℕ × ℚ :=
  if syntaxOK φ then
    (if φ.isEmpty then toG yesI else
      (sortW ((facts φ).map Spec.encTuple), φ.length, (((r * φ.length : ℕ) : ℤ) : ℚ)))
  else toG noI

end Thm61
