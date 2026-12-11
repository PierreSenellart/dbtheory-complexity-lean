import Proof.Words
import CslibFrontier.Computability.Complexity.Problems.Clique

/-!
# The reduction from Clique

For a non-hierarchical query `Q` with variables `A ≠ B` and atoms `R ∋ A` (`B ∉ R`), `S ∋ A, B`,
`T ∋ B` (`A ∉ T`), as in the proof of Theorem 4.4, we map a Clique instance `(G, k)` to an
instance `(D, Dr, θ, τ)`. As in the paper, every variable other than `A` and `B` takes a fixed
value (here `0`). The `A`-values are vertices, the `B`-values are codes of edges; `D` contains,
for every atom other than `R` and `T`, the facts of the incidences `(u, code e)` with `u ∈ e`, and
`Dr` the `R`-facts of the vertices and the `T`-facts of the edge codes.
-/

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace Proof

/-- The data extracted from a non-hierarchical query. -/
structure NH (Q : Problem.Query) where
  A : ℕ
  B : ℕ
  r : Q.Atom
  s : Q.Atom
  t : Q.Atom
  hAr : A ∈ Q.atomVars r
  hBr : B ∉ Q.atomVars r
  hAs : A ∈ Q.atomVars s
  hBs : B ∈ Q.atomVars s
  hBt : B ∈ Q.atomVars t
  hAt : A ∉ Q.atomVars t

theorem nonempty_NH (Q : Problem.Query) (h : ¬ Q.IsHierarchical) : Nonempty (NH Q) := by
  classical
  simp only [Problem.Query.IsHierarchical, not_forall, not_or] at h
  obtain ⟨x, -, y, -, hxy, hyx, hd⟩ := h
  obtain ⟨r, hr, hr'⟩ := Finset.not_subset.1 hxy
  obtain ⟨t, ht, ht'⟩ := Finset.not_subset.1 hyx
  obtain ⟨s, hsx, hsy⟩ := Finset.not_disjoint_iff.1 hd
  simp only [Problem.Query.atomsOf, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact ⟨⟨x, y, r, s, t, hr, hr', hsx, hsy, ht, ht'⟩⟩

variable {Q : Problem.Query}

/-- The sorted list of the variables of an atom. -/
def Xs (Q : Problem.Query) (j : Q.Atom) : List ℕ := (Q.atomVars j).sort (· ≤ ·)

/-- The code of an (unordered) edge. -/
def code (e : ℕ × ℕ) : ℕ := max e.1 e.2 * max e.1 e.2 + min e.1 e.2

/-- The edges of the graph between distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices))

/-- The incidences `(u, code e)` with `u` an endpoint of the edge `e`. -/
def incid (G : Graph) : List (ℕ × ℕ) :=
  (goodEdges G).flatMap (fun e => [(e.1, code e), (e.2, code e)])

/-- The value of variable `v` in the assignment with `A ↦ u`, `B ↦ c`, everything else `↦ 0`. -/
def val (A B u c v : ℕ) : ℕ := if v = A then u else if v = B then c else 0

/-- The pairs of a tuple over the variable list `X`, under the assignment `val A B u c`. -/
def tupL (X : List ℕ) (A B u c : ℕ) : List (ℕ × ℕ) := X.map (fun v => (v, val A B u c v))

/-- The atoms other than `R` and `T`. -/
def others (W : NH Q) : List Q.Atom :=
  (List.finRange Q.atoms.length).filter (fun j => decide (j ≠ W.r ∧ j ≠ W.t))

/-- The facts of `D`. -/
def Dlist (W : NH Q) (G : Graph) : List Problem.Fact :=
  (others W).flatMap (fun (j : Q.Atom) => (incid G).map
    (fun uc => (j.val, (tupL (Xs Q j) W.A W.B uc.1 uc.2).toFinset)))

/-- The facts of `Dr`. -/
def Drlist (W : NH Q) (G : Graph) : List Problem.Fact :=
  G.vertices.map (fun u => ((W.r : ℕ), (tupL (Xs Q W.r) W.A W.B u 0).toFinset)) ++
    (goodEdges G).map (fun e => ((W.t : ℕ), (tupL (Xs Q W.t) W.A W.B 0 (code e)).toFinset))

/-- The budget `θ = k + k(k-1)/2`. -/
def theta (k : ℕ) : ℕ := k + k * (k - 1) / 2

/-- The target `τ = k(k-1)`, except for `k = 1` without vertices. -/
def tau (G : Graph) (k : ℕ) : ℕ := if k = 1 ∧ G.vertices = [] then 1 else k * (k - 1)

/-- The reduction. -/
def reduce (W : NH Q) (x : CliqueInstance) : Problem.Instance :=
  ⟨(Dlist W x.graph).toFinset, (Drlist W x.graph).toFinset, theta x.m, tau x.graph x.m⟩

/-! ### The encoded output -/

def Dwords (W : NH Q) (G : Graph) : List (List Bool) :=
  (others W).flatMap (fun (j : Q.Atom) => (incid G).map
    (fun uc => factWord j.val (tupL (Xs Q j) W.A W.B uc.1 uc.2)))

def Drwords (W : NH Q) (G : Graph) : List (List Bool) :=
  G.vertices.map (fun u => factWord (W.r : ℕ) (tupL (Xs Q W.r) W.A W.B u 0)) ++
    (goodEdges G).map (fun e => factWord (W.t : ℕ) (tupL (Xs Q W.t) W.A W.B 0 (code e)))

theorem map_encFact_Dlist (W : NH Q) (G : Graph) :
    (Dlist W G).map Spec.encFact = Dwords W G := by
  simp [Dlist, Dwords, List.map_flatMap, Function.comp_def, encFact_toFinset]

theorem map_encFact_Drlist (W : NH Q) (G : Graph) :
    (Drlist W G).map Spec.encFact = Drwords W G := by
  simp [Drlist, Drwords, Function.comp_def, encFact_toFinset]

/-- The encoding of the reduced instance, as a function of the source instance. -/
def reduceWord (W : NH Q) (x : CliqueInstance) : List Bool :=
  encPair encBits (encPair encBits (encPair encNat encNat))
    (dbWord (Dwords W x.graph), dbWord (Drwords W x.graph), theta x.m, tau x.graph x.m)

theorem enc_reduce (W : NH Q) (x : CliqueInstance) :
    Spec.enc (reduce W x) = reduceWord W x := by
  change Spec.encFields _ = _
  simp only [reduce, reduceWord, Spec.encFields]
  rw [encPair_apply, encPair_apply, encPair_apply, encPair_apply, encPair_apply, encPair_apply]
  rw [encDatabase_toFinset, encDatabase_toFinset, map_encFact_Dlist, map_encFact_Drlist]
  rfl

end Proof
