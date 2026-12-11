import Spec
import Proof.Gadget
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from `VertexCover` to `RES_set(aa)`

A `VertexCover` instance `(G, k)` is read as the multigraph of its listed edges between distinct
declared vertices (`edgesE`), oriented as listed; vertex `u` is renamed to its first position
`idxOf u` in the vertex list. The database is the gadget database `Gadget.db` of the paper's
proof of Proposition 4.1, and the bound is `k + 2m` (Proposition 4.2 with `ℓ = 5`).

To output the canonical sorted encoding of the database without sorting, its facts are
enumerated as `factList`: all pairs `(a, b)` of nodes below the number of nodes, in
lexicographic order, filtered by the fact test `isFact`.
-/

namespace Red

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Problem

/-- The listed edges between distinct declared vertices. -/
def edgesE (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
    decide (e.1 ≠ e.2)

/-- Tail (as a vertex position) of edge `j`. -/
def tl (G : Graph) (j : ℕ) : ℕ := G.vertices.idxOf ((edgesE G).getD j (0, 0)).1
/-- Head (as a vertex position) of edge `j`. -/
def hd (G : Graph) (j : ℕ) : ℕ := G.vertices.idxOf ((edgesE G).getD j (0, 0)).2

/-- Whether `a → b` is one of the four facts of the gadget of edge `j`. -/
def edgeFact (G : Graph) (a b j : ℕ) : Bool :=
  (decide (a = G.vertices.length + tl G j) && decide (b = 2 * G.vertices.length + 3 * j)) ||
  (decide (a = 2 * G.vertices.length + 3 * j) &&
    decide (b = 2 * G.vertices.length + 3 * j + 1)) ||
  (decide (a = 2 * G.vertices.length + 3 * j + 1) &&
    decide (b = 2 * G.vertices.length + 3 * j + 2)) ||
  (decide (a = G.vertices.length + hd G j) && decide (b = 2 * G.vertices.length + 3 * j + 1))

/-- Whether `a → b` is a fact of the database. -/
def isFact (G : Graph) (a b : ℕ) : Bool :=
  (decide (a < G.vertices.length) && decide (b = G.vertices.length + a)) ||
  (List.range (edgesE G).length).any (edgeFact G a b)

/-- The number of nodes `2n + 3m`. -/
def numNodes (G : Graph) : ℕ := 2 * G.vertices.length + 3 * (edgesE G).length

/-- The facts of the database, in lexicographic order. -/
def factList (G : Graph) : List (ℕ × ℕ) :=
  (List.range (numNodes G)).flatMap fun a =>
    ((List.range (numNodes G)).filter fun b => isFact G a b).map fun b => (a, b)

/-- The database `Ξ` built from `G`. -/
def dbG (G : Graph) : Database :=
  Gadget.db G.vertices.length (tl G) (hd G) (edgesE G).length

/-- **The reduction.** Targets above the number of distinct declared vertices (rejected by
`VertexCover`) are sent to a fixed no-instance: a self-loop with budget `0`. -/
def reduce (x : VertexCoverInstance) : Instance :=
  if x.k ≤ x.graph.vertices.toFinset.card then
    ⟨dbG x.graph, x.k + 2 * (edgesE x.graph).length⟩
  else ⟨{(0, .a, 0)}, 0⟩

/-! ### Correctness of the fact enumeration -/

theorem mem_edgesE {G : Graph} {e : ℕ × ℕ} :
    e ∈ edgesE G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [edgesE, and_assoc]

theorem getD_mem {G : Graph} {j : ℕ} (hj : j < (edgesE G).length) :
    (edgesE G).getD j (0, 0) ∈ edgesE G := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

theorem hb (G : Graph) : ∀ j < (edgesE G).length,
    tl G j < G.vertices.length ∧ hd G j < G.vertices.length := by
  intro j hj
  have := mem_edgesE.1 (getD_mem hj)
  exact ⟨List.idxOf_lt_length_iff.2 this.2.1, List.idxOf_lt_length_iff.2 this.2.2.1⟩

theorem isFact_iff {G : Graph} {a b : ℕ} :
    isFact G a b = true ↔ (a, Letter.a, b) ∈ dbG G := by
  rw [dbG, Gadget.mem_db]
  simp only [isFact, edgeFact, Gadget.SF, Gadget.AF, Gadget.BF, Gadget.CF, Gadget.DF,
    Gadget.fact_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨a, h1, rfl, h2⟩
    · exact Or.inr ⟨j, hj, by tauto⟩
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨j, hj, by tauto⟩

theorem isFact_lt {G : Graph} {a b : ℕ} (h : isFact G a b = true) :
    a < numNodes G ∧ b < numNodes G := by
  rw [isFact_iff, dbG, Gadget.mem_db] at h
  simp only [Gadget.SF, Gadget.AF, Gadget.BF, Gadget.CF, Gadget.DF, Gadget.fact_eq] at h
  unfold numNodes
  rcases h with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · omega
  · have := hb G j hj
    omega

theorem mem_factList {G : Graph} {a b : ℕ} :
    (a, b) ∈ factList G ↔ (a, Letter.a, b) ∈ dbG G := by
  rw [← isFact_iff]
  simp only [factList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', -, b', ⟨-, h⟩, rfl, rfl⟩
    exact h
  · intro h
    have := isFact_lt h
    exact ⟨a, this.1, b, ⟨this.2, h⟩, rfl, rfl⟩

theorem pairwise_factList (G : Graph) :
    (factList G).Pairwise fun x y => toLex x < toLex y := by
  unfold factList
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp fun h => ?_
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)
  · refine List.pairwise_lt_range.imp fun h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem sortedFacts_dbG (G : Graph) : Spec.sortedFacts (dbG G) = factList G := by
  have hpw := pairwise_factList G
  have key : ((dbG G).map Spec.factKey).sort (· ≤ ·) = (factList G).map toLex := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_map]; exact hpw.imp le_of_lt
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro x
        rw [Finset.mem_sort, Finset.mem_map, List.mem_map]
        constructor
        · rintro ⟨⟨p, ⟨⟩, q⟩, hf, rfl⟩
          exact ⟨(p, q), mem_factList.2 hf, rfl⟩
        · rintro ⟨⟨p, q⟩, hf, rfl⟩
          exact ⟨(p, .a, q), mem_factList.1 hf, rfl⟩
      · rw [List.nodup_map_iff toLex.injective]
        exact hpw.imp fun h => ne_of_lt h ∘ congrArg toLex
  rw [Spec.sortedFacts, key, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-! ### Correctness of the reduction -/

theorem reduce_correct (x : VertexCoverInstance) : x ∈ VertexCover ↔ IsYes (reduce x) := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk, reduce]
  dsimp only
  split_ifs with hk
  · simp only [IsYes, hk, true_and]
    constructor
    · rintro ⟨S, hSV, hS, hcard⟩
      refine Gadget.resAtMost_mono (Gadget.dir1 (hb G) (S.image G.vertices.idxOf) ?_)
        (by have := Finset.card_image_le (s := S) (f := G.vertices.idxOf); omega)
      intro j hj
      have he := mem_edgesE.1 (getD_mem hj)
      have := hS _ he.2.1 _ he.2.2.1 ((Cslib.Complexity.Graph.toSimpleGraph_adj).2 ⟨he.2.2.2, Or.inl he.1⟩)
      rcases this with h | h
      · exact Or.inl (Finset.mem_image_of_mem _ h)
      · exact Or.inr (Finset.mem_image_of_mem _ h)
    · rintro ⟨X, -, hno, hX⟩
      obtain ⟨CI, hCI, hcard, hcov⟩ := Gadget.dir2 (hb G) X hno
      refine ⟨CI.image fun i => G.vertices.getD i 0, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 (hCI hi))]
        exact List.getElem_mem _
      · have hcov' : ∀ u v, (u, v) ∈ G.edges → u ∈ G.vertices → v ∈ G.vertices → u ≠ v →
            u ∈ CI.image (fun i => G.vertices.getD i 0) ∨
              v ∈ CI.image (fun i => G.vertices.getD i 0) := by
          intro u v he hu hv huv
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (mem_edgesE.2 ⟨he, hu, hv, huv⟩)
          have hg : (edgesE G).getD j (0, 0) = (u, v) := by
            rw [List.getD_eq_getElem _ _ hj, hjeq]
          have hback : ∀ w ∈ G.vertices, G.vertices.getD (G.vertices.idxOf w) 0 = w :=
            fun w hw => by
              rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hw), List.getElem_idxOf]
          rcases hcov j hj with h | h
          · left
            refine Finset.mem_image.2 ⟨_, h, ?_⟩
            rw [tl, hg]; exact hback u hu
          · right
            refine Finset.mem_image.2 ⟨_, h, ?_⟩
            rw [hd, hg]; exact hback v hv
        intro u hu v hv hadj
        rcases (Cslib.Complexity.Graph.toSimpleGraph_adj).1 hadj with ⟨hne, he | he⟩
        · exact hcov' u v he hu hv hne
        · exact (hcov' v u he hv hu (Ne.symm hne)).symm
      · have := Finset.card_image_le (s := CI) (f := fun i => G.vertices.getD i 0)
        omega
  · simp only [IsYes, hk, false_and, false_iff]
    rintro ⟨X, hXD, hno, hX⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at hX
    subst hX
    exact hno ((Gadget.satisfies_aa_iff _).2 ⟨0, 0, 0, by simp, by simp⟩)

end Red
