import Proof.Reduction

/-!
# Correctness of the reduction

A graph is 3-colorable exactly when its image under `Proof.reduce` is 2-orientable. This is the
case `k = 2` of the Gallai–Roy–Vitaver theorem used by the paper: an orientation coming from a
total order has longest paths of at most 2 edges exactly when the graph is 3-colorable.
-/

namespace Proof

open Cslib.Complexity

variable (G : Graph)

/-- The vertex of `G` named by a node of `reduce G`. -/
def name (i : Fin (reduce G).numNodes) : ℕ := G.distinctVertices[(i : ℕ)]'i.2

theorem name_mem (i : Fin (reduce G).numNodes) : name G i ∈ G.vertices :=
  Graph.mem_distinctVertices.1 (List.getElem_mem _)

theorem mem_reduce_edges {a b : ℕ} :
    (a, b) ∈ (reduce G).edges ↔ ∃ u v, (u, v) ∈ G.edges ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧
      u ≠ v ∧ G.distinctVertices.idxOf u = a ∧ G.distinctVertices.idxOf v = b := by
  simp only [reduce, List.mem_map, List.mem_filter, keepEdge, renameEdge, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨h, ⟨hu, hv⟩, hne⟩, ha, hb⟩
    exact ⟨u, v, h, hu, hv, hne, ha, hb⟩
  · rintro ⟨u, v, h, hu, hv, hne, ha, hb⟩
    exact ⟨u, v, ⟨h, ⟨hu, hv⟩, hne⟩, ha, hb⟩

theorem wellFormed_reduce : Problem.WellFormed (reduce G) := by
  rintro ⟨a, b⟩ he
  obtain ⟨u, v, -, hu, hv, hne, rfl, rfl⟩ := (mem_reduce_edges G).1 he
  have hu' := Graph.mem_distinctVertices.2 hu
  have hv' := Graph.mem_distinctVertices.2 hv
  exact ⟨List.idxOf_lt_length_iff.2 hu', List.idxOf_lt_length_iff.2 hv',
    fun h => hne ((List.idxOf_inj hu').1 h)⟩

theorem idxOf_name (i : Fin (reduce G).numNodes) :
    G.distinctVertices.idxOf (name G i) = i :=
  (Cslib.Complexity.Graph.nodup_distinctVertices G).idxOf_getElem _ _

theorem name_injective : Function.Injective (name G) := by
  intro i j h
  apply Fin.ext
  rw [← idxOf_name G i, ← idxOf_name G j, h]

theorem eq_name_of_idxOf {u : ℕ} (hu : u ∈ G.vertices) {i : Fin (reduce G).numNodes}
    (h : G.distinctVertices.idxOf u = i) : u = name G i := by
  rw [← idxOf_name G i] at h
  exact (List.idxOf_inj (Cslib.Complexity.Graph.mem_distinctVertices.2 hu)).1 h

theorem mem_edges_iff (i j : Fin (reduce G).numNodes) :
    ((i : ℕ), (j : ℕ)) ∈ (reduce G).edges ↔ (name G i, name G j) ∈ G.edges ∧
      name G i ≠ name G j := by
  rw [mem_reduce_edges]
  constructor
  · rintro ⟨u, v, h, hu, hv, hne, ha, hb⟩
    obtain rfl := eq_name_of_idxOf G hu ha
    obtain rfl := eq_name_of_idxOf G hv hb
    exact ⟨h, hne⟩
  · rintro ⟨h, hne⟩
    exact ⟨_, _, h, name_mem G i, name_mem G j, hne, idxOf_name G i, idxOf_name G j⟩

theorem adj_iff (i j : Fin (reduce G).numNodes) :
    Problem.Adj (reduce G) i j ↔ G.toSimpleGraph.Adj (name G i) (name G j) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, Problem.Adj, mem_edges_iff, mem_edges_iff]
  constructor
  · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨fun e => hne e.symm, Or.inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, fun e => hne e.symm⟩

/-- A 3-coloring gives a total order (by color, then by node) all of whose orientation paths
have at most 2 edges. -/
theorem isYes_of_coloring (c : ℕ → ℕ) (hc : ∀ v ∈ G.vertices, c v < 3)
    (hadj : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v) :
    Problem.IsYes (reduce G) := by
  set col : Fin (reduce G).numNodes → ℕ := fun i => c (name G i) with hcol
  refine ⟨wellFormed_reduce G,
    fun i j => col i < col j ∨ (col i = col j ∧ (i : ℕ) ≤ j), ?_, ?_⟩
  · refine { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }
    · intro a; right; exact ⟨rfl, le_rfl⟩
    · intro a b d h1 h2; omega
    · intro a b h1 h2; apply Fin.ext; omega
    · intro a b; omega
  · rintro p ⟨-, -, hp⟩
    have hlt : p.IsChain fun a b => col a < col b := by
      refine hp.imp fun a b ⟨hab, hle⟩ => ?_
      have hne := hadj _ (name_mem G a) _ (name_mem G b) ((adj_iff G a b).1 hab)
      simp only [hcol] at hle ⊢
      omega
    have hpw : (p.map col).Pairwise (· < ·) :=
      (List.isChain_map (R := (· < ·)) col).2 hlt |>.pairwise
    have hnd : (p.map col).Nodup := hpw.imp ne_of_lt
    have hsub : (p.map col).toFinset ⊆ Finset.range 3 := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact Finset.mem_range.2 (hc _ (name_mem G a))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
    omega

/-- A total order whose orientation has no path with 3 edges gives a 3-coloring: a node gets
color 2 if a path with 2 edges ends at it, otherwise 1 if an edge enters it, otherwise 0. -/
theorem coloring_of_isYes (h : Problem.IsYes (reduce G)) :
    ∃ c : ℕ → ℕ, (∀ v ∈ G.vertices, c v < 3) ∧
      ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨-, le, hlin, hpath⟩ := h
  set arc := Problem.OGArc (reduce G) le with harc
  have arc_ne : ∀ a b, arc a b → a ≠ b := by
    intro a b hab e
    subst e
    exact (Cslib.Complexity.Graph.toSimpleGraph_adj.1 ((adj_iff G a a).1 hab.1)).1 rfl
  have hnodup : ∀ p : List (Fin (reduce G).numNodes), p.IsChain arc → p.Nodup := by
    intro p hp
    let R : Fin (reduce G).numNodes → Fin (reduce G).numNodes → Prop := fun a b => le a b ∧ a ≠ b
    have : Trans R R R := ⟨fun {a b d} h1 h2 => ⟨IsTrans.trans _ _ _ h1.1 h2.1, fun had => by
      subst had
      exact h1.2 (Std.Antisymm.antisymm _ _ h1.1 h2.1)⟩⟩
    have hR : p.IsChain R := hp.imp fun a b hab => ⟨hab.2, arc_ne a b hab⟩
    exact hR.pairwise.imp fun h => h.2
  have no3 : ∀ a b d e, arc a b → arc b d → arc d e → False := by
    intro a b d e h1 h2 h3
    have hch : [a, b, d, e].IsChain arc :=
      List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2
        (List.IsChain.cons_cons h3 (List.IsChain.singleton _)))
    have := hpath [a, b, d, e] ⟨by simp, hnodup _ hch, hch⟩
    simp at this
  let col : Fin (reduce G).numNodes → ℕ := fun i =>
    if ∃ a b, arc a b ∧ arc b i then 2 else if ∃ a, arc a i then 1 else 0
  have col_lt : ∀ i, col i < 3 := by
    intro i
    simp only [col]
    split_ifs <;> omega
  have col_ne : ∀ i j, arc i j → col i ≠ col j := by
    intro i j hij
    by_cases h2 : ∃ a b, arc a b ∧ arc b i
    · obtain ⟨a, b, h1, h2⟩ := h2
      exact (no3 a b i j h1 h2 hij).elim
    · have hj1 : ∃ a, arc a j := ⟨i, hij⟩
      by_cases h1 : ∃ a, arc a i
      · have hj2 : ∃ a b, arc a b ∧ arc b j := by
          obtain ⟨a, ha⟩ := h1
          exact ⟨a, i, ha, hij⟩
        simp only [col, h2, h1, hj2, ite_true, ite_false]
        omega
      · simp only [col, h2, h1, hj1, ite_true, ite_false]
        split_ifs <;> omega
  have adj_ne : ∀ i j, Problem.Adj (reduce G) i j → col i ≠ col j := by
    intro i j hij
    rcases Std.Total.total (r := le) i j with hle | hle
    · exact col_ne i j ⟨hij, hle⟩
    · exact fun e => col_ne j i ⟨Or.symm hij, hle⟩ e.symm
  have hidx : ∀ v ∈ G.vertices, G.distinctVertices.idxOf v < (reduce G).numNodes :=
    fun v hv => List.idxOf_lt_length_iff.2 (Cslib.Complexity.Graph.mem_distinctVertices.2 hv)
  refine ⟨fun v => if hv : v ∈ G.vertices then col ⟨_, hidx v hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simp only [hv, dite_true]
    exact col_lt _
  · intro u hu v hv huv
    simp only [hu, hv, dite_true]
    apply adj_ne
    rw [adj_iff]
    rwa [← eq_name_of_idxOf G hu rfl, ← eq_name_of_idxOf G hv rfl]

theorem mem_iff (G : Graph) : G ∈ ThreeColoring ↔ reduce G ∈ {i | Problem.IsYes i} := by
  rw [mem_KColoring_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, hadj⟩
    exact isYes_of_coloring G c hc hadj
  · exact coloring_of_isYes G

end Proof
