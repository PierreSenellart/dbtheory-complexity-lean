import Proof.Reduction
import Proof.Gadget
import Proof.Sorted

/-!
# Correctness of the reduction

The database `(facts G).toFinset` is the gadget database `gdb n (src G) (tgt G) m` of
`Proof.Gadget`, where `n` is the number of distinct vertices, `m` the number of edges between
distinct declared vertices, and `src G j`, `tgt G j` the positions of the endpoints of edge `j`.
-/

open Problem Cslib.Complexity Turing.MultiTapeTM

namespace Proof

/-- Position of the source of edge number `j`. -/
def src (G : Graph) (j : ℕ) : ℕ := G.distinctVertices.idxOf ((vEdges G).getD j (0, 0)).1
/-- Position of the target of edge number `j`. -/
def tgt (G : Graph) (j : ℕ) : ℕ := G.distinctVertices.idxOf ((vEdges G).getD j (0, 0)).2

theorem mem_vEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ vEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [vEdges, and_assoc]

section
variable {G : Graph} {j : ℕ} (hj : j < (vEdges G).length)
include hj

theorem src_eq : src G j = G.distinctVertices.idxOf ((vEdges G)[j]).1 := by
  rw [src, List.getD_eq_getElem _ _ hj]

theorem tgt_eq : tgt G j = G.distinctVertices.idxOf ((vEdges G)[j]).2 := by
  rw [tgt, List.getD_eq_getElem _ _ hj]

theorem src_lt : src G j < G.distinctVertices.length := by
  rw [src_eq hj, List.idxOf_lt_length_iff, Graph.mem_distinctVertices]
  exact (mem_vEdges.1 (List.getElem_mem hj)).2.1

theorem tgt_lt : tgt G j < G.distinctVertices.length := by
  rw [tgt_eq hj, List.idxOf_lt_length_iff, Graph.mem_distinctVertices]
  exact (mem_vEdges.1 (List.getElem_mem hj)).2.2.1

theorem getElem_src : G.distinctVertices[src G j]'(src_lt hj) = ((vEdges G)[j]).1 := by
  simp only [src_eq hj]
  exact List.getElem_idxOf _

theorem getElem_tgt : G.distinctVertices[tgt G j]'(tgt_lt hj) = ((vEdges G)[j]).2 := by
  simp only [tgt_eq hj]
  exact List.getElem_idxOf _

end

theorem src_eq_of_getElem {G : Graph} {i j : ℕ} (hi : i < G.distinctVertices.length)
    (hj : j < (vEdges G).length) (h : ((vEdges G)[j]).1 = G.distinctVertices[i]) :
    src G j = i := by
  rw [src_eq hj, h]
  exact List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices G) i hi

theorem tgt_eq_of_getElem {G : Graph} {i j : ℕ} (hi : i < G.distinctVertices.length)
    (hj : j < (vEdges G).length) (h : ((vEdges G)[j]).2 = G.distinctVertices[i]) :
    tgt G j = i := by
  rw [tgt_eq hj, h]
  exact List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices G) i hi

theorem mem_zipIdx' {α : Type} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

theorem edgeBlock_eq (n j : ℕ) : edgeBlock (2 * n + 5 * j) = [fQ n j, fR n j, fS n j, fT n j] :=
  rfl

theorem mem_edgeFacts {n : ℕ} {E : List (ℕ × ℕ)} {x : Fact} :
    x ∈ edgeFacts n E ↔ ∃ j < E.length, x = fQ n j ∨ x = fR n j ∨ x = fS n j ∨ x = fT n j := by
  simp only [edgeFacts, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, j⟩, hmem, hx⟩
    obtain ⟨hj, -⟩ := mem_zipIdx'.1 hmem
    refine ⟨j, hj, ?_⟩
    simpa [edgeBlock_eq] using hx
  · rintro ⟨j, hj, hx⟩
    refine ⟨(E[j], j), mem_zipIdx'.2 ⟨hj, rfl⟩, ?_⟩
    simpa [edgeBlock_eq] using hx

theorem mem_bFact {n i j w : ℕ} {e : ℕ × ℕ} {x : Fact} :
    x ∈ bFact n i j w e ↔ (e.1 = w ∧ x = ((2 * i + 1 : ℕ), .b, (2 * n + 5 * j : ℕ))) ∨
      (e.1 ≠ w ∧ e.2 = w ∧ x = ((2 * i + 1 : ℕ), .b, (2 * n + 5 * j + 3 : ℕ))) := by
  unfold bFact
  by_cases h1 : e.1 = w <;> by_cases h2 : e.2 = w <;> simp [h1, h2]

theorem mem_vertexFacts {G : Graph} {x : Fact} :
    x ∈ vertexFacts G.distinctVertices (vEdges G) ↔
      (∃ i < G.distinctVertices.length, x = fA i) ∨
      (∃ j < (vEdges G).length, x = fP G.distinctVertices.length (src G) j ∨
        x = fU G.distinctVertices.length (tgt G) j) := by
  simp only [vertexFacts, List.mem_flatMap, List.mem_cons]
  constructor
  · rintro ⟨⟨w, i⟩, hmem, hx | ⟨⟨e, j⟩, hmem', hx⟩⟩
    · obtain ⟨hi, -⟩ := mem_zipIdx'.1 hmem
      exact Or.inl ⟨i, hi, hx⟩
    · obtain ⟨hi, rfl⟩ := mem_zipIdx'.1 hmem
      obtain ⟨hj, rfl⟩ := mem_zipIdx'.1 hmem'
      refine Or.inr ⟨j, hj, ?_⟩
      rcases mem_bFact.1 hx with ⟨h, rfl⟩ | ⟨-, h, rfl⟩
      · left
        simp [fP, src_eq_of_getElem hi hj h]
      · right
        simp [fU, tgt_eq_of_getElem hi hj h]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl | rfl⟩)
    · exact ⟨(_, i), mem_zipIdx'.2 ⟨hi, rfl⟩, Or.inl rfl⟩
    · refine ⟨(_, src G j), mem_zipIdx'.2 ⟨src_lt hj, rfl⟩, Or.inr ⟨(_, j),
        mem_zipIdx'.2 ⟨hj, rfl⟩, mem_bFact.2 (Or.inl ⟨(getElem_src hj).symm, rfl⟩)⟩⟩
    · refine ⟨(_, tgt G j), mem_zipIdx'.2 ⟨tgt_lt hj, rfl⟩, Or.inr ⟨(_, j),
        mem_zipIdx'.2 ⟨hj, rfl⟩, mem_bFact.2 (Or.inr ⟨?_, (getElem_tgt hj).symm, rfl⟩)⟩⟩
      rw [getElem_tgt hj]
      exact (mem_vEdges.1 (List.getElem_mem hj)).2.2.2

theorem facts_toFinset (G : Graph) :
    (facts G).toFinset =
      gdb G.distinctVertices.length (src G) (tgt G) (vEdges G).length := by
  ext x
  simp only [List.mem_toFinset, facts, List.mem_append, mem_vertexFacts, mem_edgeFacts, gdb,
    gadget, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, h | h⟩) | ⟨j, hj, h⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hj, by simp [h]⟩
    · exact Or.inr ⟨j, hj, by simp [h]⟩
    · exact Or.inr ⟨j, hj, by rcases h with h | h | h | h <;> simp [h]⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, h | h | h | h | h | h⟩)
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inl h⟩)
    · exact Or.inr ⟨j, hj, Or.inl h⟩
    · exact Or.inr ⟨j, hj, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inr h))⟩
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr h⟩)

/-! ### The facts are listed in canonical order -/

/-- Strict order of sort keys. -/
def KLt (a b : Fact) : Prop := Spec.factKey a < Spec.factKey b

theorem pairwise_zipIdx_of {α : Type} {l : List α} {R : α × ℕ → α × ℕ → Prop}
    (h : ∀ a b, a.2 < b.2 → R a b) : l.zipIdx.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  apply h
  simpa [List.getElem_zipIdx] using hij

theorem mem_bFact_bounds {n i j w : ℕ} {e : ℕ × ℕ} {x : Fact} (hx : x ∈ bFact n i j w e) :
    @Eq ℕ x.1 (2 * i + 1) ∧ x.2.1 = .b ∧
      @LE.le ℕ _ (2 * n + 5 * j) x.2.2 ∧ @LE.le ℕ _ x.2.2 (2 * n + 5 * j + 3) := by
  rcases mem_bFact.1 hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> dsimp only [Node] <;>
    exact ⟨rfl, rfl, by omega, by omega⟩

theorem mem_vertexBlock_bounds {n i w : ℕ} {E : List (ℕ × ℕ)} {x : Fact}
    (hx : x ∈ ((2 * i : ℕ), Letter.a, (2 * i + 1 : ℕ)) ::
      E.zipIdx.flatMap (fun q => bFact n i q.2 w q.1)) :
    @LE.le ℕ _ (2 * i) x.1 ∧ @LE.le ℕ _ x.1 (2 * i + 1) := by
  rcases List.mem_cons.1 hx with rfl | hx
  · dsimp only [Node]; omega
  · obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hx
    have := (mem_bFact_bounds hq).1
    dsimp only [Node] at *
    omega

theorem vertexFacts_sorted (V : List ℕ) (E : List (ℕ × ℕ)) :
    (vertexFacts V E).Pairwise KLt := by
  unfold vertexFacts
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, pairwise_zipIdx_of fun p1 p2 hlt x hx y hy => ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hy
      apply Proof.key_lt_of_tail_lt
      have := (mem_bFact_bounds hq).1
      dsimp only [Node] at *
      omega
    · rw [List.pairwise_flatMap]
      refine ⟨fun q _ => ?_, pairwise_zipIdx_of fun q1 q2 hlt x hx y hy => ?_⟩
      · unfold bFact
        split_ifs <;> simp
      · have hx := mem_bFact_bounds hx
        have hy := mem_bFact_bounds hy
        dsimp only [Node] at hx hy
        exact Proof.key_lt_of_head_lt (by omega) (by rw [hx.2.1, hy.2.1]) (by omega)
  · have hx := mem_vertexBlock_bounds hx
    have hy := mem_vertexBlock_bounds hy
    dsimp only [Node] at hx hy
    exact Proof.key_lt_of_tail_lt (by omega)

theorem edgeFacts_sorted (n : ℕ) (E : List (ℕ × ℕ)) : (edgeFacts n E).Pairwise KLt := by
  unfold edgeFacts
  rw [List.pairwise_flatMap]
  refine ⟨fun q _ => ?_, pairwise_zipIdx_of fun q1 q2 hlt x hx y hy => ?_⟩
  · refine List.Pairwise.imp (R := fun a c => @LT.lt ℕ _ a.1 c.1)
      (fun h => Proof.key_lt_of_tail_lt h) ?_
    simp only [edgeBlock, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    omega
  · simp only [edgeBlock, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    apply Proof.key_lt_of_tail_lt
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      dsimp only [Node] <;> omega

theorem facts_sorted (G : Graph) : (facts G).Pairwise KLt := by
  unfold facts
  rw [List.pairwise_append]
  refine ⟨vertexFacts_sorted _ _, edgeFacts_sorted _ _, fun x hx y hy => ?_⟩
  apply Proof.key_lt_of_tail_lt
  have hy := mem_edgeFacts.1 hy
  obtain ⟨j, hj, hy⟩ := hy
  rcases mem_vertexFacts.1 hx with ⟨i, hi, rfl⟩ | ⟨j', hj', rfl | rfl⟩
  · rcases hy with rfl | rfl | rfl | rfl <;> simp only [fA, fQ, fR, fS, fT, Node] <;> omega
  · have := src_lt hj'
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [fP, fQ, fR, fS, fT, Node] <;> omega
  · have := tgt_lt hj'
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [fU, fQ, fR, fS, fT, Node] <;> omega

theorem out_sorted (x : VertexCoverInstance) : (out x).1.Pairwise KLt := by
  unfold out
  split_ifs
  · exact facts_sorted _
  · simp only [noFacts, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact Proof.key_lt_of_tail_lt (by decide)

theorem reduce_polyTime : ComputableInPolyTime reduce encVertexCoverInstance Spec.enc :=
  ComputableInPolyTime.of_enc_eq out_polyTime fun x => by
    rw [Spec.enc_apply, Spec.encFields, encPair_apply, encPair_apply, Spec.encDatabase_apply,
      reduce, sortedFacts_toFinset (out_sorted x)]

/-! ### Vertex covers as sets of positions -/

theorem vc_iff (G : Graph) (k : ℕ) (hk : k ≤ G.distinctVertices.length) :
    (⟨G, k⟩ : VertexCoverInstance) ∈ VertexCover ↔
      ∃ C ⊆ Finset.range G.distinctVertices.length,
        (∀ j < (vEdges G).length, src G j ∈ C ∨ tgt G j ∈ C) ∧ C.card ≤ k := by
  rw [mem_VertexCover_iff_exists_card_le_mk, ← Graph.length_distinctVertices]
  simp only [hk, true_and]
  constructor
  · rintro ⟨S, hSV, hS, hcard⟩
    refine ⟨S.image (G.distinctVertices.idxOf ·), ?_, ?_, Finset.card_image_le.trans hcard⟩
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2
        (List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 (hSV v hv)))
    · intro j hj
      have he := mem_vEdges.1 (List.getElem_mem hj)
      have hadj : G.toSimpleGraph.Adj ((vEdges G)[j]).1 ((vEdges G)[j]).2 :=
        Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨he.2.2.2, Or.inl he.1⟩
      rcases hS _ he.2.1 _ he.2.2.1 hadj with h | h
      · left
        rw [src_eq hj]
        exact Finset.mem_image_of_mem _ h
      · right
        rw [tgt_eq hj]
        exact Finset.mem_image_of_mem _ h
  · rintro ⟨C, hCn, hC, hcard⟩
    refine ⟨C.image (fun i => G.distinctVertices.getD i 0), ?_, ?_,
      Finset.card_image_le.trans hcard⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hi' := Finset.mem_range.1 (hCn hi)
      rw [List.getD_eq_getElem _ _ hi']
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hi')
    · have key : ∀ u v, u ∈ G.vertices → v ∈ G.vertices → u ≠ v → (u, v) ∈ G.edges →
          u ∈ C.image (fun i => G.distinctVertices.getD i 0) ∨
            v ∈ C.image (fun i => G.distinctVertices.getD i 0) := by
        intro u v hu hv hne he
        have hmem : (u, v) ∈ vEdges G := mem_vEdges.2 ⟨he, hu, hv, hne⟩
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hmem
        have hs := getElem_src hj
        have ht := getElem_tgt hj
        rw [hje] at hs ht
        rcases hC j hj with h | h
        · left
          exact Finset.mem_image.2 ⟨_, h, by rw [List.getD_eq_getElem _ _ (src_lt hj)]; exact hs⟩
        · right
          exact Finset.mem_image.2 ⟨_, h, by rw [List.getD_eq_getElem _ _ (tgt_lt hj)]; exact ht⟩
      intro u hu v hv huv
      obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
      · exact key u v hu hv hne he
      · exact (key v u hv hu (Ne.symm hne) he).symm

/-! ### Correctness -/

theorem noFacts_not_yes : ¬ IsYes ⟨noFacts.toFinset, 0⟩ := by
  intro h
  obtain ⟨D', -, hsat, hc⟩ := (resSet_le_iff _ 0).1 h
  rw [Nat.le_zero, Finset.card_eq_zero] at hc
  subst hc
  apply hsat
  rw [satisfies_iff]
  refine ⟨((0 : ℕ), .a, (1 : ℕ)), by simp [noFacts], ((1 : ℕ), .b, (2 : ℕ)), by simp [noFacts], ?_⟩
  simp [IsMatch, Fact.head, Fact.tail, Fact.label, L]

theorem reduce_correct (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ reduce x ∈ {i | IsYes i} := by
  obtain ⟨G, k⟩ := x
  simp only [Set.mem_ofPred_eq, reduce, out]
  by_cases hk : k ≤ G.distinctVertices.length
  · simp only [hk, decide_true, ↓reduceIte]
    rw [IsYes, facts_toFinset, resSet_gdb_le_iff (fun j hj => ⟨src_lt hj, tgt_lt hj⟩),
      vc_iff G k hk]
    simp only [Nat.add_le_add_iff_right]
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false ?_ noFacts_not_yes
    rw [mem_VertexCover_iff_exists_card_le_mk, ← Graph.length_distinctVertices]
    exact fun h => hk h.1

end Proof
