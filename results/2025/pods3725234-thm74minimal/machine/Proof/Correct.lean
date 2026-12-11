import Proof.Setup

/-!
# Correctness of the reduction

With `k = 2c + 1`, the constructed instance has `S⁻` of size `c + 1` (the vectors of `negSets`) and
`S⁺` made of `c + 1` copies of every edge, all with the gate set. Writing `Z` for the support of a
vector `z`:

* if the gate is in `Z`, then `f(z) = 1` (`classifies_of_gate`);
* if `f(z) = 0`, then the graph has a vertex cover of `ℓ` vertices (`vc_of_not_classifies`);
* if the graph has such a cover, some `z` has `f(z) = 0` (`exists_not_classifies`).
-/

open Cslib.Complexity Problem

namespace Proof

variable (c : ℕ) (x : VertexCoverInstance)

/-- The classifier of the constructed instance. -/
abbrev F (z : List Bool) : Prop :=
  classifiesPositive (2 * c + 1) (posList c x).toFinset (negList c x).toFinset z

theorem card_inter_insert (Z s : Finset ℕ) {a : ℕ} (ha : a ∉ s) :
    (Z ∩ insert a s).card = (Z ∩ s).card + if a ∈ Z then 1 else 0 := by
  by_cases h : a ∈ Z
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (fun h' => ha
      (Finset.mem_inter.1 h').2), if_pos h]
  · rw [Finset.inter_insert_of_notMem h, if_neg h, add_zero]

theorem card_inter_pair (Z : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
    (Z ∩ {a, b}).card = (if a ∈ Z then 1 else 0) + if b ∈ Z then 1 else 0 := by
  rw [card_inter_insert Z {b} (by simpa using hab), Finset.inter_singleton]
  split_ifs <;> simp_all

theorem dist_eq {D : ℕ} {Z S : Finset ℕ} (hZ : Z ⊆ Finset.range D) (hS : S ⊆ Finset.range D) :
    hamming (ind D Z) (ind D S) + 2 * (Z ∩ S).card = Z.card + S.card := hamming_ind hZ hS

theorem card_inter_posSet_ge (Z : Finset ℕ) {E : Finset ℕ} (hE : E ∈ edgeSets x) (j : ℕ) :
    (Z ∩ E).card + (if gate x c ∈ Z then 1 else 0) ≤ (Z ∩ posSet x c E j).card := by
  have hgE : gate x c ∉ E := by
    intro h; have := Finset.mem_range.1 (mem_edgeSets_sub x hE h); unfold gate at this; omega
  rw [← card_inter_insert Z E hgE]
  exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert _ _))

/-- The `c + 1` copies of an edge are distinct. -/
theorem card_copies {E : Finset ℕ} (hE : E ∈ edgeSets x) :
    ((Finset.range (c + 1)).image fun j => ind (dim x c) (posSet x c E j)).card = c + 1 := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' h
  have hj := Finset.mem_range.1 hj
  have hj' := Finset.mem_range.1 hj'
  have := ind_injOn (posSet_sub x c hE hj) (posSet_sub x c hE hj') h
  have hmem : nP x + j ∈ posSet x c E j' := by rw [← this]; simp [posSet]
  simp only [posSet, gate, Finset.mem_insert] at hmem
  rcases hmem with h | h | h
  · omega
  · omega
  · have := Finset.mem_range.1 (mem_edgeSets_sub x hE h); omega

/-- If `f(z) = 0`, every negative example is strictly closer than some copy of every edge. -/
theorem exists_copy (hc : 1 ≤ c) {z : List Bool} (hnf : ¬ F c x z) {a : List Bool}
    (ha : a ∈ (negList c x).toFinset) {E : Finset ℕ} (hE : E ∈ edgeSets x) :
    ∃ j < c + 1, hamming z a < hamming z (ind (dim x c) (posSet x c E j)) := by
  by_contra hcon
  push Not at hcon
  apply hnf
  have hS : 2 * c + 1 ≤ ((posList c x).toFinset ∪ (negList c x).toFinset).card := by
    rw [Finset.card_union_of_disjoint (disjoint_pos_neg x c), card_neg x c hc]
    have hsub : ((Finset.range (c + 1)).image fun j => ind (dim x c) (posSet x c E j)) ⊆
        (posList c x).toFinset := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      exact (mem_pos x c).2 ⟨E, hE, j, Finset.mem_range.1 hj, rfl⟩
    have := Finset.card_le_card hsub
    rw [card_copies c x hE] at this
    omega
  refine classifiesPositive_of_le z (disjoint_pos_neg x c) (card_neg x c hc).le hS ha
    (Q := (Finset.range (c + 1)).image fun j => ind (dim x c) (posSet x c E j)) ?_
    (card_copies c x hE).ge ?_
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    exact (mem_pos x c).2 ⟨E, hE, j, Finset.mem_range.1 hj, rfl⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact hcon j (Finset.mem_range.1 hj)

theorem negSets_mem_empty : (∅ : Finset ℕ) ∈ negSets x c := by simp [negSets]

theorem negSets_mem_range : Finset.range (nP x) ∈ negSets x c := by simp [negSets]

/-- The two inequalities extracted from `f(z) = 0`. -/
theorem key (hc : 1 ≤ c) {Z : Finset ℕ} (hZ : Z ⊆ Finset.range (dim x c))
    (hnf : ¬ F c x (ind (dim x c) Z)) {E : Finset ℕ} (hE : E ∈ edgeSets x) :
    (Z ∩ E).card + (if gate x c ∈ Z then 1 else 0) ≤ 1 ∧
      nP x + 2 * (Z ∩ E).card + 2 * (if gate x c ∈ Z then 1 else 0) <
        4 + 2 * (Z ∩ Finset.range (nP x)).card := by
  have hA := (mem_neg x c).2 ⟨∅, negSets_mem_empty c x, rfl⟩
  have hB := (mem_neg x c).2 ⟨_, negSets_mem_range c x, rfl⟩
  obtain ⟨j, hj, h1⟩ := exists_copy c x hc hnf hA hE
  obtain ⟨j', hj', h2⟩ := exists_copy c x hc hnf hB hE
  have hP := posSet_sub x c hE hj
  have hP' := posSet_sub x c hE hj'
  have e1 := dist_eq hZ hP
  have e2 := dist_eq hZ hP'
  have e3 := dist_eq hZ (negSets_sub x c (negSets_mem_empty c x))
  have e4 := dist_eq hZ (negSets_sub x c (negSets_mem_range c x))
  have c1 := card_posSet x c hE j hj
  have c2 := card_posSet x c hE j' hj'
  have g1 := card_inter_posSet_ge c x Z hE j
  have g2 := card_inter_posSet_ge c x Z hE j'
  simp only [Finset.inter_empty, Finset.card_empty, Finset.card_range] at e3 e4
  constructor <;> omega

theorem tri_mem {i : ℕ} (hi : i < nV x + 2) :
    {nV x + 3 * i, nV x + 3 * i + 1} ∈ edgeSets x ∧
    {nV x + 3 * i + 1, nV x + 3 * i + 2} ∈ edgeSets x ∧
    {nV x + 3 * i, nV x + 3 * i + 2} ∈ edgeSets x := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (mem_edgeSets x).2 (Or.inr ⟨i, hi, by simp⟩)

/-- Triangles bound the number of triangle coordinates in a set. -/
theorem card_tri (Z : Finset ℕ) (n m : ℕ) :
    ∀ p, (∀ i < p, (Z ∩ {n + 3 * i, n + 3 * i + 1, n + 3 * i + 2}).card ≤ m) →
      (Z ∩ Finset.Ico n (n + 3 * p)).card ≤ m * p := by
  intro p
  induction p with
  | zero => intro _; simp
  | succ p ih =>
    intro h
    have hsplit : Finset.Ico n (n + 3 * (p + 1)) ⊆
        Finset.Ico n (n + 3 * p) ∪ {n + 3 * p, n + 3 * p + 1, n + 3 * p + 2} := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    calc (Z ∩ Finset.Ico n (n + 3 * (p + 1))).card
        ≤ (Z ∩ Finset.Ico n (n + 3 * p) ∪ Z ∩ {n + 3 * p, n + 3 * p + 1, n + 3 * p + 2}).card := by
          rw [← Finset.inter_union_distrib_left]
          exact Finset.card_le_card (Finset.inter_subset_inter_left hsplit)
      _ ≤ (Z ∩ Finset.Ico n (n + 3 * p)).card +
            (Z ∩ {n + 3 * p, n + 3 * p + 1, n + 3 * p + 2}).card := Finset.card_union_le _ _
      _ ≤ m * p + m := Nat.add_le_add (ih fun i hi => h i (by omega)) (h p (by omega))
      _ = m * (p + 1) := by ring

theorem card_triple (Z : Finset ℕ) (a : ℕ) :
    (Z ∩ {a, a + 1, a + 2}).card = (if a ∈ Z then 1 else 0) + (if a + 1 ∈ Z then 1 else 0) +
      (if a + 2 ∈ Z then 1 else 0) := by
  rw [card_inter_insert Z _ (by simp), card_inter_pair Z (by omega)]
  ring

/-- Splitting the vertex coordinates. -/
theorem card_split_range (Z : Finset ℕ) (n p N : ℕ) (h : n + 3 * p ≤ N) :
    (Z ∩ Finset.range N).card ≤
      (Z ∩ Finset.range n).card + (Z ∩ Finset.Ico n (n + 3 * p)).card + (N - (n + 3 * p)) := by
  have hsub : Z ∩ Finset.range N ⊆
      (Z ∩ Finset.range n ∪ Z ∩ Finset.Ico n (n + 3 * p)) ∪ Finset.Ico (n + 3 * p) N := by
    intro i hi
    simp only [Finset.mem_inter, Finset.mem_range] at hi
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
    obtain ⟨hZi, hN⟩ := hi
    by_cases h1 : i < n
    · exact Or.inl (Or.inl ⟨hZi, h1⟩)
    by_cases h2 : i < n + 3 * p
    · exact Or.inl (Or.inr ⟨hZi, by omega, h2⟩)
    · exact Or.inr ⟨by omega, hN⟩
  calc (Z ∩ Finset.range N).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Z ∩ Finset.range n ∪ Z ∩ Finset.Ico n (n + 3 * p)).card +
          (Finset.Ico (n + 3 * p) N).card := Finset.card_union_le _ _
    _ ≤ _ := by
        rw [Nat.card_Ico]
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- With the gate set, the classification is `1`. -/
theorem classifies_of_gate (hc : 1 ≤ c) (hg : guard x = true) {Z : Finset ℕ}
    (hZ : Z ⊆ Finset.range (dim x c)) (hgZ : gate x c ∈ Z) : F c x (ind (dim x c) Z) := by
  by_contra hnf
  have hk := (guard_iff x).1 hg
  have hnP := nP_val x hg
  have hzero : ∀ E ∈ edgeSets x, (Z ∩ E).card = 0 := by
    intro E hE
    have := (key c x hc hZ hnf hE).1
    rw [if_pos hgZ] at this
    omega
  have htri : ∀ i < nV x + 2,
      (Z ∩ {nV x + 3 * i, nV x + 3 * i + 1, nV x + 3 * i + 2}).card ≤ 0 := by
    intro i hi
    obtain ⟨h1, h2, -⟩ := tri_mem x hi
    have e1 := hzero _ h1
    have e2 := hzero _ h2
    rw [card_inter_pair Z (by omega)] at e1 e2
    rw [card_triple]
    split_ifs at e1 e2 ⊢ <;> omega
  have hT := card_tri Z (nV x) 0 (nV x + 2) htri
  have hsp := card_split_range Z (nV x) (nV x + 2) (nP x) (by omega)
  have hG : (Z ∩ Finset.range (nV x)).card ≤ nV x := by
    simpa using Finset.card_le_card (Finset.inter_subset_right (s₁ := Z) (s₂ := Finset.range (nV x)))
  obtain ⟨h1, -, -⟩ := tri_mem x (i := 0) (by omega)
  have := (key c x hc hZ hnf h1).2
  rw [if_pos hgZ] at this
  omega

/-- The vertices whose coordinate is not in `Z`. -/
def coverOf (Z : Finset ℕ) : Finset ℕ :=
  ((Finset.range (nV x)).filter (· ∉ Z)).image fun i => (V x).getD i 0

theorem card_coverOf_le (Z : Finset ℕ) :
    (coverOf x Z).card + (Z ∩ Finset.range (nV x)).card ≤ nV x := by
  unfold coverOf
  have h1 := Finset.card_image_le (s := (Finset.range (nV x)).filter (· ∉ Z))
    (f := fun i => (V x).getD i 0)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (nV x))
    (fun i => i ∉ Z)
  have h3 : (Finset.range (nV x)).filter (fun i => ¬ (i ∉ Z)) = Z ∩ Finset.range (nV x) := by
    ext i; simp [and_comm]
  rw [h3, Finset.card_range] at h2
  omega

/-- If `f(z) = 0`, the graph has a vertex cover of `ℓ` vertices. -/
theorem vc_of_not_classifies (hc : 1 ≤ c) (hg : guard x = true) {Z : Finset ℕ}
    (hZ : Z ⊆ Finset.range (dim x c)) (hnf : ¬ F c x (ind (dim x c) Z)) :
    x ∈ VertexCover := by
  have hk := (guard_iff x).1 hg
  have hnP := nP_val x hg
  have hgZ : gate x c ∉ Z := fun h => hnf (classifies_of_gate c x hc hg hZ h)
  have hle : ∀ E ∈ edgeSets x, (Z ∩ E).card ≤ 1 := by
    intro E hE
    have := (key c x hc hZ hnf hE).1
    rw [if_neg hgZ] at this
    omega
  have hineq : ∀ E ∈ edgeSets x, nP x + 2 * (Z ∩ E).card <
      4 + 2 * (Z ∩ Finset.range (nP x)).card := by
    intro E hE
    have := (key c x hc hZ hnf hE).2
    rw [if_neg hgZ] at this
    omega
  have htri : ∀ i < nV x + 2,
      (Z ∩ {nV x + 3 * i, nV x + 3 * i + 1, nV x + 3 * i + 2}).card ≤ 1 := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := tri_mem x hi
    have e1 := hle _ h1
    have e2 := hle _ h2
    have e3 := hle _ h3
    rw [card_inter_pair Z (by omega)] at e1 e2 e3
    rw [card_triple]
    split_ifs at e1 e2 e3 ⊢ <;> omega
  have hsp := card_split_range Z (nV x) (nV x + 2) (nP x) (by omega)
  have hcov := card_coverOf_le x Z
  -- the main counting inequality
  have hcount : nP x ≤ 1 + 2 * (Z ∩ Finset.range (nP x)).card ∧
      (Z ∩ Finset.Ico (nV x) (nV x + 3 * (nV x + 2))).card ≤ nV x + 2 := by
    by_cases hone : ∃ E ∈ edgeSets x, (Z ∩ E).card = 1
    · obtain ⟨E, hE, h1⟩ := hone
      have := hineq E hE
      exact ⟨by omega, by simpa using card_tri Z (nV x) 1 (nV x + 2) htri⟩
    · push Not at hone
      have hzero : ∀ i < nV x + 2,
          (Z ∩ {nV x + 3 * i, nV x + 3 * i + 1, nV x + 3 * i + 2}).card ≤ 0 := by
        intro i hi
        obtain ⟨h1, h2, -⟩ := tri_mem x hi
        have e1 := hle _ h1
        have e2 := hle _ h2
        have f1 := hone _ h1
        have f2 := hone _ h2
        rw [card_inter_pair Z (by omega)] at e1 e2 f1 f2
        rw [card_triple]
        split_ifs at e1 e2 f1 f2 ⊢ <;> omega
      have hT := card_tri Z (nV x) 0 (nV x + 2) hzero
      obtain ⟨h1, -, -⟩ := tri_mem x (i := 0) (by omega)
      have := hineq _ h1
      have hG : (Z ∩ Finset.range (nV x)).card ≤ nV x := by
        simpa using Finset.card_le_card
          (Finset.inter_subset_right (s₁ := Z) (s₂ := Finset.range (nV x)))
      omega
  obtain ⟨hc1, hc2⟩ := hcount
  rw [mem_VertexCover_iff_exists_card_le]
  refine ⟨by rw [← Cslib.Complexity.Graph.length_distinctVertices]; exact hk, coverOf x Z, ?_, ?_, by omega⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact Cslib.Complexity.Graph.mem_distinctVertices.1 (getD_mem x (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
  · intro u hu v hv hadj
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
    obtain ⟨huv, he⟩ := hadj
    have hu' : u ∈ V x := Cslib.Complexity.Graph.mem_distinctVertices.2 hu
    have hv' : v ∈ V x := Cslib.Complexity.Graph.mem_distinctVertices.2 hv
    have hE : ({idx x u, idx x v} : Finset ℕ) ∈ edgeSets x := by
      rcases he with he | he
      · exact (mem_edgeSets x).2 (Or.inl ⟨u, v, he, hu', hv', huv, rfl⟩)
      · rw [Finset.pair_comm]
        exact (mem_edgeSets x).2 (Or.inl ⟨v, u, he, hv', hu', Ne.symm huv, rfl⟩)
    have h1 := hle _ hE
    rw [card_inter_pair Z (fun h => huv (idx_inj x hu' hv' h))] at h1
    have hmem : ∀ w ∈ V x, idx x w ∉ Z → w ∈ coverOf x Z := by
      intro w hw hwZ
      refine Finset.mem_image.2 ⟨idx x w, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (idx_lt x hw), hwZ⟩, getD_idx x hw⟩
    by_cases h : idx x u ∈ Z
    · right; refine hmem v hv' fun h' => ?_
      rw [if_pos h, if_pos h'] at h1; omega
    · left; exact hmem u hu' h

/-- The support of the witness built from a vertex cover. -/
def witness (S : Finset ℕ) : Finset ℕ :=
  ((Finset.range (nV x)).filter fun i => (V x).getD i 0 ∉ S) ∪
    ((Finset.range (nV x + 2)).image fun i => nV x + 3 * i) ∪
      Finset.Ico (nV x + 3 * (nV x + 2)) (nP x)

theorem mem_witness (S : Finset ℕ) {i : ℕ} : i ∈ witness x S ↔
    (i < nV x ∧ (V x).getD i 0 ∉ S) ∨ (∃ a < nV x + 2, nV x + 3 * a = i) ∨
      (nV x + 3 * (nV x + 2) ≤ i ∧ i < nP x) := by
  simp [witness]

/-- From a vertex cover, a vector classified `0`. -/
theorem exists_not_classifies (hc : 1 ≤ c) (hg : guard x = true) (hvc : x ∈ VertexCover) :
    ∃ Z ⊆ Finset.range (dim x c), ¬ F c x (ind (dim x c) Z) := by
  have hk := (guard_iff x).1 hg
  have hnP := nP_val x hg
  obtain ⟨-, S, hSV, hS, hScard⟩ := mem_VertexCover_iff_exists_card_le.1 hvc
  set Z := witness x S with hZdef
  have hZP : Z ⊆ Finset.range (nP x) := by
    intro i hi
    rw [mem_witness] at hi
    simp only [Finset.mem_range]
    rcases hi with h | ⟨a, ha, rfl⟩ | h <;> omega
  have hZ : Z ⊆ Finset.range (dim x c) := fun i hi => by
    have := Finset.mem_range.1 (hZP hi); simp only [Finset.mem_range, dim]; omega
  refine ⟨Z, hZ, ?_⟩
  -- every edge has at most one coordinate in `Z`
  have hle : ∀ E ∈ edgeSets x, (Z ∩ E).card ≤ 1 := by
    intro E hE
    rcases (mem_edgeSets x).1 hE with ⟨u, v, he, hu, hv, huv, rfl⟩ | ⟨i, hi, rfl | rfl | rfl⟩
    · rw [card_inter_pair Z (fun h => huv (idx_inj x hu hv h))]
      have hadj : x.graph.toSimpleGraph.Adj u v :=
        Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨huv, Or.inl he⟩
      have hcov := hS u (Cslib.Complexity.Graph.mem_distinctVertices.1 hu) v (Cslib.Complexity.Graph.mem_distinctVertices.1 hv) hadj
      have key : ∀ w ∈ V x, w ∈ S → idx x w ∉ Z := by
        intro w hw hwS h
        rw [mem_witness] at h
        have := idx_lt x hw
        rcases h with ⟨_, h⟩ | ⟨a, _, ha⟩ | h
        · rw [getD_idx x hw] at h; exact h hwS
        · omega
        · omega
      rcases hcov with h | h
      · rw [if_neg (key u hu h)]; split_ifs <;> omega
      · rw [if_neg (key v hv h)]; split_ifs <;> omega
    all_goals
      rw [card_inter_pair Z (by omega)]
      simp only [hZdef, mem_witness]
      split_ifs <;> omega
  -- the size of `Z`
  have hcard : nP x ≤ 2 * Z.card := by
    have hdisj1 : Disjoint ((Finset.range (nV x)).filter fun i => (V x).getD i 0 ∉ S)
        ((Finset.range (nV x + 2)).image fun i => nV x + 3 * i) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi'
      omega
    have hdisj2 : Disjoint (((Finset.range (nV x)).filter fun i => (V x).getD i 0 ∉ S) ∪
        ((Finset.range (nV x + 2)).image fun i => nV x + 3 * i))
        (Finset.Ico (nV x + 3 * (nV x + 2)) (nP x)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi
      simp only [Finset.mem_Ico] at hi'
      rcases hi with h | ⟨a, ha, rfl⟩ <;> omega
    have himg : ((Finset.range (nV x + 2)).image fun i => nV x + 3 * i).card = nV x + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by have : nV x + 3 * a = nV x + 3 * b := h; omega),
        Finset.card_range]
    have hfilt : nV x ≤ ((Finset.range (nV x)).filter fun i => (V x).getD i 0 ∉ S).card +
        S.card := by
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (nV x))
        (fun i => (V x).getD i 0 ∉ S)
      have h3 : ((Finset.range (nV x)).filter fun i => ¬ ((V x).getD i 0 ∉ S)).card ≤ S.card := by
        apply Finset.card_le_card_of_injOn (fun i => (V x).getD i 0)
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_range, not_not, Set.mem_setOf_eq] at hi
          exact hi.2
        · intro i hi j hj h
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
          rw [← idx_getD x hi.1, ← idx_getD x hj.1]
          simp only at h
          rw [h]
      rw [Finset.card_range] at h2
      omega
    rw [hZdef, witness, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, himg, Nat.card_Ico]
    omega
  -- conclude with the strict comparison
  refine not_classifiesPositive_of_lt _ (disjoint_pos_neg x c) (card_neg x c hc).ge ?_
  intro a ha p hp
  obtain ⟨Sa, hSa, rfl⟩ := (mem_neg x c).1 ha
  obtain ⟨E, hE, j, hj, rfl⟩ := (mem_pos x c).1 hp
  have hP := posSet_sub x c hE hj
  have e1 := dist_eq hZ hP
  have e2 := dist_eq hZ (negSets_sub x c hSa)
  have c1 := card_posSet x c hE j hj
  have hZE : Z ∩ posSet x c E j = Z ∩ E := by
    ext i
    simp only [Finset.mem_inter, posSet, gate, Finset.mem_insert]
    constructor
    · rintro ⟨hi, (rfl | rfl | h)⟩
      · have := Finset.mem_range.1 (hZP hi); omega
      · have := Finset.mem_range.1 (hZP hi); omega
      · exact ⟨hi, h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, Or.inr (Or.inr h)⟩
  have h1 := hle E hE
  rw [hZE] at e1
  simp only [negSets, List.mem_cons, List.mem_map, List.mem_range] at hSa
  rcases hSa with rfl | rfl | ⟨h, hh, rfl⟩
  · simp only [Finset.inter_empty, Finset.card_empty] at e2
    omega
  · rw [Finset.inter_eq_left.2 hZP, Finset.card_range] at e2
    omega
  · have hZi : Z ∩ insert (nP x + (h + 1)) (Finset.range (nP x)) = Z := by
      rw [Finset.inter_eq_left]; exact hZP.trans (Finset.subset_insert _ _)
    rw [hZi, Finset.card_insert_of_notMem (by simp), Finset.card_range] at e2
    omega

end Proof
