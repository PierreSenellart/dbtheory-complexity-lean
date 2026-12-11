import Proof.Vectors
import Proof.Knn

/-!
# Basic facts about the constructed instance
-/

open Cslib.Complexity Problem

namespace Proof

variable (x : VertexCoverInstance)

theorem lam_eq : lam x = min (nV x) x.k := by
  simp only [lam, Turing.MultiTapeTM.encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]

theorem guard_iff : guard x = true ↔ x.k ≤ nV x := by
  simp only [guard, decide_eq_true_eq, lam_eq]
  constructor
  · intro h; rw [← h]; exact min_le_left _ _
  · intro h; exact min_eq_right h

theorem nP_val (hg : guard x = true) : nP x = nV x + 3 * (nV x + 2) + (2 * x.k + 2) := by
  have h := (guard_iff x).1 hg
  have : lam x = x.k := by rw [lam_eq]; exact min_eq_right h
  unfold nP nT nI; rw [this]

theorem mem_triPairs {e : ℕ × ℕ} : e ∈ triPairs x ↔ ∃ i < nV x + 2,
    e = (nV x + 3 * i, nV x + 3 * i + 1) ∨ e = (nV x + 3 * i + 1, nV x + 3 * i + 2) ∨
      e = (nV x + 3 * i, nV x + 3 * i + 2) := by
  simp [triPairs]

theorem mem_edgeSets {E : Finset ℕ} : E ∈ edgeSets x ↔
    (∃ u v, (u, v) ∈ x.graph.edges ∧ u ∈ V x ∧ v ∈ V x ∧ u ≠ v ∧ E = {idx x u, idx x v}) ∨
    (∃ i < nV x + 2, E = {nV x + 3 * i, nV x + 3 * i + 1} ∨
      E = {nV x + 3 * i + 1, nV x + 3 * i + 2} ∨ E = {nV x + 3 * i, nV x + 3 * i + 2}) := by
  unfold edgeSets gEdges
  simp only [List.mem_append, List.mem_map, List.mem_filter, mem_goodEdge, mem_triPairs]
  constructor
  · rintro (⟨⟨u, v⟩, ⟨he, hu, hv, huv⟩, rfl⟩ | ⟨e, ⟨i, hi, he⟩, rfl⟩)
    · exact Or.inl ⟨u, v, he, hu, hv, huv, rfl⟩
    · right; refine ⟨i, hi, ?_⟩
      rcases he with rfl | rfl | rfl <;> simp
  · rintro (⟨u, v, he, hu, hv, huv, rfl⟩ | ⟨i, hi, h | h | h⟩)
    · exact Or.inl ⟨(u, v), ⟨he, hu, hv, huv⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨i, hi, Or.inl rfl⟩, h.symm⟩
    · exact Or.inr ⟨_, ⟨i, hi, Or.inr (Or.inl rfl)⟩, h.symm⟩
    · exact Or.inr ⟨_, ⟨i, hi, Or.inr (Or.inr rfl)⟩, h.symm⟩

theorem idx_inj {u v : ℕ} (hu : u ∈ V x) (hv : v ∈ V x) (h : idx x u = idx x v) : u = v := by
  have h1 := List.getElem_idxOf (idx_lt x hu)
  have h2 := List.getElem_idxOf (idx_lt x hv)
  unfold idx at h
  simp only [h] at h1
  exact h1.symm.trans h2

theorem card_edgeSets {E : Finset ℕ} (hE : E ∈ edgeSets x) : E.card = 2 := by
  rcases (mem_edgeSets x).1 hE with ⟨u, v, -, hu, hv, huv, rfl⟩ | ⟨i, -, rfl | rfl | rfl⟩
  · exact Finset.card_pair fun h => huv (idx_inj x hu hv h)
  all_goals exact Finset.card_pair (by omega)

theorem getD_idx {v : ℕ} (hv : v ∈ V x) : (V x).getD (idx x v) 0 = v := by
  rw [List.getD_eq_getElem _ _ (idx_lt x hv)]
  exact List.getElem_idxOf (idx_lt x hv)

theorem idx_getD {i : ℕ} (hi : i < nV x) : idx x ((V x).getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.Nodup.idxOf_getElem x.graph.nodup_distinctVertices i hi

theorem getD_mem {i : ℕ} (hi : i < nV x) : (V x).getD i 0 ∈ V x := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

variable (c : ℕ)

theorem posSet_sub {E : Finset ℕ} (hE : E ∈ edgeSets x) {j : ℕ} (hj : j < c + 1) :
    posSet x c E j ⊆ Finset.range (dim x c) := by
  have hE' := mem_edgeSets_sub x hE
  intro i hi
  simp only [posSet, gate, Finset.mem_insert] at hi
  simp only [Finset.mem_range, dim]
  rcases hi with rfl | rfl | hi
  · omega
  · omega
  · have := Finset.mem_range.1 (hE' hi); omega

theorem card_posSet {E : Finset ℕ} (hE : E ∈ edgeSets x) (j : ℕ) (hj : j < c + 1) :
    (posSet x c E j).card = 4 := by
  have hE' := mem_edgeSets_sub x hE
  have hc := card_edgeSets x hE
  unfold posSet gate
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hc]
  · intro h; have := Finset.mem_range.1 (hE' h); omega
  · simp only [Finset.mem_insert, not_or]
    refine ⟨by omega, fun h => ?_⟩
    have := Finset.mem_range.1 (hE' h); omega

theorem mem_pos {v : List Bool} : v ∈ (posList c x).toFinset ↔
    ∃ E ∈ edgeSets x, ∃ j < c + 1, v = ind (dim x c) (posSet x c E j) := by
  rw [List.mem_toFinset, posList_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨E, hE, j, hj, rfl⟩; exact ⟨E, hE, j, hj, rfl⟩
  · rintro ⟨E, hE, j, hj, rfl⟩; exact ⟨E, hE, j, hj, rfl⟩

/-- The coordinate sets of the negative examples. -/
def negSets : List (Finset ℕ) :=
  ∅ :: Finset.range (nP x) ::
    (List.range (c - 1)).map fun h => insert (nP x + (h + 1)) (Finset.range (nP x))

theorem negList_eq' : negList c x = (negSets x c).map (ind (dim x c)) := by
  rw [negList_eq]; simp [negSets]

theorem negSets_sub {S : Finset ℕ} (hS : S ∈ negSets x c) : S ⊆ Finset.range (dim x c) := by
  simp only [negSets, List.mem_cons, List.mem_map, List.mem_range] at hS
  intro i hi
  simp only [Finset.mem_range, dim]
  rcases hS with rfl | rfl | ⟨h, hh, rfl⟩
  · simp at hi
  · have := Finset.mem_range.1 hi; omega
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · omega
    · have := Finset.mem_range.1 hi; omega

theorem mem_neg {v : List Bool} : v ∈ (negList c x).toFinset ↔
    ∃ S ∈ negSets x c, v = ind (dim x c) S := by
  rw [List.mem_toFinset, negList_eq', List.mem_map]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩

theorem ind_injOn {D : ℕ} {S T : Finset ℕ} (hS : S ⊆ Finset.range D) (hT : T ⊆ Finset.range D)
    (h : ind D S = ind D T) : S = T := by
  ext i
  constructor
  · intro hi
    have hlt := Finset.mem_range.1 (hS hi)
    have := congrArg (fun l => l[i]?) h
    simp only [getElem?_ind, hlt, ite_true, Option.some.injEq, decide_eq_decide] at this
    exact this.1 hi
  · intro hi
    have hlt := Finset.mem_range.1 (hT hi)
    have := congrArg (fun l => l[i]?) h
    simp only [getElem?_ind, hlt, ite_true, Option.some.injEq, decide_eq_decide] at this
    exact this.2 hi

theorem disjoint_pos_neg : Disjoint (posList c x).toFinset (negList c x).toFinset := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨E, hE, j, hj, rfl⟩ := (mem_pos x c).1 hv
  obtain ⟨S, hS, h⟩ := (mem_neg x c).1 hv'
  have := ind_injOn (posSet_sub x c hE hj) (negSets_sub x c hS) h
  have hg : gate x c ∈ posSet x c E j := by simp [posSet]
  rw [this] at hg
  simp only [negSets, List.mem_cons, List.mem_map, List.mem_range] at hS
  rcases hS with rfl | rfl | ⟨h, hh, rfl⟩
  · simp at hg
  · have := Finset.mem_range.1 hg; unfold gate at this; omega
  · rcases Finset.mem_insert.1 hg with h1 | h1
    · unfold gate at h1; omega
    · have := Finset.mem_range.1 h1; unfold gate at this; omega

theorem card_neg (hc : 1 ≤ c) : (negList c x).toFinset.card = c + 1 := by
  rw [List.toFinset_card_of_nodup]
  · simp [negList]; omega
  rw [negList_eq']
  refine List.Nodup.map_on (fun S hS T hT h => ind_injOn (negSets_sub x c hS) (negSets_sub x c hT) h) ?_
  simp only [negSets, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_range, not_or,
    not_exists, not_and]
  refine ⟨⟨fun h => ?_, fun h _ h' => ?_⟩, fun h _ h' => ?_, ?_⟩
  · have : 0 ∈ Finset.range (nP x) := by unfold nP nT; simp
    rw [← h] at this; simp at this
  · have := congrArg (nP x + (h + 1) ∈ ·) h'; simp at this
  · have := congrArg (nP x + (h + 1) ∈ ·) h'; simp at this
  · refine List.Nodup.map_on (fun a _ b _ h => ?_) List.nodup_range
    have := congrArg (nP x + (a + 1) ∈ ·) h
    simp at this
    omega

end Proof
