import Problem

/-!
# Indicator vectors and Hamming distance

`ind D S` is the vector of length `D` whose `i`-th entry is `i ∈ S`. Hamming distances between
indicator vectors are cardinalities of symmetric differences.
-/

namespace Proof

open Problem

/-- The indicator vector of length `D` of a set of coordinates. -/
def ind (D : ℕ) (S : Finset ℕ) : List Bool := (List.range D).map fun i => decide (i ∈ S)

@[simp] theorem length_ind (D : ℕ) (S : Finset ℕ) : (ind D S).length = D := by simp [ind]

theorem getElem_ind {D : ℕ} {S : Finset ℕ} {i : ℕ} (h : i < (ind D S).length) :
    (ind D S)[i] = decide (i ∈ S) := by simp [ind]

theorem getElem?_ind (D : ℕ) (S : Finset ℕ) (i : ℕ) :
    (ind D S)[i]? = if i < D then some (decide (i ∈ S)) else none := by
  unfold ind
  split_ifs with h
  · simp [h]
  · simp [h]

theorem ind_eq_iff {D : ℕ} {S : Finset ℕ} {l : List Bool} :
    l = ind D S ↔ l.length = D ∧ ∀ i (h : i < l.length), l[i] = decide (i ∈ S) := by
  constructor
  · rintro rfl; exact ⟨length_ind _ _, fun i h => getElem_ind h⟩
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    rw [h i h1, getElem_ind]

theorem ind_inter_range (D : ℕ) (S : Finset ℕ) : ind D (S ∩ Finset.range D) = ind D S := by
  unfold ind
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp [hi]

theorem ind_append (N M : ℕ) (S T : Finset ℕ) :
    ind N S ++ ind M T =
      ind (N + M) (S.filter (· < N) ∪ (T.filter (· < M)).map (addRightEmbedding N)) := by
  rw [ind_eq_iff]
  refine ⟨by simp, fun i h => ?_⟩
  simp only [List.length_append, length_ind] at h
  by_cases hi : i < N
  · rw [List.getElem_append_left (by simpa using hi), getElem_ind]
    rw [decide_eq_decide]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro h; exact Or.inl ⟨h, hi⟩
    · rintro (h | ⟨a, _, ha⟩)
      · exact h.1
      · omega
  · rw [List.getElem_append_right (by simp; omega), getElem_ind]
    rw [decide_eq_decide]
    simp only [length_ind, Finset.mem_union, Finset.mem_filter, Finset.mem_map,
      addRightEmbedding_apply]
    constructor
    · intro h; exact Or.inr ⟨i - N, ⟨h, by omega⟩, by omega⟩
    · rintro (h | ⟨a, ⟨ha, _⟩, rfl⟩)
      · exact absurd h.2 hi
      · simpa using ha

theorem replicate_false (N : ℕ) : List.replicate N false = ind N ∅ := by
  rw [ind_eq_iff]; simp

theorem replicate_true (N : ℕ) : List.replicate N true = ind N (Finset.range N) := by
  rw [ind_eq_iff]; simp

theorem singleton_true : [true] = ind 1 {0} := by decide

theorem singleton_false : [false] = ind 1 ∅ := by decide

/-- The support of a vector. -/
def supp (y : List Bool) : Finset ℕ := (Finset.range y.length).filter fun i => y.getD i false

theorem supp_subset (y : List Bool) : supp y ⊆ Finset.range y.length := Finset.filter_subset _ _

theorem eq_ind_supp (y : List Bool) : y = ind y.length (supp y) := by
  rw [ind_eq_iff]
  refine ⟨rfl, fun i h => ?_⟩
  simp [supp, h, List.getD_eq_getElem?_getD]

theorem hamming_ind {D : ℕ} {S T : Finset ℕ} (hS : S ⊆ Finset.range D)
    (hT : T ⊆ Finset.range D) :
    hamming (ind D S) (ind D T) + 2 * (S ∩ T).card = S.card + T.card := by
  have hz : hamming (ind D S) (ind D T) = ((Finset.range D).filter
      fun i => (decide (i ∈ S) != decide (i ∈ T))).card := by
    unfold hamming ind
    rw [List.zipWith_map, List.zipWith_self, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter]
    rfl
  have hset : (Finset.range D).filter (fun i => (decide (i ∈ S) != decide (i ∈ T))) =
      (S \ T) ∪ (T \ S) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨_, h⟩
      by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp_all
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Finset.mem_range.1 (hS h1), by simp [h1, h2]⟩
      · exact ⟨Finset.mem_range.1 (hT h1), by simp [h1, h2]⟩
  rw [hz, hset, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  omega

end Proof
