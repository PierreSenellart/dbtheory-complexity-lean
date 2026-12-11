import Proof.PolyTime

/-! # The generated triples are sorted, so they are the canonical encoding of the database -/

namespace Red
open Problem Spec

/-- The letter with a given index (indices above `5` give `f`). -/
def letterOf : ℕ → Letter
  | 0 => .a | 1 => .b | 2 => .c | 3 => .d | 4 => .e | _ => .f

/-- A triple `(u, i, v)` as the fact `u --letterOf i--> v`. -/
def ofTriple (t : ℕ × ℕ × ℕ) : Fact := (t.1, letterOf t.2.1, t.2.2)

/-- The lexicographic key of a triple. -/
def toKey (t : ℕ × ℕ × ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (t.1, toLex (t.2.1, t.2.2))

theorem letterIndex_letterOf {i : ℕ} (h : i ≤ 5) : letterIndex (letterOf i) = i := by
  interval_cases i <;> rfl

theorem toKey_lt_iff {s t : ℕ × ℕ × ℕ} :
    toKey s < toKey t ↔ s.1 < t.1 ∨ s.1 = t.1 ∧ (s.2.1 < t.2.1 ∨ s.2.1 = t.2.1 ∧ s.2.2 < t.2.2) := by
  simp only [toKey, Prod.Lex.toLex_lt_toLex]

theorem factList_eq (L : List (ℕ × ℕ × ℕ)) (hs : L.Pairwise (fun s t => toKey s < toKey t))
    (hl : ∀ t ∈ L, t.2.1 ≤ 5) : factList (L.map ofTriple).toFinset = L := by
  have hk : (L.map ofTriple).map factKey = L.map toKey := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp [factKey, toKey, ofTriple, letterIndex_letterOf (hl t ht)]
  have hsk : (L.map toKey).Pairwise (· < ·) := List.pairwise_map.2 hs
  have hnd : (L.map ofTriple).Nodup := by
    apply List.Nodup.of_map factKey
    rw [hk]
    exact hsk.imp ne_of_lt
  unfold factList
  rw [List.toFinset_val, List.dedup_eq_self.2 hnd, Multiset.map_coe, hk, Multiset.coe_sort,
    List.mergeSort_eq_self _ (hsk.imp le_of_lt), List.map_map]
  conv_rhs => rw [← List.map_id L]
  rfl

/-! ### Sortedness of `triples` -/

theorem mem_gadgetOf_tail {B : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ gadgetOf B) :
    B ≤ t.1 ∧ t.1 ≤ B + 10 := by
  simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_linkFacts {N : ℕ} {P : List (ℕ × ℕ)} {p j : ℕ} {t : ℕ × ℕ × ℕ}
    (h : t ∈ linkFacts N P p j) :
    t.1 = 2 * p + 1 ∧ t.2.1 = 1 ∧ (t.2.2 = base N j ∨ t.2.2 = base N j + 10) := by
  unfold linkFacts at h
  rw [List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all

theorem mem_vertexBlock_tail {N : ℕ} {P : List (ℕ × ℕ)} {p : ℕ} {t : ℕ × ℕ × ℕ}
    (h : t ∈ vertexBlock N P p) : t.1 = 2 * p ∨ t.1 = 2 * p + 1 := by
  unfold vertexBlock at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    exact Or.inr (mem_linkFacts hj).1

theorem sorted_gadgetOf (B : ℕ) : (gadgetOf B).Pairwise (fun s t => toKey s < toKey t) := by
  simp [gadgetOf, toKey_lt_iff]

theorem sorted_linkFacts (N : ℕ) (P : List (ℕ × ℕ)) (p j : ℕ) :
    (linkFacts N P p j).Pairwise (fun s t => toKey s < toKey t) := by
  unfold linkFacts
  split <;> split <;> simp [toKey_lt_iff]

theorem sorted_vertexBlock (N : ℕ) (P : List (ℕ × ℕ)) (p : ℕ) :
    (vertexBlock N P p).Pairwise (fun s t => toKey s < toKey t) := by
  unfold vertexBlock
  refine List.pairwise_cons.2 ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 ht
    have := (mem_linkFacts hj).1
    rw [toKey_lt_iff]; left; simp only; omega
  · refine List.pairwise_flatMap.2 ⟨fun j _ => sorted_linkFacts N P p j, ?_⟩
    refine List.pairwise_lt_range.imp ?_
    intro a b hab s hs t ht
    obtain ⟨h1, h2, h3⟩ := mem_linkFacts hs
    obtain ⟨h1', h2', h3'⟩ := mem_linkFacts ht
    rw [toKey_lt_iff]
    right
    refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
    unfold base at h3 h3'
    omega

theorem sorted_triples (N : ℕ) (P : List (ℕ × ℕ)) :
    (triples N P).Pairwise (fun s t => toKey s < toKey t) := by
  unfold triples
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun p _ => sorted_vertexBlock N P p, ?_⟩
    refine List.pairwise_lt_range.imp ?_
    intro a b hab s hs t ht
    have := mem_vertexBlock_tail hs
    have := mem_vertexBlock_tail ht
    rw [toKey_lt_iff]; left; omega
  · refine List.pairwise_flatMap.2 ⟨fun j _ => sorted_gadgetOf _, ?_⟩
    refine List.pairwise_lt_range.imp ?_
    intro a b hab s hs t ht
    have := mem_gadgetOf_tail hs
    have := mem_gadgetOf_tail ht
    unfold base at *
    rw [toKey_lt_iff]; left; omega
  · intro s hs t ht
    obtain ⟨p, hp, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨j, -, ht⟩ := List.mem_flatMap.1 ht
    have := mem_vertexBlock_tail hs
    have := mem_gadgetOf_tail ht
    rw [List.mem_range] at hp
    unfold base at *
    rw [toKey_lt_iff]; left; omega

theorem letters_triples (N : ℕ) (P : List (ℕ × ℕ)) : ∀ t ∈ triples N P, t.2.1 ≤ 5 := by
  intro t ht
  unfold triples at ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨p, -, h⟩ := List.mem_flatMap.1 h
    unfold vertexBlock at h
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      have := (mem_linkFacts hj).2.1
      omega
  · obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
    simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sorted_out (x : Cslib.Complexity.VertexCoverInstance) :
    (out x).1.Pairwise (fun s t => toKey s < toKey t) ∧ ∀ t ∈ (out x).1, t.2.1 ≤ 5 := by
  unfold out
  split
  · exact ⟨sorted_triples _ _, letters_triples _ _⟩
  · refine ⟨?_, ?_⟩
    · simp [toKey_lt_iff]
    · simp

end Red
