import Proof.HardFwd

/-! # Labels and leaves of the constructed tree -/

set_option linter.unusedSimpArgs false

namespace Proof.Hard
open Problem Problem.PTree Cslib.Complexity

section Shape
variable (G : Graph) (U : List ℕ)

theorem intLabels_leaf (f : Fact) : intLabels (leaf f) = [] := intLabels_nil f

theorem leaves_leaf (f : Fact) : (leaf f).leaves = [f] := Proof.PTree.leaves_node_nil f

theorem markT_int : ∀ j, (∀ ℓ ∈ intLabels (markT G U j), ∃ i ≤ j, ℓ = ⟨3, [i + 1]⟩) ∧
    (intLabels (markT G U j)).Nodup
  | 0 => by
    simp only [markT]
    rw [intLabels_ne (by simp)]
    simp [intLabels_leaf]
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := markT_int j
    have key : intLabels (markT G U (j + 1)) = ⟨3, [j + 2]⟩ :: intLabels (markT G U j) := by
      simp only [markT]
      split <;> (rw [intLabels_ne (by simp)]; simp [intLabels_leaf])
    rw [key]
    refine ⟨fun ℓ hℓ => ?_, List.nodup_cons.2 ⟨fun hm => ?_, ih2⟩⟩
    · rcases List.mem_cons.1 hℓ with rfl | hℓ
      · exact ⟨j + 1, le_rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih1 ℓ hℓ
        exact ⟨i, by omega, rfl⟩
    · obtain ⟨i, hi, h⟩ := ih1 _ hm
      simp only [Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h
      omega

theorem chainT_int : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] →
    intLabels (chainT G U y xs) =
      (y :: xs.dropLast).map (fun z => (⟨0, [z]⟩ : Fact)) ++ intLabels (markT G U G.edges.length)
  | [], _, h => absurd rfl h
  | [x], y, _ => by
    simp only [chainT]
    rw [intLabels_ne (by simp)]
    simp [intLabels_leaf]
  | x :: x' :: l, y, _ => by
    simp only [chainT]
    rw [intLabels_ne (by simp), List.flatMap_cons, List.flatMap_cons, List.flatMap_singleton,
      intLabels_leaf, intLabels_leaf, chainT_int (x' :: l) x (by simp)]
    simp [List.dropLast_cons_of_ne_nil]

theorem markT_leaves : ∀ j, (markT G U j).leaves.Perm
    ((⟨4, [1]⟩ : Fact) :: (List.range j).flatMap
      (fun i => if i ∈ U then [ej G i] else [ej G i, ej G i]))
  | 0 => by
    simp only [markT]
    rw [Proof.PTree.leaves_node_cons]
    simp [leaves_leaf]
  | j + 1 => by
    have ih := markT_int G U j
    have ih' := markT_leaves j
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [markT]
    rw [List.perm_iff_count] at ih'
    split
    all_goals
      rw [Proof.PTree.leaves_node_cons]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leaves_leaf]
      simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil]
      intro a
      have := ih' a
      simp only [List.count_cons, List.count_append, List.count_nil] at this
      omega

theorem chainT_leaves : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] →
    (chainT G U y xs).leaves.Perm
      ((xs.zip (y :: xs)).map (fun e => efact G e.1 e.2) ++ xs.map (fun x => (⟨2, [x]⟩ : Fact)) ++
        (markT G U G.edges.length).leaves)
  | [], _, h => absurd rfl h
  | [x], y, _ => by
    simp only [chainT]
    rw [Proof.PTree.leaves_node_cons]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leaves_leaf, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil]
    simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil]
    intro a; omega
  | x :: x' :: l, y, _ => by
    have ih := chainT_leaves (x' :: l) x (by simp)
    rw [List.perm_iff_count] at ih
    simp only [chainT]
    rw [Proof.PTree.leaves_node_cons]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leaves_leaf]
    simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil,
      List.zip_cons_cons, List.map_cons]
    intro a
    have := ih a
    simp only [List.count_cons, List.count_append, List.count_nil, List.zip_cons_cons,
      List.map_cons] at this
    omega

end Shape

end Proof.Hard
