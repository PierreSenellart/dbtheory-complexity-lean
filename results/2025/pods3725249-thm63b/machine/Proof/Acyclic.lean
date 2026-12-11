import Proof.Count

/-!
# The query `q_n` is acyclic and `(q_n, D_A)` is over a common schema

Distinct atoms of `q_n` share no variable, so every tree on the atoms is a join tree; we take
a spanning tree of the complete graph.
-/

namespace Reduction

open Problem

theorem vars_inter_eq_empty {n : ℕ} {a a' : Atom} (ha : a ∈ (query n).atoms)
    (ha' : a' ∈ (query n).atoms) (hne : a ≠ a') : a.vars ∩ a'.vars = ∅ := by
  rcases mem_atoms_query.1 ha with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
    rcases mem_atoms_query.1 ha' with ⟨i', -, rfl⟩ | ⟨j', -, rfl⟩
  · have : i ≠ i' := fun h => hne (h ▸ rfl)
    ext x; simp only [vars_rowAtom, Finset.mem_inter, Finset.mem_singleton]; simp; omega
  · ext x; simp only [vars_rowAtom, vars_colAtom, Finset.mem_inter, Finset.mem_singleton]; simp
    omega
  · ext x; simp only [vars_rowAtom, vars_colAtom, Finset.mem_inter, Finset.mem_singleton]; simp
    omega
  · have : j ≠ j' := fun h => hne (h ▸ rfl)
    ext x; simp only [vars_colAtom, Finset.mem_inter, Finset.mem_singleton]; simp; omega

theorem isAcyclic_query {n : ℕ} (hn : 0 < n) : IsAcyclic (query n) := by
  have : Nonempty (AtomVertex (query n)) :=
    ⟨⟨rowAtom 0, mem_atoms_query.2 (.inl ⟨0, hn, rfl⟩)⟩⟩
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := AtomVertex (query n))).exists_isTree_le
  refine ⟨T, hT, fun α α' β p hp hβ => ?_⟩
  by_cases h : α = α'
  · subst h
    obtain rfl := (SimpleGraph.Walk.isPath_iff_nil.1 hp).eq_nil
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hβ
    subst hβ
    exact Finset.inter_subset_left
  · rw [vars_inter_eq_empty α.2 α'.2 (fun h' => h (Subtype.ext h'))]
    exact Finset.empty_subset _

theorem overCommonSchema (A : List (List Bool)) :
    OverCommonSchema (query A.length) (db A) := by
  have h : ∀ s ∈ usedSignatures (query A.length) (db A), s = (0, 2) := by
    intro s hs
    simp only [usedSignatures, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with ⟨a, ha, rfl⟩ | ⟨f, hf, rfl⟩
    · rcases mem_atoms_query.1 ha with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ <;> rfl
    · obtain ⟨i, j, -, -, -, rfl⟩ := mem_db.1 hf
      rfl
  refine ⟨fun s hs => by rw [h s hs]; decide, fun s hs s' hs' _ => by rw [h s hs, h s' hs']⟩

end Reduction
