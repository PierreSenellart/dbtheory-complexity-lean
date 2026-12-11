import Proof.Reduction

/-! # The query `mkQuery k` is acyclic (fractional hypertree width 1) -/

namespace Proof

open Problem

theorem coverWeights_nonneg {q : CQ} {B : Finset ℕ} {r : ℝ} (hr : r ∈ coverWeights q B) :
    0 ≤ r := by
  obtain ⟨γ, hγ, -, rfl⟩ := hr
  exact Finset.sum_nonneg fun i _ => hγ i

/-- A bag contained in the variables of one atom has `ρ* ≤ 1`. -/
theorem rhoStar_le_one {q : CQ} {B : Finset ℕ} (h : ∃ a ∈ q.body, ∀ x ∈ B, x ∈ a.vars) :
    rhoStar q B ≤ 1 := by
  obtain ⟨a, ha, hB⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  refine csInf_le ⟨0, fun r hr => coverWeights_nonneg hr⟩ ?_
  refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], fun x hx => ?_, ?_⟩
  · have hi : i ∈ Finset.univ.filter (fun j => x ∈ (q.body.get j).vars) := by
      simpa using hB x hx
    calc (1 : ℝ) = (fun j => if j = i then (1 : ℝ) else 0) i := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j => if j = i then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · simp

/-- A nonempty bag of variables of `Q` has `ρ* ≥ 1`. -/
theorem one_le_rhoStar {q : CQ} {B : Finset ℕ} (hne : B.Nonempty) (hsub : B ⊆ q.vars) :
    1 ≤ rhoStar q B := by
  apply le_csInf
  · refine ⟨_, fun _ => 1, fun _ => zero_le_one, fun x hx => ?_, rfl⟩
    have hx' := hsub hx
    simp only [CQ.vars, List.mem_toFinset, List.mem_flatten, List.mem_map] at hx'
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := hx'
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    have hi : i ∈ Finset.univ.filter (fun j => x ∈ (q.body.get j).vars) := by simpa using hxa
    calc (1 : ℝ) = (fun _ => (1 : ℝ)) i := rfl
      _ ≤ _ := Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hi
  · rintro r ⟨γ, hγ, hcov, rfl⟩
    obtain ⟨x, hx⟩ := hne
    exact (hcov x hx).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hγ i)

/-- A query with an atom with a variable has fractional hypertree width at least `1` for every
decomposition. -/
theorem one_le_width {q : CQ} (h : ∃ a ∈ q.body, a.vars ≠ []) (td : TreeDecomp q) :
    1 ≤ td.width := by
  obtain ⟨a, ha, hne⟩ := h
  obtain ⟨v, hv⟩ := td.covers a ha
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  calc (1 : ℝ) ≤ rhoStar q (td.bag v) := one_le_rhoStar ⟨x, hv x hx⟩ (td.bag_sub v)
    _ ≤ td.width := le_ciSup (f := fun v => rhoStar q (td.bag v)) (Set.finite_range _).bddAbove v

theorem fhw_eq_one {q : CQ} (h : ∃ a ∈ q.body, a.vars ≠ []) (td : TreeDecomp q)
    (htd : td.width = 1) : IsACQ q := by
  unfold IsACQ fhw
  refine IsLeast.csInf_eq ⟨⟨td, htd⟩, ?_⟩
  rintro w ⟨td', rfl⟩
  exact one_le_width h td'

/-! ## The path decomposition of `mkQuery k` -/

theorem mem_vars_mkQuery {k x : ℕ} : x ∈ (mkQuery k).vars ↔ x < k + 1 := by
  simp only [CQ.vars, mkQuery, List.mem_toFinset, List.mem_flatten, List.mem_map,
    List.map_append, List.mem_append, List.mem_range]
  constructor
  · rintro ⟨l, (⟨a, ⟨i, hi, rfl⟩, rfl⟩ | ⟨a, ⟨i, hi, rfl⟩, rfl⟩), hx⟩
    · simp at hx; omega
    · simp at hx; omega
  · intro hx
    exact ⟨_, Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩

/-- The bag of node `j` of the path decomposition: `{j, j + 1}`, cut at `k`. -/
def pathBag (k : ℕ) (j : Fin (k + 1)) : Finset ℕ :=
  ({j.val, j.val + 1} : Finset ℕ).filter (· < k + 1)

theorem mem_pathBag {k x : ℕ} {j : Fin (k + 1)} :
    x ∈ pathBag k j ↔ (x = j.val ∨ x = j.val + 1) ∧ x < k + 1 := by
  simp [pathBag]

theorem induce_connected (k x : ℕ) (hx : x < k + 1) :
    ((SimpleGraph.pathGraph (k + 1)).induce {v | x ∈ pathBag k v}).Connected := by
  have hc : (⟨x, hx⟩ : Fin (k + 1)) ∈ {v : Fin (k + 1) | x ∈ pathBag k v} := by
    simp [mem_pathBag, hx]
  have hreach : ∀ u : {v : Fin (k + 1) | x ∈ pathBag k v},
      ((SimpleGraph.pathGraph (k + 1)).induce {v | x ∈ pathBag k v}).Reachable u ⟨_, hc⟩ := by
    rintro ⟨u, hu⟩
    simp only [Set.mem_ofPred_eq, mem_pathBag] at hu
    rcases hu with ⟨rfl | h, -⟩
    · exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
      simp only
      omega
  have : Nonempty {v : Fin (k + 1) | x ∈ pathBag k v} := ⟨⟨_, hc⟩⟩
  exact SimpleGraph.Connected.mk fun u w => (hreach u).trans (hreach w).symm

def pathDecomp (k : ℕ) : TreeDecomp (mkQuery k) where
  n := k + 1
  T := SimpleGraph.pathGraph (k + 1)
  isTree := SimpleGraph.isTree_pathGraph_add_one k
  bag := pathBag k
  bag_sub v x hx := mem_vars_mkQuery.mpr (mem_pathBag.mp hx).2
  connected x hx := induce_connected k x (mem_vars_mkQuery.mp hx)
  covers a ha := by
    simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · refine ⟨⟨i, by omega⟩, fun x hx => ?_⟩
      simp at hx
      rw [mem_pathBag]
      dsimp only
      omega
    · refine ⟨⟨i, hi⟩, fun x hx => ?_⟩
      simp at hx
      rw [mem_pathBag]
      dsimp only
      omega

theorem rhoStar_pathBag (k : ℕ) (j : Fin (k + 1)) : rhoStar (mkQuery k) (pathBag k j) = 1 := by
  apply le_antisymm
  · apply rhoStar_le_one
    by_cases hj : j.val < k
    · refine ⟨⟨0, [j.val, j.val + 1]⟩, ?_, fun x hx => ?_⟩
      · simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨j.val, hj, rfl⟩
      · rw [mem_pathBag] at hx
        simp
        omega
    · refine ⟨⟨1, [j.val]⟩, ?_, fun x hx => ?_⟩
      · simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨j.val, j.isLt, rfl⟩
      · rw [mem_pathBag] at hx
        simp
        omega
  · exact one_le_rhoStar ⟨j.val, by rw [mem_pathBag]; exact ⟨Or.inl rfl, j.isLt⟩⟩
      fun x hx => mem_vars_mkQuery.mpr (mem_pathBag.mp hx).2

theorem isACQ_mkQuery (k : ℕ) : IsACQ (mkQuery k) := by
  refine fhw_eq_one ⟨⟨1, [0]⟩, ?_, by simp⟩ (pathDecomp k) ?_
  · simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨0, by omega, rfl⟩
  · unfold TreeDecomp.width
    simp only [pathDecomp, rhoStar_pathBag]
    exact ciSup_const

end Proof
