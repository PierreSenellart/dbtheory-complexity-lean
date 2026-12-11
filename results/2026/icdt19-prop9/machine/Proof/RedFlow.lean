import Proof.RedFacts

/-! # Flows of the reduced network that route each edge gadget to one endpoint -/

open Finset Cslib.Complexity

namespace MNMF
open Problem

variable (x : VertexCoverInstance)

/-- Every edge index lies in one of the four blocks. -/
theorem blocks_cases {i : ℕ} (hi : i < (netOf x).edges.length) :
    (i < (vE x).length) ∨ (∃ j < (vE x).length, i = (vE x).length + j) ∨
      (∃ j < (vE x).length, i = (vE x).length + (vE x).length + j) ∨
      (∃ i' < (vV x).length, i = (vE x).length + (vE x).length + (vE x).length + i') := by
  rw [len_edges] at hi
  by_cases h1 : i < (vE x).length
  · exact Or.inl h1
  by_cases h2 : i < (vE x).length + (vE x).length
  · exact Or.inr (Or.inl ⟨i - (vE x).length, by omega, by omega⟩)
  by_cases h3 : i < (vE x).length + (vE x).length + (vE x).length
  · exact Or.inr (Or.inr (Or.inl ⟨i - ((vE x).length + (vE x).length), by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨i - ((vE x).length + (vE x).length + (vE x).length), by omega, by omega⟩))

theorem netOf_wf (hk : x.k ≤ (vV x).length) : WellFormed (netOf x) := by
  refine ⟨by simp [netOf], by simp [netOf, hk], by simp [netOf, hk], fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  rw [← List.getD_eq_getElem _ dflt hi]
  show ((netOf x).edges.getD i dflt).1 < (vV x).length + (vE x).length + 2 ∧
    ((netOf x).edges.getD i dflt).2.1 < (vV x).length + (vE x).length + 2
  rcases blocks_cases x hi with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [getD_b1 x h]; simp; omega
  · rw [getD_b2 x hj]; have := idx_uu_lt x hj; simp; omega
  · rw [getD_b3 x hj]; have := idx_ww_lt x hj; simp; omega
  · rw [getD_b4 x hj]; simp; omega

/-- The flow routing the gadget of edge `j` to its first endpoint when `c j`, and to its second
endpoint otherwise. -/
noncomputable def phi (c : ℕ → Prop) [DecidablePred c] (t : ℕ) : ℝ :=
  if t < (vE x).length then 1
  else if t < (vE x).length + (vE x).length then (if c (t - (vE x).length) then 1 else 0)
  else if t < (vE x).length + (vE x).length + (vE x).length then
    (if c (t - ((vE x).length + (vE x).length)) then 0 else 1)
  else ∑ j ∈ range (vE x).length,
    ((if idx x (uu x j) = t - ((vE x).length + (vE x).length + (vE x).length) ∧ c j then 1
      else 0) +
     (if idx x (ww x j) = t - ((vE x).length + (vE x).length + (vE x).length) ∧ ¬ c j then 1
      else 0))

variable (c : ℕ → Prop) [DecidablePred c]

theorem phi_b1 {j : ℕ} (hj : j < (vE x).length) : phi x c j = 1 := by simp [phi, hj]
theorem phi_b2 {j : ℕ} (hj : j < (vE x).length) :
    phi x c ((vE x).length + j) = if c j then 1 else 0 := by
  simp [phi, hj]
theorem phi_b3 {j : ℕ} (hj : j < (vE x).length) :
    phi x c ((vE x).length + (vE x).length + j) = if c j then 0 else 1 := by
  simp only [phi]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp
theorem phi_b4 (i : ℕ) :
    phi x c ((vE x).length + (vE x).length + (vE x).length + i) =
      ∑ j ∈ range (vE x).length, ((if idx x (uu x j) = i ∧ c j then 1 else 0) +
        (if idx x (ww x j) = i ∧ ¬ c j then 1 else 0)) := by
  simp only [phi]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem phi_nonneg (t : ℕ) : 0 ≤ phi x c t := by
  unfold phi
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- The flow as a flow of the reduced instance. -/
noncomputable def flowOf : Flow (netOf x) := fun i => phi x c i

theorem flowOf_isFlow (hk : x.k ≤ (vV x).length) : IsFlow (netOf x) (flowOf x c) := by
  have hφ : ∀ i : Fin (netOf x).edges.length, flowOf x c i = phi x c i := fun _ => rfl
  refine ⟨fun i => phi_nonneg x c i, fun i c' hc' => ?_, fun v hv hvs hvt => ?_⟩
  · rw [← getD_eq_get] at hc'
    rcases blocks_cases x i.2 with h | ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩
    · rw [getD_b1 x h] at hc'
      simp only [Option.some.injEq] at hc'
      simp [flowOf, phi_b1 x c h, ← hc']
    · rw [hji, getD_b2 x hj] at hc'; simp at hc'
    · rw [hji, getD_b3 x hj] at hc'; simp at hc'
    · rw [hji, getD_b4 x hj] at hc'; simp at hc'
  · have hsink : (netOf x).sink = 1 := by simp [netOf, hk]
    simp only [show (netOf x).source = 0 from rfl, hsink] at hvs hvt
    simp only [netOf] at hv
    by_cases hvn : v < (vV x).length + 2
    · obtain ⟨i0, rfl⟩ : ∃ i0, v = i0 + 2 := ⟨v - 2, by omega⟩
      have hi0 : i0 < (vV x).length := by omega
      rw [inflow_vtx _ _ hφ hi0, outflow_vtx _ _ hφ hi0, phi_b4, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [phi_b2 x c (mem_range.1 hj), phi_b3 x c (mem_range.1 hj)]
      by_cases h1 : idx x (uu x j) = i0 <;> by_cases h2 : idx x (ww x j) = i0 <;>
        by_cases h3 : c j <;> simp [h1, h2, h3]
    · obtain ⟨j0, rfl⟩ : ∃ j0, v = (vV x).length + 2 + j0 := ⟨v - ((vV x).length + 2), by omega⟩
      have hj0 : j0 < (vE x).length := by omega
      rw [inflow_edge _ _ hφ hj0, outflow_edge _ _ hφ hj0, phi_b1 x c hj0, phi_b2 x c hj0,
        phi_b3 x c hj0]
      split_ifs <;> norm_num

theorem value_flowOf : value (netOf x) (flowOf x c) = (vE x).length := by
  rw [value_eq (flowOf x c) (phi x c) (fun _ => rfl), sum_congr rfl fun j hj => phi_b1 x c (mem_range.1 hj)]
  simp

end MNMF
