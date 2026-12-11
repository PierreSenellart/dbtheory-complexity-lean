import Proof.Reduction
import Proof.Complete

/-! # Structure of the network built by the reduction -/

open Finset Cslib.Complexity

namespace MNMF
open Problem

variable (x : VertexCoverInstance)

/-- Endpoints of the `j`-th edge. -/
def uu (j : ℕ) : ℕ := ((vE x).getD j (0, 0)).1
def ww (j : ℕ) : ℕ := ((vE x).getD j (0, 0)).2
/-- Index of a vertex. -/
def idx (u : ℕ) : ℕ := (vV x).idxOf u

theorem vE_mem {j : ℕ} (hj : j < (vE x).length) :
    uu x j ∈ vV x ∧ ww x j ∈ vV x ∧ uu x j ≠ ww x j ∧ (uu x j, ww x j) ∈ x.graph.edges := by
  have hmem : (vE x).getD j (0, 0) ∈ vE x := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  rw [vE, VertexCover.mem_uncoveredEdges_iff] at hmem
  simp only [uu, ww, vV, Graph.mem_distinctVertices]
  exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.1⟩

theorem idx_lt {u : ℕ} (hu : u ∈ vV x) : idx x u < (vV x).length :=
  List.idxOf_lt_length_iff.2 hu

theorem idx_uu_lt {j : ℕ} (hj : j < (vE x).length) : idx x (uu x j) < (vV x).length :=
  idx_lt x (vE_mem x hj).1
theorem idx_ww_lt {j : ℕ} (hj : j < (vE x).length) : idx x (ww x j) < (vV x).length :=
  idx_lt x (vE_mem x hj).2.1

theorem len_blk1 : (blk1 x).length = (vE x).length := by simp [blk1]
theorem len_blk2 : (blk2 x).length = (vE x).length := by simp [blk2]
theorem len_blk3 : (blk3 x).length = (vE x).length := by simp [blk3]
theorem len_blk4 : (blk4 x).length = (vV x).length := by simp [blk4]

theorem len_edges : (netOf x).edges.length =
    (vE x).length + (vE x).length + (vE x).length + (vV x).length := by
  simp [netOf, len_blk1, len_blk2, len_blk3, len_blk4]; omega

theorem getD_b1 {j : ℕ} (hj : j < (vE x).length) :
    (netOf x).edges.getD j dflt = (0, (vV x).length + 2 + j, some 1) := by
  simp only [netOf]
  rw [List.getD_append _ _ _ _ (by simp [len_blk1, len_blk2, len_blk3]; omega),
    List.getD_append _ _ _ _ (by simp [len_blk1, len_blk2]; omega),
    List.getD_append _ _ _ _ (by simp [len_blk1]; omega)]
  simp [blk1, List.getD_eq_getElem?_getD, hj]

theorem getD_b2 {j : ℕ} (hj : j < (vE x).length) :
    (netOf x).edges.getD ((vE x).length + j) dflt =
      ((vV x).length + 2 + j, idx x (uu x j) + 2, none) := by
  simp only [netOf]
  rw [List.getD_append _ _ _ _ (by simp [len_blk1, len_blk2, len_blk3]; omega),
    List.getD_append _ _ _ _ (by simp [len_blk1, len_blk2]; omega),
    List.getD_append_right _ _ _ _ (by simp [len_blk1])]
  simp [blk2, List.getD_eq_getElem?_getD, hj, len_blk1, idx, uu]

theorem getD_b3 {j : ℕ} (hj : j < (vE x).length) :
    (netOf x).edges.getD ((vE x).length + (vE x).length + j) dflt =
      ((vV x).length + 2 + j, idx x (ww x j) + 2, none) := by
  simp only [netOf]
  rw [List.getD_append _ _ _ _ (by simp [len_blk1, len_blk2, len_blk3]; omega),
    List.getD_append_right _ _ _ _ (by simp [len_blk1, len_blk2])]
  simp [blk3, List.getD_eq_getElem?_getD, hj, len_blk1, len_blk2, idx, ww]

theorem getD_b4 {i : ℕ} (hi : i < (vV x).length) :
    (netOf x).edges.getD ((vE x).length + (vE x).length + (vE x).length + i) dflt =
      (i + 2, 1, none) := by
  simp only [netOf]
  rw [List.getD_append_right _ _ _ _ (by simp [len_blk1, len_blk2, len_blk3]; omega)]
  have : (vE x).length + (vE x).length + (vE x).length + i -
      (blk1 x ++ blk2 x ++ blk3 x).length = i := by
    simp [len_blk1, len_blk2, len_blk3]; omega
  rw [this]
  simp [blk4, List.getD_eq_getElem?_getD, hi]


theorem inflow_range (I : Instance) (f : Flow I) (φ : ℕ → ℝ)
    (hφ : ∀ i : Fin I.edges.length, f i = φ i) (v : ℕ) :
    inflow I f v = ∑ j ∈ range I.edges.length,
      if (I.edges.getD j dflt).2.1 = v then φ j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (I.edges.getD j dflt).2.1 = v then φ j else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [getD_eq_get, hφ]

theorem outflow_range (I : Instance) (f : Flow I) (φ : ℕ → ℝ)
    (hφ : ∀ i : Fin I.edges.length, f i = φ i) (v : ℕ) :
    outflow I f v = ∑ j ∈ range I.edges.length,
      if (I.edges.getD j dflt).1 = v then φ j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (I.edges.getD j dflt).1 = v then φ j else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [getD_eq_get, hφ]

variable {x}
variable (f : Flow (netOf x)) (φ : ℕ → ℝ) (hφ : ∀ i : Fin (netOf x).edges.length, f i = φ i)
include hφ

theorem inflow_blocks (v : ℕ) : inflow (netOf x) f v =
    (∑ j ∈ range (vE x).length, if (vV x).length + 2 + j = v then φ j else 0) +
    (∑ j ∈ range (vE x).length,
      if idx x (uu x j) + 2 = v then φ ((vE x).length + j) else 0) +
    (∑ j ∈ range (vE x).length,
      if idx x (ww x j) + 2 = v then φ ((vE x).length + (vE x).length + j) else 0) +
    (∑ i ∈ range (vV x).length,
      if 1 = v then φ ((vE x).length + (vE x).length + (vE x).length + i) else 0) := by
  rw [inflow_range _ f φ hφ, len_edges, sum_range_add, sum_range_add, sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    refine sum_congr rfl fun j hj => ?_
  · rw [getD_b1 x (mem_range.1 hj)]
  · rw [getD_b2 x (mem_range.1 hj)]
  · rw [getD_b3 x (mem_range.1 hj)]
  · rw [getD_b4 x (mem_range.1 hj)]

theorem outflow_blocks (v : ℕ) : outflow (netOf x) f v =
    (∑ j ∈ range (vE x).length, if 0 = v then φ j else 0) +
    (∑ j ∈ range (vE x).length,
      if (vV x).length + 2 + j = v then φ ((vE x).length + j) else 0) +
    (∑ j ∈ range (vE x).length,
      if (vV x).length + 2 + j = v then φ ((vE x).length + (vE x).length + j) else 0) +
    (∑ i ∈ range (vV x).length,
      if i + 2 = v then φ ((vE x).length + (vE x).length + (vE x).length + i) else 0) := by
  rw [outflow_range _ f φ hφ, len_edges, sum_range_add, sum_range_add, sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    refine sum_congr rfl fun j hj => ?_
  · rw [getD_b1 x (mem_range.1 hj)]
  · rw [getD_b2 x (mem_range.1 hj)]
  · rw [getD_b3 x (mem_range.1 hj)]
  · rw [getD_b4 x (mem_range.1 hj)]

omit hφ in
theorem sum_ite_none (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ)
    (h : ∀ j ∈ s, ¬ p j) : ∑ j ∈ s, (if p j then g j else 0) = 0 :=
  sum_eq_zero fun j hj => if_neg (h j hj)

omit hφ in
theorem sum_ite_one (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ) {j0 : ℕ}
    (hj0 : j0 ∈ s) (h : ∀ j ∈ s, p j ↔ j = j0) : ∑ j ∈ s, (if p j then g j else 0) = g j0 := by
  rw [sum_eq_single j0 (fun j hj hne => if_neg fun hp => hne ((h j hj).1 hp))
    (fun h' => absurd hj0 h'), if_pos ((h j0 hj0).2 rfl)]

/-- Closes the side conditions of `sum_ite_none` and `sum_ite_one`. -/
macro "side" : tactic => `(tactic| (
  all_goals first
    | (intro j hj; have hj' := mem_range.1 hj
       (try have := idx_uu_lt x hj'); (try have := idx_ww_lt x hj'); omega)
    | (simp; done)
    | ring1))

theorem inflow_source : inflow (netOf x) f 0 = 0 := by
  rw [inflow_blocks f φ hφ,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = 0) _ _ ?_,
    sum_ite_none (p := fun j => idx x (uu x j) + 2 = 0) _ _ ?_,
    sum_ite_none (p := fun j => idx x (ww x j) + 2 = 0) _ _ ?_,
    sum_ite_none (p := fun _ => 1 = 0) _ _ ?_]
  side

theorem outflow_source : outflow (netOf x) f 0 = ∑ j ∈ range (vE x).length, φ j := by
  rw [outflow_blocks f φ hφ,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = 0) _ _ ?_,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = 0) _ _ ?_,
    sum_ite_none (p := fun j => j + 2 = 0) _ _ ?_]
  side

theorem outflow_one : outflow (netOf x) f 1 = 0 := by
  rw [outflow_blocks f φ hφ,
    sum_ite_none (p := fun _ => 0 = 1) _ _ ?_,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = 1) _ _ ?_,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = 1) _ _ ?_,
    sum_ite_none (p := fun j => j + 2 = 1) _ _ ?_]
  side

theorem value_eq : value (netOf x) f = ∑ j ∈ range (vE x).length, φ j := by
  rw [value, show (netOf x).source = 0 from rfl, outflow_source f φ hφ,
    inflow_source f φ hφ, sub_zero]

theorem inflow_edge {j0 : ℕ} (hj0 : j0 < (vE x).length) :
    inflow (netOf x) f ((vV x).length + 2 + j0) = φ j0 := by
  rw [inflow_blocks f φ hφ,
    sum_ite_one (p := fun j => (vV x).length + 2 + j = (vV x).length + 2 + j0) _ _
      (mem_range.2 hj0) ?_,
    sum_ite_none (p := fun j => idx x (uu x j) + 2 = (vV x).length + 2 + j0) _ _ ?_,
    sum_ite_none (p := fun j => idx x (ww x j) + 2 = (vV x).length + 2 + j0) _ _ ?_,
    sum_ite_none (p := fun _ => 1 = (vV x).length + 2 + j0) _ _ ?_]
  side

theorem outflow_edge {j0 : ℕ} (hj0 : j0 < (vE x).length) :
    outflow (netOf x) f ((vV x).length + 2 + j0) =
      φ ((vE x).length + j0) + φ ((vE x).length + (vE x).length + j0) := by
  rw [outflow_blocks f φ hφ,
    sum_ite_none (p := fun _ => 0 = (vV x).length + 2 + j0) _ _ ?_,
    sum_ite_one (p := fun j => (vV x).length + 2 + j = (vV x).length + 2 + j0) _ _
      (mem_range.2 hj0) ?_,
    sum_ite_one (p := fun j => (vV x).length + 2 + j = (vV x).length + 2 + j0) _ _
      (mem_range.2 hj0) ?_,
    sum_ite_none (p := fun j => j + 2 = (vV x).length + 2 + j0) _ _ ?_]
  side

theorem inflow_vtx {i0 : ℕ} (hi0 : i0 < (vV x).length) :
    inflow (netOf x) f (i0 + 2) =
      (∑ j ∈ range (vE x).length, if idx x (uu x j) = i0 then φ ((vE x).length + j) else 0) +
      (∑ j ∈ range (vE x).length,
        if idx x (ww x j) = i0 then φ ((vE x).length + (vE x).length + j) else 0) := by
  rw [inflow_blocks f φ hφ,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = i0 + 2) _ _ ?_,
    sum_ite_none (p := fun _ => 1 = i0 + 2) _ _ ?_]
  · simp
  all_goals side

theorem outflow_vtx {i0 : ℕ} (hi0 : i0 < (vV x).length) :
    outflow (netOf x) f (i0 + 2) =
      φ ((vE x).length + (vE x).length + (vE x).length + i0) := by
  rw [outflow_blocks f φ hφ,
    sum_ite_none (p := fun _ => 0 = i0 + 2) _ _ ?_,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = i0 + 2) _ _ ?_,
    sum_ite_none (p := fun j => (vV x).length + 2 + j = i0 + 2) _ _ ?_,
    sum_ite_one (p := fun j => j + 2 = i0 + 2) _ _ (mem_range.2 hi0) ?_]
  side

end MNMF
