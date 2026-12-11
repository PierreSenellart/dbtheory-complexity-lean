import Proof.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic

/-!
# From MinNodeMaxFlow instances to integral networks

Every edge `i = (u, v, c)` of the instance becomes a midpoint vertex `inr i` with arcs
`inl u → inr i → inl v` of capacity `c` (or `K` when `c` is infinite), restricted to the edges
satisfying a predicate `P`. Integral flows of this network give flows of the instance.
-/

open Finset Cslib.Algorithms.Lean.MaxFlow

namespace MNMF
open Problem

variable {I : Instance}

abbrev VV (I : Instance) := Fin I.numNodes ⊕ Fin I.edges.length

/-- Capacity of edge `i`: its finite capacity, or `K` when infinite; `0` outside `P`. -/
def capK (I : Instance) (K : ℕ) (P : Fin I.edges.length → Prop) [DecidablePred P]
    (i : Fin I.edges.length) : ℕ :=
  if P i then (I.edges.get i).2.2.getD K else 0

/-- The integral network. -/
def net (I : Instance) (hW : WellFormed I) (K : ℕ) (P : Fin I.edges.length → Prop)
    [DecidablePred P] : Network (VV I) where
  cap a b := match a, b with
    | .inl x, .inr i => if (I.edges.get i).1 = x.val then capK I K P i else 0
    | .inr i, .inl y => if (I.edges.get i).2.1 = y.val then capK I K P i else 0
    | _, _ => 0
  s := .inl ⟨I.source, hW.1⟩
  t := .inl ⟨I.sink, hW.2.1⟩

section
variable {hW : WellFormed I} {K : ℕ} {P : Fin I.edges.length → Prop} [DecidablePred P]

theorem src_lt (hW : WellFormed I) (i : Fin I.edges.length) : (I.edges.get i).1 < I.numNodes :=
  (hW.2.2.2 _ (edge_mem i)).1
theorem tgt_lt (hW : WellFormed I) (i : Fin I.edges.length) : (I.edges.get i).2.1 < I.numNodes :=
  (hW.2.2.2 _ (edge_mem i)).2

variable (g : (net I hW K P).Flow)

theorem g_inl_inl (x y : Fin I.numNodes) : g (.inl x) (.inl y) = 0 :=
  Nat.le_zero.1 (g.le_cap _ _)
theorem g_inr_inr (i j : Fin I.edges.length) : g (.inr i) (.inr j) = 0 :=
  Nat.le_zero.1 (g.le_cap _ _)
theorem g_inl_inr_of_ne {x : Fin I.numNodes} {i : Fin I.edges.length}
    (h : (I.edges.get i).1 ≠ x.val) : g (.inl x) (.inr i) = 0 :=
  Nat.le_zero.1 ((g.le_cap _ _).trans (by simp only [net]; split_ifs with h'; exacts [absurd h' h, le_rfl]))
theorem g_inr_inl_of_ne {y : Fin I.numNodes} {i : Fin I.edges.length}
    (h : (I.edges.get i).2.1 ≠ y.val) : g (.inr i) (.inl y) = 0 :=
  Nat.le_zero.1 ((g.le_cap _ _).trans (by simp only [net]; split_ifs with h'; exacts [absurd h' h, le_rfl]))
theorem g_inl_inr_le (x : Fin I.numNodes) (i : Fin I.edges.length) :
    g (.inl x) (.inr i) ≤ capK I K P i :=
  (g.le_cap _ _).trans (by simp only [net]; split_ifs <;> simp)

/-- The flow on edge `i`: the inflow of its midpoint. -/
def toNat (i : Fin I.edges.length) : ℕ := ∑ a, g a (.inr i)

theorem toNat_eq_src (i : Fin I.edges.length) :
    toNat g i = g (.inl ⟨_, src_lt hW i⟩) (.inr i) := by
  unfold toNat
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := univ) (fun j _ => g_inr_inr g j i), add_zero]
  refine Finset.sum_eq_single _ (fun x _ hx => g_inl_inr_of_ne g fun h => hx (Fin.ext h.symm))
    (by simp)

theorem toNat_eq_tgt (i : Fin I.edges.length) :
    toNat g i = g (.inr i) (.inl ⟨_, tgt_lt hW i⟩) := by
  have hc := g.conserve (.inr i) (by simp [net]) (by simp [net])
  unfold toNat
  rw [hc, Fintype.sum_sum_type, Finset.sum_eq_zero (s := univ) (fun j _ => g_inr_inr g i j),
    add_zero]
  refine Finset.sum_eq_single _ (fun x _ hx => g_inr_inl_of_ne g fun h => hx (Fin.ext h.symm))
    (by simp)

theorem toNat_le (i : Fin I.edges.length) : toNat g i ≤ capK I K P i := by
  rw [toNat_eq_src]; exact g_inl_inr_le g _ _

theorem P_of_toNat_pos {i : Fin I.edges.length} (h : 0 < toNat g i) : P i := by
  by_contra hP
  have := toNat_le g i
  simp [capK, hP] at this
  omega

theorem in_node (y : Fin I.numNodes) :
    ∑ a, g a (.inl y) = ∑ i, if (I.edges.get i).2.1 = y.val then toNat g i else 0 := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := univ) (fun x _ => g_inl_inl g x y), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [toNat_eq_tgt]; congr 2; exact Fin.ext h.symm
  · exact g_inr_inl_of_ne g h

theorem out_node (x : Fin I.numNodes) :
    ∑ b, g (.inl x) b = ∑ i, if (I.edges.get i).1 = x.val then toNat g i else 0 := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := univ) (fun y _ => g_inl_inl g x y), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [toNat_eq_src]; congr 2; exact Fin.ext h.symm
  · exact g_inl_inr_of_ne g h

/-- The flow as a list. -/
def toList : List ℕ := List.ofFn (toNat g)

theorem toList_getD (i : Fin I.edges.length) : (toList g).getD i 0 = toNat g i := by
  rw [List.getD_eq_getElem _ _ (by simp [toList])]; simp [toList]

theorem ofList_toList (i : Fin I.edges.length) : ofList I (toList g) i = toNat g i := by
  unfold ofList; rw [toList_getD]

theorem inflow_toList (y : Fin I.numNodes) :
    inflow I (ofList I (toList g)) y = ((∑ a, g a (.inl y) : ℕ) : ℝ) := by
  rw [in_node, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofList_toList]; split_ifs <;> simp

theorem outflow_toList (x : Fin I.numNodes) :
    outflow I (ofList I (toList g)) x = ((∑ b, g (.inl x) b : ℕ) : ℝ) := by
  rw [out_node, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofList_toList]; split_ifs <;> simp

theorem isFlow_toList : IsFlow I (ofList I (toList g)) := by
  refine ⟨ofList_nonneg _, fun i c hc => ?_, fun v hv hvs hvt => ?_⟩
  · rw [ofList_toList]
    have := toNat_le g i
    unfold capK at this
    rw [hc] at this
    split_ifs at this <;> simp at this ⊢ <;> omega
  · have := inflow_toList g ⟨v, hv⟩
    have h2 := outflow_toList g ⟨v, hv⟩
    simp only at this h2
    rw [this, h2, g.conserve _ (by simp [net, hvs]) (by simp [net, hvt])]

theorem value_toList : value I (ofList I (toList g)) = (g.value : ℝ) := by
  have h1 := inflow_toList g ⟨I.source, hW.1⟩
  have h2 := outflow_toList g ⟨I.source, hW.1⟩
  simp only at h1 h2
  rw [value, h1, h2, Network.Flow.value, Network.Flow.netOut]
  push_cast
  rfl

end

end MNMF
