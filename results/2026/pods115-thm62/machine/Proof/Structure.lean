import Proof.Defs
import Proof.Generic

namespace FNNRed
open Cslib.Logic.PL Problem

variable {ψ : CNF ℕ}

/-- The hypothesis that all variables are below the number of occurrences. -/
def Compact (ψ : CNF ℕ) : Prop := ∀ v ∈ ψ.vars, v < ψ.vars.length

theorem length_occurrences (ψ : CNF ℕ) : (occurrences ψ).length = ψ.vars.length := by
  rw [← map_occurrences ψ, List.length_map]

theorem var_mem_of_mem_occ {o : Occurrence ℕ} (ho : o ∈ occurrences ψ) : o.lit.1 ∈ ψ.vars := by
  rw [← map_occurrences ψ]; exact List.mem_map_of_mem ho

theorem occ_getD_mem {j : ℕ} (hj : j < ψ.vars.length) :
    (occurrences ψ).getD j default ∈ occurrences ψ := by
  rw [List.getD_eq_getElem _ _ (by rw [length_occurrences]; exact hj)]
  exact List.getElem_mem _

theorem lt_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    p.2 < l.length := by
  obtain ⟨a, i⟩ := p
  rw [List.mem_zipIdx_iff_getElem?] at hp
  exact (List.getElem?_eq_some_iff.1 hp).1

theorem inEdges_spec (hH : Compact ψ) (u : ℕ) (e : Edge) (he : e ∈ inEdges ψ u) :
    e.tgt = u ∧ e.src < u ∧ e.weight.den = 1 := by
  unfold inEdges at he
  split_ifs at he with h0 h1 h2 h3 h4 h5 h6
  · simp at he
  · simp at he; subst he; simp [wt]; omega
  · simp at he; rcases he with rfl | rfl <;> simp [wt] <;> omega
  · simp only [List.mem_singleton] at he; subst he
    have hj : u - 2 * ψ.vars.length - 1 < ψ.vars.length := by omega
    have hv := hH _ (var_mem_of_mem_occ (occ_getD_mem hj))
    simp only [litEdge, wt, true_and, and_true]
    omega
  · simp at he; subst he; simp [wt]; omega
  · rcases List.mem_cons.1 he with rfl | he
    · simp [wt]; omega
    · simp only [clauseEdges, List.mem_map, List.mem_filter] at he
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := he
      have := lt_of_mem_zipIdx hp
      rw [length_occurrences] at this
      simp [wt]; omega
  · simp at he; rcases he with rfl | rfl <;> simp [wt] <;> omega
  · simp only [outEdges, List.mem_map, List.mem_range] at he
    obtain ⟨v, hv, rfl⟩ := he
    simp [wt, hv]

theorem inEdges_ne_nil (u : ℕ) (hu : u ≠ 0) : inEdges ψ u ≠ [] := by
  unfold inEdges
  split_ifs <;> simp [outEdges]
  all_goals omega

/-- The output node. -/
def outNode (ψ : CNF ℕ) : ℕ := 3 * ψ.vars.length + 2 * ψ.length + 2

theorem inEdges_out : inEdges ψ (outNode ψ) = outEdges (outNode ψ) := by
  unfold inEdges outNode
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem numNodes_build : (build ψ).numNodes = numN ψ := by
  simp [build, Instance.numNodes]

theorem numN_eq : numN ψ = outNode ψ + 1 := by unfold numN outNode; omega

theorem mem_edges {e : Edge} : e ∈ (build ψ).edges ↔ ∃ u < numN ψ, e ∈ inEdges ψ u := by
  simp [build]

theorem edge_spec (hH : Compact ψ) {e : Edge} (he : e ∈ (build ψ).edges) :
    e.src < e.tgt ∧ e.tgt < numN ψ ∧ e.weight.den = 1 := by
  obtain ⟨u, hu, he⟩ := mem_edges.1 he
  obtain ⟨h1, h2, h3⟩ := inEdges_spec hH u e he
  subst h1
  exact ⟨h2, hu, h3⟩

theorem isSource_iff (hH : Compact ψ) {u : ℕ} (hu : u < numN ψ) :
    (build ψ).IsSource u ↔ u = 0 := by
  constructor
  · intro hs
    by_contra h0
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (inEdges_ne_nil (ψ := ψ) u h0)
    exact hs e (mem_edges.2 ⟨u, hu, he⟩) (inEdges_spec hH u e he).1
  · rintro rfl e he
    have := (edge_spec hH he).1
    omega

theorem isSink_iff (hH : Compact ψ) {u : ℕ} (hu : u < numN ψ) :
    (build ψ).IsSink u ↔ u = outNode ψ := by
  rw [numN_eq] at hu
  constructor
  · intro hs
    by_contra hT
    have hlt : u < outNode ψ := by omega
    have he : (⟨u, outNode ψ, wt (if u + 1 = outNode ψ then 1 else 0)⟩ : Edge) ∈
        inEdges ψ (outNode ψ) := by
      rw [inEdges_out]; simp [outEdges, hlt]
    exact hs _ (mem_edges.2 ⟨_, by rw [numN_eq]; omega, he⟩) rfl
  · rintro rfl e he
    have := edge_spec hH he
    rw [numN_eq] at this
    omega

theorem adj_lt (hH : Compact ψ) {a b : ℕ} (h : (build ψ).Adj a b) : a < b := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact (edge_spec hH he).1

theorem transGen_lt (hH : Compact ψ) {a b : ℕ} (h : Relation.TransGen (build ψ).Adj a b) :
    a < b := by
  induction h with
  | single h => exact adj_lt hH h
  | tail _ h ih => exact ih.trans (adj_lt hH h)

theorem nodup_src (hH : Compact ψ) (u : ℕ) : ((inEdges ψ u).map Edge.src).Nodup := by
  unfold inEdges
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · simp
  · simp
  · simp; omega
  · simp
  · simp
  · simp only [List.map_cons, List.nodup_cons]
    have hlt : ∀ p ∈ (occurrences ψ).zipIdx, p.2 < ψ.vars.length := fun p hp => by
      have := lt_of_mem_zipIdx hp
      rwa [length_occurrences] at this
    constructor
    · simp only [clauseEdges, List.map_map, List.mem_map, List.mem_filter, Function.comp_def,
        not_exists, not_and]
      intro p hp h
      have := hlt p hp.1
      omega
    · simp only [clauseEdges, List.map_map, Function.comp_def]
      have hsub : (((occurrences ψ).zipIdx.filter fun p =>
          decide (p.1.clause = (u - 3 * ψ.vars.length - 2) / 2)).map Prod.snd).Sublist
          ((occurrences ψ).zipIdx.map Prod.snd) := List.Sublist.map _ List.filter_sublist
      have hnd : ((occurrences ψ).zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]; exact List.nodup_range'
      have := (hsub.nodup hnd).map (f := fun j => 2 * ψ.vars.length + 1 + j)
        (fun a b h => by simpa using h)
      simpa [List.map_map, Function.comp_def] using this
  · simp; omega
  · simp [outEdges, Function.comp_def, List.nodup_range]

theorem wellFormed (hH : Compact ψ) : (build ψ).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [build, List.mem_map, List.mem_range] at hw
    obtain ⟨u, -, rfl⟩ := hw
    unfold biasW; split_ifs <;> simp [wt]
  · intro e he; simp [(edge_spec hH he).2.2]
  · intro e he
    have := edge_spec hH he
    rw [numNodes_build]; omega
  · simp only [build, List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · have := nodup_src hH u
      rw [show (inEdges ψ u).map Edge.src = ((inEdges ψ u).map fun e => (e.src, e.tgt)).map
        Prod.fst by simp [List.map_map, Function.comp_def]] at this
      exact this.of_map _
    · refine (List.nodup_range).imp ?_
      intro a b hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hpa hpb
      simp only [List.mem_map] at hpa hpb
      obtain ⟨e, he, rfl⟩ := hpa
      obtain ⟨e', he', he'e⟩ := hpb
      have h1 := (inEdges_spec hH a e he).1
      have h2 := (inEdges_spec hH b e' he').1
      simp only [Prod.mk.injEq] at he'e
      exact hab (h1 ▸ h2 ▸ he'e.2.symm)
  · intro u h
    exact lt_irrefl _ (transGen_lt hH h)
  · refine ⟨0, ⟨by rw [numNodes_build, numN_eq]; omega, (isSource_iff hH
      (by rw [numN_eq]; omega)).2 rfl⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    rw [numNodes_build] at hs
    exact (isSource_iff hH hs).1 hs'
  · refine ⟨outNode ψ, ⟨by rw [numNodes_build, numN_eq]; omega, (isSink_iff hH
      (by rw [numN_eq]; omega)).2 rfl⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    rw [numNodes_build] at hs
    exact (isSink_iff hH hs).1 hs'
  · intro u hu ⟨h1, h2⟩
    rw [numNodes_build] at hu
    rw [isSource_iff hH hu] at h1
    rw [isSink_iff hH hu] at h2
    unfold outNode at h2
    omega

end FNNRed
