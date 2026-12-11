import Proof.Lists
import Proof.Core

namespace Proof

open Cslib.Complexity

section Slots

variable (r : ℕ) (G : Graph)

/-- The coordinate (within the vertex part) of a vertex of `G`. -/
def vcoord (u : ℕ) : ℕ := 2 + G.distinctVertices.idxOf u

/-- The edges in coordinate form: the extra edge `(0, 1)`, then the good edges of `G`. -/
def ce : List (ℕ × ℕ) := (0, 1) :: (goodEdges G).map fun e => (vcoord G e.1, vcoord G e.2)

/-- Every edge, repeated once per slot. -/
def cs : List (ℕ × ℕ) := (ce G).flatMap fun c => List.replicate (r + 1) c

/-- Width of the vertex part. -/
def VW : ℕ := 2 + G.distinctVertices.length

def partsOf (V : ℕ) (c : ℕ × ℕ) : Slot := (vp V {c.1, c.2}, vp V {c.1}, vp V {c.2})

theorem mem_goodEdges {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdges, goodEdge, and_assoc]

theorem vp_cons2 (D : List ℕ) (f : ℕ → Bool) (S : Finset ℕ) (h0 : 0 ∉ S) (h1 : 1 ∉ S)
    (hf : ∀ i (hi : i < D.length), f D[i] = decide (i + 2 ∈ S)) :
    false :: false :: D.map f = vp (2 + D.length) S := by
  apply List.ext_getElem (by simp; omega)
  intro i h1' h2'
  simp only [vp, List.getElem_map, List.getElem_range]
  match i with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | i + 2 =>
    simp only [List.getElem_cons_succ, List.getElem_map]
    exact hf i _

theorem getElem_eq_iff_idxOf {D : List ℕ} (hD : D.Nodup) {u : ℕ} (hu : u ∈ D) {i : ℕ}
    (hi : i < D.length) : D[i] = u ↔ i = D.idxOf u := by
  constructor
  · rintro rfl; exact (hD.idxOf_getElem i hi).symm
  · rintro rfl; exact List.getElem_idxOf _

theorem slots_eq : slots r G = (cs r G).map (partsOf (VW G)) := by
  have hD := G.nodup_distinctVertices
  have hext : extraParts G.distinctVertices = partsOf (VW G) (0, 1) := by
    simp only [extraParts, partsOf, VW]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
    · apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      match i with
      | 0 => simp [vp]
      | 1 => simp [vp]
      | i + 2 => simp [vp]
    · apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      match i with
      | 0 => simp [vp]
      | 1 => simp [vp]
      | i + 2 => simp [vp]
    · apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      match i with
      | 0 => simp [vp]
      | 1 => simp [vp]
      | i + 2 => simp [vp]
  have hedge : ∀ e ∈ goodEdges G, edgeParts G.distinctVertices e =
      partsOf (VW G) (vcoord G e.1, vcoord G e.2) := by
    intro e he
    rw [mem_goodEdges] at he
    have hu : e.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.2 he.2.1
    have hv : e.2 ∈ G.distinctVertices := Graph.mem_distinctVertices.2 he.2.2.1
    simp only [edgeParts, partsOf, VW, vcoord]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
    · refine vp_cons2 _ _ _ (by simp; omega) (by simp; omega) fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_comm i 2, Nat.add_left_cancel_iff,
        getElem_eq_iff_idxOf hD hu hi, getElem_eq_iff_idxOf hD hv hi, Bool.decide_or]
    · refine vp_cons2 _ _ _ (by simp; omega) (by simp; omega) fun i hi => ?_
      simp only [Finset.mem_singleton, Nat.add_comm i 2, Nat.add_left_cancel_iff,
        getElem_eq_iff_idxOf hD hu hi]
    · refine vp_cons2 _ _ _ (by simp; omega) (by simp; omega) fun i hi => ?_
      simp only [Finset.mem_singleton, Nat.add_comm i 2, Nat.add_left_cancel_iff,
        getElem_eq_iff_idxOf hD hv hi]
  have hlist : extraParts G.distinctVertices :: (goodEdges G).map (edgeParts G.distinctVertices) =
      (ce G).map (partsOf (VW G)) := by
    simp only [ce, List.map_cons, List.map_map, hext]
    congr 1
    exact List.map_congr_left fun e he => hedge e he
  rw [slots, hlist, cs, List.flatMap_map, List.map_flatMap]
  simp [List.map_replicate]

/-- Number of slots. -/
def MM : ℕ := (cs r G).length

/-- The edge of slot `p`. -/
def cg (p : ℕ) : ℕ × ℕ := (cs r G).getD p (0, 1)

theorem length_slots : (slots r G).length = MM r G := by
  rw [slots_eq, List.length_map, MM]

theorem dimN_eq : dimN r G = MM r G + VW G := by
  rw [dimN, length_slots, VW]; omega

theorem MM_eq : MM r G = (r + 1) * (ce G).length := by
  rw [MM, cs, length_flatMap_replicate]

theorem cg_eq (p : ℕ) : cg r G p = (ce G).getD (p / (r + 1)) (0, 1) := by
  rw [cg, cs, getD_flatMap_replicate]

theorem le_MM : r + 1 ≤ MM r G := by
  rw [MM_eq]; simp [ce]

theorem mem_ce_cases {c : ℕ × ℕ} (hc : c ∈ ce G) :
    c = (0, 1) ∨ ∃ e ∈ goodEdges G, c = (vcoord G e.1, vcoord G e.2) := by
  simp only [ce, List.mem_cons, List.mem_map] at hc
  rcases hc with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, he, rfl⟩

theorem cg_mem_ce {p : ℕ} (hp : p < MM r G) : cg r G p ∈ ce G := by
  rw [cg_eq]
  have : p / (r + 1) < (ce G).length := by
    rw [MM_eq] at hp
    exact Nat.div_lt_of_lt_mul hp
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem _

theorem vcoord_lt {u : ℕ} (hu : u ∈ G.vertices) : vcoord G u < VW G := by
  have := List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 hu)
  simp only [vcoord, VW]; omega

theorem ce_prop {c : ℕ × ℕ} (hc : c ∈ ce G) : c.1 < VW G ∧ c.2 < VW G ∧ c.1 ≠ c.2 := by
  rcases mem_ce_cases G hc with rfl | ⟨e, he, rfl⟩
  · simp [VW]; omega
  · rw [mem_goodEdges] at he
    refine ⟨vcoord_lt G he.2.1, vcoord_lt G he.2.2.1, ?_⟩
    simp only [vcoord, ne_eq, Nat.add_left_cancel_iff]
    rw [List.idxOf_inj (Graph.mem_distinctVertices.2 he.2.1)]
    exact he.2.2.2

theorem mem_zipIdx_slots {q : Slot × ℕ} :
    q ∈ (slots r G).zipIdx ↔ q.2 < MM r G ∧ q.1 = partsOf (VW G) (cg r G q.2) := by
  rw [List.mem_zipIdx_iff_getElem?, slots_eq, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨c, hc, hq⟩ := Option.map_eq_some_iff.1 h
    have hlt : q.2 < MM r G := (List.getElem?_eq_some_iff.1 hc).1
    refine ⟨hlt, ?_⟩
    rw [← hq, cg, List.getD_eq_getElem?_getD, hc]
    rfl
  · rintro ⟨hlt, hq⟩
    rw [List.getElem?_eq_getElem hlt, hq, cg, List.getD_eq_getElem _ _ hlt]
    rfl

theorem mem_negList {l : List Bool} :
    l ∈ negList r G ↔ ∃ p < MM r G,
      l = onehot (MM r G) p ++ vp (VW G) {(cg r G p).1, (cg r G p).2} := by
  simp only [negList, List.mem_reverse, negCore, lenZip, List.mem_map, length_slots]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hlt, hq1⟩ := (mem_zipIdx_slots r G).1 hq
    exact ⟨q.2, hlt, by rw [hq1]; rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(partsOf (VW G) (cg r G p), p), (mem_zipIdx_slots r G).2 ⟨hp, rfl⟩, rfl⟩

theorem mem_posList {l : List Bool} :
    l ∈ posList r G ↔ ∃ p < MM r G,
      l = onehot (MM r G) p ++ vp (VW G) {(cg r G p).1} ∨
      l = onehot (MM r G) p ++ vp (VW G) {(cg r G p).2} := by
  simp only [posList, List.mem_reverse, posCore, lenZip, List.mem_flatMap, mem_desc2,
    length_slots]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hlt, hq1⟩ := (mem_zipIdx_slots r G).1 hq
    exact ⟨q.2, hlt, by rw [hq1] at h; exact h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨(partsOf (VW G) (cg r G p), p), (mem_zipIdx_slots r G).2 ⟨hp, rfl⟩, h⟩

theorem length_slotvec {p : ℕ} (hp : p < MM r G) (S : Finset ℕ) :
    (onehot (MM r G) p ++ vp (VW G) S).length = dimN r G := by
  rw [List.length_append, length_onehot _ _ hp, length_vp, dimN_eq]

theorem length_of_mem_negList {l : List Bool} (hl : l ∈ negList r G) : l.length = dimN r G := by
  obtain ⟨p, hp, rfl⟩ := (mem_negList r G).1 hl
  exact length_slotvec r G hp _

theorem length_of_mem_posList {l : List Bool} (hl : l ∈ posList r G) : l.length = dimN r G := by
  obtain ⟨p, hp, rfl | rfl⟩ := (mem_posList r G).1 hl <;> exact length_slotvec r G hp _

theorem pairwise_negList : (negList r G).Pairwise (· < ·) := by
  rw [negList, List.pairwise_reverse, negCore, lenZip, List.pairwise_map]
  exact (pairwise_zipIdx _ 0).imp fun h => onehot_lt _ _ _ h _ _

theorem vp_ne {V a b : ℕ} (ha : a < V) (hab : a ≠ b) : vp V {a} ≠ vp V {b} := by
  intro h
  have := congrArg (fun l => l.getD a false) h
  simp only [getD_vp _ _ _ ha, Finset.mem_singleton] at this
  simp [hab] at this

theorem pairwise_posList : (posList r G).Pairwise (· < ·) := by
  rw [posList, List.pairwise_reverse, posCore, lenZip, List.pairwise_flatMap]
  refine ⟨fun q hq => pairwise_desc2 ?_, ?_⟩
  · obtain ⟨hlt, hq1⟩ := (mem_zipIdx_slots r G).1 hq
    rw [hq1]
    have := ce_prop G (cg_mem_ce r G hlt)
    simp only [partsOf]
    intro h
    exact vp_ne this.1 this.2.2 (List.append_cancel_left h)
  · refine (pairwise_zipIdx _ 0).imp fun h x hx y hy => ?_
    rw [mem_desc2] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact onehot_lt _ _ _ h _ _

end Slots

/-! ### The instance -/

/-- A bit list read as a vector of `{0,1}^N`. -/
def toVec (N : ℕ) (l : List Bool) : Fin N → Bool := fun i => l.getD i false

theorem bits_toVec {N : ℕ} {l : List Bool} (h : l.length = N) : Spec.bits (toVec N l) = l := by
  subst h
  apply List.ext_getElem (by simp [Spec.bits])
  intro i h1 h2
  simp [Spec.bits, toVec, List.getElem?_eq_getElem h2]

/-- The reduction. -/
def inst (r : ℕ) (x : VertexCoverInstance) : Problem.Instance where
  n := dimN r x.graph
  pos := ((posList r x.graph).map (toVec _)).toFinset
  neg := ((negList r x.graph).map (toVec _)).toFinset
  x := fun _ => false
  ℓ := target x

theorem sortedVecs_eq {N : ℕ} (L : List (List Bool)) (hlen : ∀ l ∈ L, l.length = N)
    (hs : L.Pairwise (· < ·)) : Spec.sortedVecs ((L.map (toVec N)).toFinset) = L := by
  unfold Spec.sortedVecs
  have : ((L.map (toVec N)).toFinset.image Spec.bits) = L.toFinset := by
    have hm : (L.map (toVec N)).toFinset = L.toFinset.image (toVec N) := by ext; simp
    rw [hm, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := L.toFinset)]
    apply Finset.image_congr
    intro l hl
    exact bits_toVec (hlen l (List.mem_toFinset.1 hl))
  rw [this]
  exact (List.toFinset_sort (· ≤ ·) (hs.imp ne_of_lt)).2 (hs.imp le_of_lt)

theorem toRaw_inst (r : ℕ) (x : VertexCoverInstance) : Spec.toRaw (inst r x) = rawOf r x := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · exact sortedVecs_eq _ (fun l hl => length_of_mem_posList r _ hl) (pairwise_posList r _)
  · exact sortedVecs_eq _ (fun l hl => length_of_mem_negList r _ hl) (pairwise_negList r _)
  · show Spec.bits (fun _ : Fin (dimN r x.graph) => false) = List.replicate (dimN r x.graph) false
    exact List.ofFn_const _ _

theorem enc_inst (r : ℕ) (x : VertexCoverInstance) :
    Spec.enc (inst r x) = Spec.encRaw (rawOf r x) := by
  rw [← toRaw_inst]; rfl

/-! ### The slot structure of the instance -/

section SlotStructure

variable (r : ℕ) (G : Graph)

theorem dimN_pos : 0 < dimN r G := by rw [dimN_eq, VW]; omega

/-- A coordinate given by a natural number. -/
def fn (a : ℕ) : Fin (dimN r G) := ⟨a % dimN r G, Nat.mod_lt _ (dimN_pos r G)⟩

theorem fn_val {a : ℕ} (ha : a < dimN r G) : (fn r G a).val = a := Nat.mod_eq_of_lt ha

theorem cg_lt {p : ℕ} (hp : p < MM r G) :
    MM r G + (cg r G p).1 < dimN r G ∧ MM r G + (cg r G p).2 < dimN r G := by
  have := ce_prop G (cg_mem_ce r G hp)
  rw [dimN_eq]; omega

/-- The slot structure: slot `p < M` carries the edge `cg p`, shifted past the slots. -/
def slotsOf : Slots (dimN r G) r where
  P := Finset.univ.filter fun i : Fin (dimN r G) => i.val < MM r G
  α p := fn r G (MM r G + (cg r G p.val).1)
  β p := fn r G (MM r G + (cg r G p.val).2)
  hα p hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [fn_val _ _ (cg_lt r G hp).1]; omega
  hβ p hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [fn_val _ _ (cg_lt r G hp).2]; omega
  hαβ p hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    intro h
    have h' := congrArg Fin.val h
    rw [fn_val _ _ (cg_lt r G hp).1, fn_val _ _ (cg_lt r G hp).2] at h'
    exact (ce_prop G (cg_mem_ce r G hp)).2.2 (by omega)
  hmult p hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    set b := p.val / (r + 1) * (r + 1)
    have hb : b + r < MM r G := by
      have h1 : p.val / (r + 1) < (ce G).length := by
        rw [MM_eq] at hp; exact Nat.div_lt_of_lt_mul hp
      have h2 : (p.val / (r + 1) + 1) * (r + 1) ≤ MM r G := by
        rw [MM_eq, Nat.mul_comm (r + 1)]; exact Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul] at h2; omega
    have hN : MM r G ≤ dimN r G := by rw [dimN_eq]; omega
    let g : Fin (r + 1) → Fin (dimN r G) := fun j => ⟨b + j.val, by omega⟩
    have hg : Function.Injective g := by
      intro i j h; simp only [g, Fin.mk.injEq, Nat.add_left_cancel_iff] at h; exact Fin.ext h
    calc r + 1 = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg]; simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        have hcg : cg r G (b + j.val) = cg r G p.val := by
          rw [cg_eq, cg_eq]
          congr 1
          have := j.isLt
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this,
            Nat.zero_add]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        refine ⟨by have := j.isLt; omega, ?_, ?_⟩ <;> rw [hcg]
  hne := ⟨⟨0, by have := le_MM r G; rw [dimN_eq]; omega⟩, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := le_MM r G; omega⟩

theorem toVec_slotvec {p : ℕ} (hp : p < MM r G) (S : Finset ℕ) :
    toVec (dimN r G) (onehot (MM r G) p ++ vp (VW G) S) =
      fun i => decide (i.val = p ∨ (MM r G ≤ i.val ∧ i.val - MM r G ∈ S)) := by
  funext i
  have hi : i.val < MM r G + VW G := by rw [← dimN_eq]; exact i.isLt
  simp only [toVec]
  rw [getD_onehot_append _ _ _ _ hp _ hi]

theorem toVec_eq_ind {p : ℕ} (hp : p < MM r G) (S : Finset ℕ) (T : Finset (Fin (dimN r G)))
    (hT : ∀ i : Fin (dimN r G), i ∈ T ↔ (i.val = p ∨ (MM r G ≤ i.val ∧ i.val - MM r G ∈ S))) :
    toVec (dimN r G) (onehot (MM r G) p ++ vp (VW G) S) = ind T := by
  rw [toVec_slotvec r G hp]
  funext i
  simp only [ind, hT]

theorem fn_eq_iff {i : Fin (dimN r G)} {a : ℕ} (ha : a < dimN r G) : i = fn r G a ↔ i.val = a := by
  rw [Fin.ext_iff, fn_val r G ha]

theorem neg_slot {p : Fin (dimN r G)} (hp : p.val < MM r G) :
    ind {p, (slotsOf r G).α p, (slotsOf r G).β p} =
      toVec (dimN r G) (onehot (MM r G) p ++ vp (VW G) {(cg r G p).1, (cg r G p).2}) := by
  obtain ⟨h1, h2⟩ := cg_lt r G hp
  refine (toVec_eq_ind r G hp _ _ fun i => ?_).symm
  simp only [slotsOf, Finset.mem_insert, Finset.mem_singleton, fn_eq_iff r G h1,
    fn_eq_iff r G h2, Fin.ext_iff]
  omega

theorem pos_slot₁ {p : Fin (dimN r G)} (hp : p.val < MM r G) :
    ind {p, (slotsOf r G).α p} =
      toVec (dimN r G) (onehot (MM r G) p ++ vp (VW G) {(cg r G p).1}) := by
  obtain ⟨h1, h2⟩ := cg_lt r G hp
  refine (toVec_eq_ind r G hp _ _ fun i => ?_).symm
  simp only [slotsOf, Finset.mem_insert, Finset.mem_singleton, fn_eq_iff r G h1, Fin.ext_iff]
  omega

theorem pos_slot₂ {p : Fin (dimN r G)} (hp : p.val < MM r G) :
    ind {p, (slotsOf r G).β p} =
      toVec (dimN r G) (onehot (MM r G) p ++ vp (VW G) {(cg r G p).2}) := by
  obtain ⟨h1, h2⟩ := cg_lt r G hp
  refine (toVec_eq_ind r G hp _ _ fun i => ?_).symm
  simp only [slotsOf, Finset.mem_insert, Finset.mem_singleton, fn_eq_iff r G h2, Fin.ext_iff]
  omega

theorem MM_le : MM r G ≤ dimN r G := by rw [dimN_eq]; omega

theorem negs_eq : ((negList r G).map (toVec (dimN r G))).toFinset = (slotsOf r G).negs := by
  ext v
  rw [List.mem_toFinset, List.mem_map, Slots.negs, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_negList r _).1 hl
    refine ⟨⟨p, by have := MM_le r G; omega⟩, ?_, neg_slot r _ hp⟩
    simp [slotsOf, hp]
  · rintro ⟨p, hp, rfl⟩
    simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨_, (mem_negList r _).2 ⟨p.val, hp, rfl⟩, (neg_slot r _ hp).symm⟩

theorem poss_eq : ((posList r G).map (toVec (dimN r G))).toFinset = (slotsOf r G).poss := by
  ext v
  rw [List.mem_toFinset, List.mem_map, Slots.poss, Finset.mem_union, Finset.mem_image,
    Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨p, hp, rfl | rfl⟩ := (mem_posList r _).1 hl
    · refine Or.inl ⟨⟨p, by have := MM_le r G; omega⟩, ?_, pos_slot₁ r _ hp⟩
      simp [slotsOf, hp]
    · refine Or.inr ⟨⟨p, by have := MM_le r G; omega⟩, ?_, pos_slot₂ r _ hp⟩
      simp [slotsOf, hp]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;>
      simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    · exact ⟨_, (mem_posList r _).2 ⟨p.val, hp, Or.inl rfl⟩, (pos_slot₁ r _ hp).symm⟩
    · exact ⟨_, (mem_posList r _).2 ⟨p.val, hp, Or.inr rfl⟩, (pos_slot₂ r _ hp).symm⟩

theorem inst_neg (x : VertexCoverInstance) : (inst r x).neg = (slotsOf r x.graph).negs :=
  negs_eq r x.graph

theorem inst_pos (x : VertexCoverInstance) : (inst r x).pos = (slotsOf r x.graph).poss :=
  poss_eq r x.graph

end SlotStructure

end Proof
