import Proof.Walks

/-!
# Proof of Proposition 4.11
-/

namespace Proof

open Problem (PreGadget CDom IsWalk walkLabel matchHypergraph CondenseStep IsCondensationOf
  IsOddPath Satisfies IsYes)
open Cslib.Complexity Turing.MultiTapeTM

/-! ### Gadgets exclude the empty word and the word `a` -/

section GadgetWords

variable {α : Type}

theorem empty_mem_of_cond {H H' : Problem.Hypergraph α} (h : IsCondensationOf H' H)
    (h0 : ∅ ∈ H.E) : ∅ ∈ H'.E := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    cases hs with
    | edgeDom e e' he he' hne hsub =>
      refine ⟨ih, fun h => hne ?_⟩
      have h' : e' = ∅ := (Set.mem_singleton_iff.1 h).symm
      subst h'
      exact Set.subset_empty_iff.1 hsub
    | nodeDom v v' _ _ _ _ => exact ⟨∅, ih, by simp⟩

theorem single_mem_of_cond {H H' : Problem.Hypergraph α} (F : α) (h : IsCondensationOf H' H)
    (hF : F ∈ H'.V) (h0 : ∅ ∈ H.E ∨ {F} ∈ H.E) : ∅ ∈ H'.E ∨ {F} ∈ H'.E := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    have ih := ih (hs.V_subset hF)
    cases hs with
    | edgeDom e e' he he' hne hsub =>
      rcases ih with ih | ih
      · left
        refine ⟨ih, fun h => hne ?_⟩
        have h' : e' = ∅ := (Set.mem_singleton_iff.1 h).symm
        subst h'
        exact Set.subset_empty_iff.1 hsub
      · by_cases hF' : {F} = e'
        · subst hF'
          left
          rcases Set.subset_singleton_iff_eq.1 hsub with rfl | rfl
          · refine ⟨he, fun h => ?_⟩
            have : (∅ : Set α) = {F} := h
            exact (Set.singleton_ne_empty F) this.symm
          · exact absurd rfl hne
        · exact Or.inr ⟨ih, hF'⟩
    | nodeDom v v' _ _ _ _ =>
      have hFv : F ≠ v := fun e => hF.2 e
      rcases ih with ih | ih
      · exact Or.inl ⟨∅, ih, by simp⟩
      · refine Or.inr ⟨{F}, ih, ?_⟩
        ext x
        simp only [Set.mem_diff, Set.mem_singleton_iff]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hFv⟩

theorem oddPath_no_small {H : Problem.Hypergraph α} {u v : α} (h : IsOddPath H u v) :
    ∅ ∉ H.E ∧ ∀ F, {F} ∉ H.E := by
  obtain ⟨_, _, w, hnd, _, _, _, _, hE⟩ := h
  rw [hE]
  constructor
  · rintro ⟨i, hi, he⟩
    have : w[i] ∈ ({w[i], w[i + 1]} : Set α) := Or.inl rfl
    rw [← he] at this
    exact this
  · rintro F ⟨i, hi, he⟩
    have h1 : w[i] ∈ ({F} : Set α) := by rw [he]; exact Or.inl rfl
    have h2 : w[i + 1] ∈ ({F} : Set α) := by rw [he]; exact Or.inr rfl
    have := (hnd.getElem_inj_iff (i := i) (j := i + 1)).1 (h1.trans h2.symm)
    omega

end GadgetWords

variable {n : ℕ}

theorem gadget_words {L : Set (List (Fin n))} {Γ : PreGadget n} (hg : Problem.IsGadget L Γ) :
    [] ∉ L ∧ [Γ.a] ∉ L := by
  obtain ⟨_, H', hc, hodd⟩ := hg
  have hsmall := oddPath_no_small hodd
  constructor
  · intro hL
    refine hsmall.1 (empty_mem_of_cond hc ⟨[], isWalk_nil _, hL, by simp⟩)
  · intro hL
    have h0 : {Γ.fIn} ∈ (matchHypergraph L Γ.completion).E :=
      ⟨[Γ.fIn], isWalk_singleton.2 (fIn_mem Γ), hL, by ext; simp⟩
    rcases single_mem_of_cond Γ.fIn hc hodd.1 (Or.inr h0) with h | h
    · exact hsmall.1 h
    · exact hsmall.2 _ h

theorem good_match (L : Set (List (Fin n))) (Γ : PreGadget n) :
    Good Γ.completion (matchHypergraph L Γ.completion) := by
  refine ⟨le_rfl, ?_⟩
  rintro _ ⟨w, hw, _, rfl⟩ e he
  exact hw.1 e he

/-! ### Resilience as hitting sets of the hypergraph of matches -/

theorem isYes_iff_hit (q : Problem.Param) (I : Problem.Instance)
    (hlab : ∀ f ∈ I.facts, f.2.1 < q.n) :
    IsYes q I ↔ Hit (matchHypergraph ((List.map Fin.val) '' q.L) (↑I.facts : Set (ℕ × ℕ × ℕ))) I.k := by
  classical
  unfold IsYes Hit
  refine (and_iff_right hlab).trans ?_
  constructor
  · rintro ⟨X, hX, hk, hns⟩
    refine ⟨X, Finset.coe_subset.2 hX, ?_, hk⟩
    rintro _ ⟨w, hw, hl, rfl⟩
    by_contra hcon
    push Not at hcon
    refine hns ⟨w, ⟨fun e he => ?_, hw.2⟩, hl⟩
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe]
    exact ⟨hw.1 e he, fun h => hcon e h he⟩
  · rintro ⟨X, hX, hhit, hk⟩
    refine ⟨X, Finset.coe_subset.1 hX, hk, ?_⟩
    rintro ⟨w, hw, hl⟩
    have hw' : IsWalk (↑I.facts : Set _) w :=
      ⟨fun e he => by
        have := hw.1 e he
        simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at this
        exact this.1, hw.2⟩
    obtain ⟨y, hy, hyw⟩ := hhit _ ⟨w, hw', hl, rfl⟩
    have := hw.1 y hyw
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at this
    exact this.2 hy

/-! ### Assembly -/

theorem mem_goodEdges_iff_edgeAt {G : Graph} {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ ∃ i < (goodEdges G).length, edgeAt G i = e := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    exact ⟨i, hi, by simp [edgeAt, List.getElem?_eq_getElem hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact edgeAt_mem hi

theorem cover_iff (G : Graph) (k : ℕ) :
    (∃ S : Finset ℕ, S ⊆ G.vertices.toFinset ∧
      (∀ i < (goodEdges G).length, (edgeAt G i).1 ∈ S ∨ (edgeAt G i).2 ∈ S) ∧ S.card ≤ k) ↔
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k := by
  constructor
  · rintro ⟨S, hSU, hS, hk⟩
    refine ⟨S, fun v hv => List.mem_toFinset.1 (hSU hv), fun u hu v hv huv => ?_, hk⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    rcases huv with ⟨hne, h | h⟩
    · obtain ⟨i, hi, he⟩ := mem_goodEdges_iff_edgeAt.1
        (mem_goodEdges.2 ⟨h, hu, hv, hne⟩)
      have := hS i hi
      rw [he] at this
      exact this
    · obtain ⟨i, hi, he⟩ := mem_goodEdges_iff_edgeAt.1
        (mem_goodEdges.2 ⟨h, hv, hu, fun e => hne e.symm⟩)
      have := hS i hi
      rw [he] at this
      exact this.symm
  · rintro ⟨S, hSV, hS, hk⟩
    refine ⟨S, fun v hv => List.mem_toFinset.2 (hSV v hv), fun i hi => ?_, hk⟩
    have he := mem_goodEdges.1 (edgeAt_mem hi)
    exact hS _ he.2.1 _ he.2.2.1 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨he.2.2.2, Or.inl he.1⟩)

theorem vfact_injective (a : ℕ) : Function.Injective (vfact a) := by
  intro u u' h
  simp only [vfact, Prod.mk.injEq] at h
  omega

theorem main_reduction (q : Problem.Param) :
    PolyTimeReducible encVertexCoverInstance Spec.enc VertexCover {i | IsYes q i} := by
  classical
  obtain ⟨Γ, hg⟩ := q.hasGadget
  have hgw := gadget_words hg
  obtain ⟨hΓ, H', hc, hodd⟩ := hg
  obtain ⟨hFin, hFout, w, hnd, ⟨m', hm'⟩, hhead, hlast, hwV, hE⟩ := hodd
  set m := m' with hmdef
  have hlen : w.length = 2 * m := by omega
  have hw0 : w ≠ [] := by rintro rfl; simp at hhead
  have hm : 1 ≤ m := by
    have := List.length_pos_of_ne_nil hw0
    omega
  let bad : Problem.Instance := ⟨{(0, q.n, 0)}, 0⟩
  refine ⟨redInst Γ.a.val Γ.tIn Γ.tOut (Dl Γ) (m - 1) bad,
    redInst_polyTime _ _ _ _ _ _, fun x => ?_⟩
  simp only [Set.mem_setOf_eq, redInst]
  split_ifs with hcard
  · -- too large a target
    constructor
    · intro h
      have := (mem_VertexCover_iff_exists_card_le.1 h).1
      omega
    · intro h
      have := h.1 (0, q.n, 0) (by simp [bad])
      simp at this
  · -- the encoding
    obtain ⟨G, k⟩ := x
    simp only at hcard ⊢
    set d := compData Γ G with hd
    have hvalid := compData_valid hΓ G
    have hlab : ∀ f ∈ (Xi Γ G).toFinset, f.2.1 < q.n := by
      intro f hf
      rw [List.mem_toFinset, mem_Xi hΓ G] at hf
      rcases hf with ⟨u, _, rfl⟩ | ⟨i, _, g, _, rfl⟩
      · exact Γ.a.isLt
      · exact g.2.1.isLt
    rw [isYes_iff_hit q _ hlab]
    simp only [List.coe_toFinset]
    have hfacts : {a | a ∈ factList Γ.a.val Γ.tIn Γ.tOut (Dl Γ) G} = {f | f ∈ Xi Γ G} := rfl
    rw [hfacts, match_eq_comp hΓ G q.L hgw.1 hgw.2]
    have hB : d.B ⊆ H'.V := by
      rintro x (rfl | rfl)
      · exact hFin
      · exact hFout
    rw [comp_condensation d hvalid (good_match q.L Γ) hc hB]
    -- the odd path
    let W : ℕ → CDom × Fin q.n × CDom := fun j => w.getD j Γ.fIn
    have hW : ∀ j (hj : j < w.length), W j = w[j] := fun j hj => List.getD_eq_getElem _ _ hj
    have hW0 : W 0 = Γ.fIn := by
      rw [hW 0 (by omega)]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
      exact Option.some_injective _ hhead
    have hWl : W (2 * m - 1) = Γ.fOut := by
      rw [hW _ (by omega)]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      have := Option.some_injective _ hlast
      rw [← this]
      congr 1
      omega
    have hWinj : ∀ j < 2 * m, ∀ j' < 2 * m, W j = W j' → j = j' := by
      intro j hj j' hj' h
      rw [hW j (by omega), hW j' (by omega)] at h
      exact (hnd.getElem_inj_iff).1 h
    have hPE : H'.E = {e | ∃ j, j + 1 < 2 * m ∧ e = {W j, W (j + 1)}} := by
      rw [hE]
      ext e
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by omega, by rw [hW j (by omega), hW (j + 1) hj]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by omega, by rw [hW j (by omega), hW (j + 1) (by omega)]⟩
    have hPV : ∀ j < 2 * m, W j ∈ H'.V := fun j hj => by
      rw [hW j (by omega)]
      exact hwV _ (List.getElem_mem _)
    have hint : ∀ j, 0 < j → j + 1 < 2 * m → W j ∉ d.B := by
      rintro j hj0 hj (h | h)
      · rw [← hW0] at h
        have := hWinj j (by omega) 0 (by omega) h
        omega
      · rw [← hWl] at h
        have := hWinj j (by omega) _ (by omega) h
        omega
    have hP : Good d.C H' := condensation_good hc (good_match q.L Γ)
    have hVF : d.VF = vfact Γ.a.val '' ↑G.vertices.toFinset := by
      simp only [hd, compData, List.coe_toFinset]
    rw [show (goodEdges G).length = d.M from rfl]
    rw [path_cover d hvalid H' hP m hm W hWinj hPE hPV hint (vfact Γ.a.val)
      (vfact_injective _) G.vertices.toFinset hVF (fun i => (edgeAt G i).1) (fun i => (edgeAt G i).2)
      (fun i _ => by rw [hW0]; exact phiC_fIn hΓ _ _ _)
      (fun i _ => by rw [hWl]; exact phiC_fOut hΓ _ _ _)
      (fun i hi => List.mem_toFinset.2 (mem_goodEdges.1 (edgeAt_mem hi)).2.1)
      (fun i hi => List.mem_toFinset.2 (mem_goodEdges.1 (edgeAt_mem hi)).2.2.1) k]
    rw [mem_VertexCover_iff_exists_card_le_mk, ← cover_iff G k]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩

end Proof
