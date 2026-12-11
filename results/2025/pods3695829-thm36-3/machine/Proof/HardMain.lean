import Proof.HardFwd

open Cslib.Complexity Problem

namespace ProofAux

variable {G : Graph}

theorem mem_edgeFacts {f : Fact} : f ∈ edgeFacts G ↔ ∃ i < G.edges.length, f = EF G i := by
  simp only [edgeFacts, List.mem_map]
  constructor
  · rintro ⟨⟨⟨u, v⟩, i⟩, hm, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    have hi : i < G.edges.length := by
      by_contra h; simp at hm; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi] at hm
    simp only [Option.some.injEq] at hm
    simp [EF, List.getElem?_eq_getElem hi, hm]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(G.edges[i], i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    · simp [EF, List.getElem?_eq_getElem hi]

theorem mem_dbList {f : Fact} : f ∈ dbList G ↔
    f = firstF ∨ (∃ v ∈ G.vertices, f = nodeF v) ∨ ∃ i < G.edges.length, f = EF G i := by
  simp only [dbList, List.mem_cons, List.mem_append, nodeFacts, List.mem_map, mem_edgeFacts]
  constructor
  · rintro (h | ⟨v, hv, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨v, hv, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr h)

theorem mem_bagList {q : Fact × ℕ} : q ∈ bagList G ↔
    q = (firstF, 1) ∨ (∃ v ∈ G.vertices, q = (nodeF v, 1)) ∨
      ∃ i < G.edges.length, q = (EF G i, 2) := by
  simp only [bagList, List.mem_cons, List.mem_append, nodeFacts, List.map_map, List.mem_map,
    Function.comp_def]
  constructor
  · rintro (h | ⟨v, hv, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_edgeFacts.1 hf
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (h | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨EF G i, mem_edgeFacts.2 ⟨i, hi, rfl⟩, rfl⟩)

theorem isExt (p : ℕ) (hp : 2 ≤ p ∧ p ≤ 4) : IsExtensional hamProg p := by
  unfold IsExtensional OccursIn IsIntensional
  obtain ⟨h1, h2⟩ := hp
  interval_cases p <;> decide

theorem red_wellFormed (hv : G.vertices ≠ []) : WellFormedInput hamQ (red G) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro f hf
    simp only [red, List.mem_toFinset] at hf
    rcases mem_dbList.1 hf with rfl | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact ⟨isExt _ (by simp [firstF]), by simp [firstF, hamQ, hamAr]⟩
    · exact ⟨isExt _ (by simp [nodeF]), by simp [nodeF, hamQ, hamAr]⟩
    · exact ⟨isExt _ (by simp [EF, edgeF]), by simp [EF, edgeF, hamQ, hamAr]⟩
  · intro c hc
    simp only [red, List.mem_singleton] at hc
    subst hc
    have hmem : G.vertices.headD 0 ∈ G.vertices := by
      cases h : G.vertices with
      | nil => exact absurd h hv
      | cons a l => simp
    exact inDom_of_mem (nodeF_mem_db hmem) (by simp [nodeF])
  · intro q hq
    simp only [red, List.mem_toFinset] at hq
    rcases mem_bagList.1 hq with rfl | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨firstF_mem_db, le_rfl⟩
    · exact ⟨nodeF_mem_db hv, le_rfl⟩
    · exact ⟨EF_mem_db hi, by norm_num⟩
  · intro α k k' h1 h2
    simp only [red, List.mem_toFinset] at h1 h2
    rcases mem_bagList.1 h1 with h1 | ⟨v, _, h1⟩ | ⟨i, _, h1⟩ <;>
    rcases mem_bagList.1 h2 with h2 | ⟨v', _, h2⟩ | ⟨i', _, h2⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 <;>
    first
    | omega
    | (exfalso; rw [h1.1] at h2; first
        | exact EF_ne_firstF _ h2.1.symm | exact EF_ne_firstF _ h2.1
        | exact EF_ne_nodeF _ _ h2.1.symm | exact EF_ne_nodeF _ _ h2.1
        | exact nodeF_ne_firstF _ h2.1.symm | exact nodeF_ne_firstF _ h2.1)

theorem exists_bag_of_mem_db {α : Fact} (h : α ∈ DB G) : ∃ k, (α, k) ∈ (red G).bag := by
  simp only [DB, List.mem_toFinset] at h
  simp only [red, List.mem_toFinset]
  rcases mem_dbList.1 h with rfl | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨1, mem_bagList.2 (Or.inl rfl)⟩
  · exact ⟨1, mem_bagList.2 (Or.inr (Or.inl ⟨v, hv, rfl⟩))⟩
  · exact ⟨2, mem_bagList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩


theorem red_yes_of_mem (hG : G ∈ DirHamCycle) : IsYes hamQ (red G) := by
  obtain ⟨p, hnd, hmem, hne, hch⟩ := hG
  have hvne : G.vertices ≠ [] := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hne
    intro h; have := (hmem a).1 ha; rw [h] at this; simp at this
  set vs := G.vertices.headD 0 with hvs_def
  have hvs : vs ∈ G.vertices := by
    cases h : G.vertices with
    | nil => exact absurd h hvne
    | cons a l => simp [hvs_def, h]
  obtain ⟨s, t, hp⟩ := List.append_of_mem ((hmem vs).2 hvs)
  set rest := t ++ s with hrest
  have hrot : p ~r (vs :: rest) := by
    rw [hp, hrest, ← List.cons_append]; exact List.isRotated_append
  have hcyc : Cycle.Chain (fun a b => (a, b) ∈ G.edges) (↑(vs :: rest) : Cycle ℕ) := by
    rw [← Cycle.coe_eq_coe.2 hrot]; exact hch
  rw [Cycle.chain_coe_cons] at hcyc
  have hnd' : (vs :: rest).Nodup := hrot.nodup_iff.1 hnd
  have hmem' : ∀ v, v ∈ vs :: rest ↔ v ∈ G.vertices := fun v => (hrot.perm.mem_iff).symm.trans (hmem v)
  set xs := (vs :: rest).reverse with hxs
  have hxsne : xs ≠ [] := by simp [hxs]
  have hchain : List.IsChain (fun a b => (b, a) ∈ G.edges) (vs :: xs) := by
    have : vs :: xs = (vs :: (rest ++ [vs])).reverse := by simp [hxs]
    rw [this, List.isChain_reverse]; exact hcyc
  have hxsmem : ∀ x ∈ xs, x ∈ G.vertices := fun x hx => (hmem' x).1 (by rw [hxs, List.mem_reverse] at hx; exact hx)
  have hdrop : xs.dropLast = rest.reverse := by simp [hxs]
  have hnd2 : (vs :: xs.dropLast).Nodup := by
    rw [hdrop]
    exact (List.reverse_perm rest).symm.cons vs |>.nodup_iff.1 hnd' |> fun h => by
      simpa using ((List.perm_cons vs).2 (List.reverse_perm rest)).nodup_iff.2 hnd'
  have hxsnd : xs.Nodup := by rw [hxs]; exact List.nodup_reverse.2 hnd'
  set U := pathIdx G xs vs with hU
  have hUnd : U.Nodup := nodup_pathIdx hxsnd hchain
  have hT := pathTree_proof U xs vs hxsne hchain hxsmem hvs
  have hperm := leaves_pathTree G U xs vs hxsne
  refine ⟨red_wellFormed hvne, pathTree G U xs vs, ?_, hT, nonRec_pathTree G U xs vs hxsne hnd2,
    ?_, ?_⟩
  · rw [label_pathTree G U xs vs hxsne]; rfl
  · intro α k hk
    simp only [red, List.mem_toFinset] at hk
    rw [hperm.count_eq, List.count_append, List.count_append]
    rcases mem_bagList.1 hk with h | ⟨v, hv, h⟩ | ⟨i, hi, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · rw [List.count_eq_zero.2 (by simp [EF_ne_firstF]),
        List.count_eq_zero.2 (by simp [nodeF_ne_firstF]), count_markLeaves_firstF]
    · rw [List.count_eq_zero.2 (by simp [EF_ne_nodeF]), count_markLeaves_nodeF,
        List.count_map_of_injective _ _ nodeF_inj,
        List.count_eq_one_of_mem hxsnd (by rw [hxs, List.mem_reverse]; exact (hmem' v).2 hv)]
    · rw [List.count_map_of_injective _ _ (fun a b h => EF_inj h), hUnd.count,
        List.count_eq_zero.2 (by simp only [List.mem_map, not_exists, not_and]; exact fun x _ h => EF_ne_nodeF i x h.symm),
        count_markLeaves_EF]
      simp only [hi, ite_true]
      split_ifs <;> rfl
  · intro α hα
    rw [List.count_eq_zero]
    intro hl
    obtain ⟨k, hk⟩ := exists_bag_of_mem_db (mem_leaves_of_isProofTree hT α hl)
    exact hα k hk

end ProofAux
