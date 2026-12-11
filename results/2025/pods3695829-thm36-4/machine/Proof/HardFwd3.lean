import Proof.HardFwd2

/-! # A Hamiltonian cycle gives a yes-instance -/

set_option linter.unusedSimpArgs false

namespace Proof.Hard
open Problem Problem.PTree Cslib.Complexity

theorem pairs_edges {G : Graph} : ∀ (xs : List ℕ) (y : ℕ),
    List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) → ∀ e ∈ xs.zip (y :: xs), e ∈ G.edges
  | [], _, _ => by simp
  | x :: xs, y, h => by
    rw [List.zip_cons_cons]
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact (List.isChain_cons_cons.1 h).1
    · exact pairs_edges xs x (List.isChain_cons_cons.1 h).2 e he

theorem vstar_mem {G : Graph} (h : G.vertices ≠ []) : vstar G ∈ G.vertices := by
  unfold vstar
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil h
  rw [hal]; simp

theorem rotate_data {G : Graph} (hG : G ∈ DirHamCycle) :
    ∃ xs : List ℕ, xs ≠ [] ∧ xs.Nodup ∧ (∀ v, v ∈ xs ↔ v ∈ G.vertices) ∧
      List.IsChain (fun a b => (b, a) ∈ G.edges) (vstar G :: xs) ∧
      (vstar G :: xs.dropLast).Nodup ∧ vstar G ∈ G.vertices := by
  obtain ⟨p, hnd, hmem, hne, hch⟩ := hG
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil p hne
  have hw : vstar G ∈ G.vertices := vstar_mem (List.ne_nil_of_mem ((hmem v0).1 hv0))
  set w := vstar G
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ((hmem w).2 hw)
  have hcyc : ((s ++ w :: t : List ℕ) : Cycle ℕ) = ((w :: (t ++ s) : List ℕ) : Cycle ℕ) := by
    rw [Cycle.coe_eq_coe]
    have := List.isRotated_append (l := s) (l' := w :: t)
    simpa using this
  rw [hcyc, Cycle.chain_coe_cons] at hch
  have hperm : (s ++ w :: t).Perm ((t ++ s).reverse ++ [w]) := by
    simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil,
      List.count_reverse]
    intro a; omega
  refine ⟨(t ++ s).reverse ++ [w], by simp, hperm.nodup_iff.1 hnd, fun v => ?_, ?_, ?_, hw⟩
  · rw [← hmem]; exact hperm.mem_iff.symm
  · have := (List.isChain_reverse (R := fun a b => (b, a) ∈ G.edges)).2 hch
    simpa using this
  · rw [List.dropLast_concat]
    have hp2 : (s ++ w :: t).Perm (w :: (t ++ s).reverse) := by
      simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil,
        List.count_reverse]
      intro a; omega
    exact hp2.nodup_iff.1 hnd

theorem sum_range_single (f : ℕ → ℕ) (j : ℕ) (hf : ∀ i, i ≠ j → f i = 0) :
    ∀ m, j < m → ((List.range m).map f).sum = f j
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hj : j < m
    · rw [sum_range_single f j hf m hj, List.map_singleton, List.sum_singleton,
        hf m (by omega), Nat.add_zero]
    · have hjm : j = m := by omega
      subst hjm
      rw [List.sum_eq_zero (fun n hn => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
        exact hf i (by rw [List.mem_range] at hi; omega))]
      simp

theorem ej_injective (G : Graph) {i i' : ℕ} (h : ej G i = ej G i') : i = i' := by
  simp only [ej, Fact.mk.injEq, List.cons.injEq, true_and] at h
  omega

theorem raw_ej {G : Graph} {j : ℕ} (hj : j < G.edges.length) :
    raw (ej G j) = eFact G.edges.length (G.edges[j], j) := by
  simp [raw, ej, eFact, List.getElem?_eq_getElem hj]

theorem bag_k {G : Graph} {r : RFact} {k : ℕ} (h : (r, k) ∈ bagRaw G) :
    k = if r.1 = 1 then 2 else 1 := by
  rcases mem_bagRaw.1 h with ⟨rfl, rfl⟩ | ⟨v, -, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;> simp [eFact]

theorem valid_reduce {G : Graph} (c : Case) (hw : vstar G ∈ G.vertices) :
    ValidInput (param c).query (reduce G) := by
  refine ⟨fun f hf => ?_, ?_, ?_, fun p hp => ?_, fun p hp q hq he => ?_⟩
  · rw [mem_db, mem_dbRaw] at hf
    obtain ⟨P, l⟩ := f
    simp only [raw, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨v, -, rfl, rfl⟩ | ⟨j, hj, hj'⟩
    · exact factOverEdb_of (by norm_num) rfl
    · exact factOverEdb_of (by norm_num) rfl
    · simp only [eFact, Prod.mk.injEq] at hj'
      obtain ⟨rfl, rfl⟩ := hj'
      exact factOverEdb_of (by norm_num) rfl
  · show [vstar G].length = prog.arity 0
    rw [arity_eq 0 (by norm_num)]; rfl
  · intro c hc
    simp only [reduce, List.mem_singleton] at hc
    subst hc
    exact ⟨_, N_mem hw, by simp⟩
  · have hp' := mem_bag.1 hp
    refine ⟨?_, by rw [bag_k hp']; split <;> norm_num⟩
    rw [mem_db, mem_dbRaw]
    rcases mem_bagRaw.1 hp' with ⟨h, -⟩ | ⟨v, hv, h, -⟩ | ⟨j, hj, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, h⟩)
  · rw [bag_k (mem_bag.1 hp), bag_k (mem_bag.1 hq), he]

theorem yes_of_ham (G : Graph) (c : Case) (hG : G ∈ DirHamCycle) : IsYes (param c) (reduce G) := by
  obtain ⟨xs, hxs, hnd, hmem, hch, hnd', hw⟩ := rotate_data hG
  set w := vstar G with hwdef
  set m := G.edges.length with hm
  have hpe := pairs_edges xs w hch
  set U := (xs.zip (w :: xs)).map (fun e => edgeIdx G e.1 e.2) with hU
  set T := chainT G U w xs with hT
  have hPT : PT G T := chainT_PT xs w hxs hw (fun x hx => (hmem x).1 hx) hch
  -- the multiset of leaves
  set Z := (xs.zip (w :: xs)).map (fun e => efact G e.1 e.2) with hZ
  set Nl := xs.map (fun x => (⟨2, [x]⟩ : Fact)) with hNl
  set F := (List.range m).flatMap (fun i => if i ∈ U then [ej G i] else [ej G i, ej G i]) with hF
  have hcount : ∀ α, T.leafCount α = Z.count α + Nl.count α + ((⟨4, [1]⟩ : Fact) :: F).count α := by
    intro α
    have h1 := (chainT_leaves G U xs w hxs).count_eq α
    have h2 := (markT_leaves G U m).count_eq α
    simp only [List.count_append] at h1
    rw [leafCount, h1, h2]
  have hZU : Z = U.map (ej G) := by
    simp only [hZ, hU, List.map_map]
    apply List.map_congr_left
    intro e he
    exact efact_eq_ej (hpe e he)
  have hUnd : U.Nodup := by
    have hpnd : (xs.zip (w :: xs)).Nodup := by
      have : (xs.zip (w :: xs)).map Prod.fst = xs := List.map_fst_zip (by simp)
      have h' : ((xs.zip (w :: xs)).map Prod.fst).Nodup := by rw [this]; exact hnd
      exact List.Nodup.of_map Prod.fst h'
    refine hpnd.map_on fun e he e' he' heq => ?_
    have h1 := (edgeIdx_spec (hpe e he)).2
    have h2 := (edgeIdx_spec (hpe e' he')).2
    have : G.edges[edgeIdx G e.1 e.2]'((edgeIdx_spec (hpe e he)).1) =
        G.edges[edgeIdx G e'.1 e'.2]'((edgeIdx_spec (hpe e' he')).1) := by simp [heq]
    have h3 := h1.symm.trans (this.trans h2)
    exact Prod.ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)
  have hUm : ∀ i ∈ U, i < m := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact (edgeIdx_spec (hpe e he)).1
  have hZpred : ∀ α ∈ Z, α.pred = 1 := by
    intro α hα; rw [hZU] at hα; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hα; rfl
  have hNpred : ∀ α ∈ Nl, α.pred = 2 := by
    intro α hα; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hα; rfl
  have hFmem : ∀ α ∈ F, ∃ i < m, α = ej G i := by
    intro α hα
    obtain ⟨i, hi, hα⟩ := List.mem_flatMap.1 hα
    rw [List.mem_range] at hi
    split at hα <;> simp at hα <;> exact ⟨i, hi, by tauto⟩
  have hFpred : ∀ α ∈ F, α.pred = 1 := by
    intro α hα; obtain ⟨i, -, rfl⟩ := hFmem α hα; rfl
  have zero_of_pred : ∀ (L : List Fact) (P : ℕ), (∀ α ∈ L, α.pred = P) → ∀ β : Fact,
      β.pred ≠ P → L.count β = 0 := by
    intro L P hL β hβ
    rw [List.count_eq_zero]
    intro hmem'; exact hβ (hL β hmem')
  refine ⟨valid_reduce c hw, T, ⟨⟨chainT_label G U w xs, hPT⟩, ?_⟩, ?_, ?_⟩
  · -- unambiguity
    apply unambiguous_of_intLabels hPT
    rw [hT, chainT_int G U xs w hxs, List.nodup_append]
    refine ⟨hnd'.map (fun a b h => by simpa using h), (markT_int G U m).2, ?_⟩
    intro a ha b hb hab
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, -, rfl⟩ := (markT_int G U m).1 b hb
    simp at hab
  · -- the multiplicities of the bag
    intro p hp
    have hp' := mem_bag.1 hp
    rw [hcount]
    rcases mem_bagRaw.1 hp' with ⟨h, hk⟩ | ⟨v, hv, h, hk⟩ | ⟨j, hj, h, hk⟩
    · have : p.1 = ⟨4, [1]⟩ := by rw [← ofRaw_raw p.1, h]; rfl
      rw [this, hk, zero_of_pred Z 1 hZpred _ (by simp), zero_of_pred Nl 2 hNpred _ (by simp),
        List.count_cons_self, zero_of_pred F 1 hFpred _ (by simp)]
    · have : p.1 = ⟨2, [v]⟩ := by rw [← ofRaw_raw p.1, h]; rfl
      rw [this, hk, zero_of_pred Z 1 hZpred _ (by simp), List.count_cons,
        zero_of_pred F 1 hFpred _ (by simp)]
      have hinj : Function.Injective (fun x : ℕ => (⟨2, [x]⟩ : Fact)) := fun a b h => by
        simpa using h
      rw [hNl, List.count_map_of_injective _ _ hinj, List.count_eq_one_of_mem hnd ((hmem v).2 hv)]
      simp
    · have : p.1 = ej G j := by rw [← ofRaw_raw p.1, h, ← raw_ej hj, ofRaw_raw]
      rw [this, hk, zero_of_pred Nl 2 hNpred _ (by simp [ej]), List.count_cons]
      rw [hZU, List.count_map_of_injective _ _ (fun a b h => ej_injective G h)]
      rw [hF, List.count_flatMap]
      have hsum := sum_range_single (Function.comp (List.count (ej G j))
        (fun i => if i ∈ U then [ej G i] else [ej G i, ej G i])) j (fun i hij => by
          simp only [Function.comp_apply]
          have hne : ej G i ≠ ej G j := fun h => hij (ej_injective G h)
          split <;> simp [List.count_cons, hne]) m hj
      rw [hsum]
      have h4 : ((⟨4, [1]⟩ : Fact) == ej G j) = false := by simp [ej]
      simp only [Function.comp_apply, h4]
      by_cases hjU : j ∈ U
      · rw [List.count_eq_one_of_mem hUnd hjU]; simp [hjU]
      · rw [List.count_eq_zero_of_not_mem hjU]; simp [hjU]
  · -- every leaf is in the bag
    intro α hα
    rw [hcount] at hα
    by_cases h1 : Z.count α = 0
    · by_cases h2 : Nl.count α = 0
      · simp only [h1, h2, Nat.zero_add] at hα
        have hmemα : α ∈ ((⟨4, [1]⟩ : Fact) :: F) := List.count_pos_iff.1 (Nat.pos_of_ne_zero hα)
        rcases List.mem_cons.1 hmemα with rfl | hαF
        · exact ⟨1, mem_bag.2 (mem_bagRaw.2 (Or.inl ⟨rfl, rfl⟩))⟩
        · obtain ⟨i, hi, rfl⟩ := hFmem α hαF
          exact ⟨2, mem_bag.2 (mem_bagRaw.2 (Or.inr (Or.inr ⟨i, hi, raw_ej hi, rfl⟩)))⟩
      · have hmemα : α ∈ Nl := List.count_pos_iff.1 (Nat.pos_of_ne_zero h2)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmemα
        exact ⟨1, mem_bag.2 (mem_bagRaw.2 (Or.inr (Or.inl ⟨x, (hmem x).1 hx, rfl, rfl⟩)))⟩
    · have hmemα : α ∈ Z := List.count_pos_iff.1 (Nat.pos_of_ne_zero h1)
      rw [hZU] at hmemα
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hmemα
      exact ⟨2, mem_bag.2 (mem_bagRaw.2 (Or.inr (Or.inr ⟨i, hUm i hi, raw_ej (hUm i hi), rfl⟩)))⟩

end Proof.Hard
