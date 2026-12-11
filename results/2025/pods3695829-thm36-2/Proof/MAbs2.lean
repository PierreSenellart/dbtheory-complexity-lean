import Proof.MAbs

open Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

section Lists

variable {β γ δ : Type} {R : β → γ → Prop}

theorem fa_split : ∀ {l1 l2 : List β} {ts : List γ}, List.Forall₂ R (l1 ++ l2) ts →
    ∃ ts1 ts2, ts = ts1 ++ ts2 ∧ List.Forall₂ R l1 ts1 ∧ List.Forall₂ R l2 ts2
  | [], _, ts, h => ⟨[], ts, rfl, .nil, h⟩
  | a :: l1, l2, ts, h => by
    cases h with
    | cons hab h' =>
      obtain ⟨ts1, ts2, rfl, h1, h2⟩ := fa_split h'
      exact ⟨_ :: ts1, ts2, rfl, .cons hab h1, h2⟩

theorem fa_append : ∀ {l1 l2 : List β} {ts1 ts2 : List γ}, List.Forall₂ R l1 ts1 →
    List.Forall₂ R l2 ts2 → List.Forall₂ R (l1 ++ l2) (ts1 ++ ts2)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons h1 h1', h2 => .cons h1 (fa_append h1' h2)

theorem fa_map_left {f : δ → β} : ∀ {l : List δ} {ts : List γ},
    List.Forall₂ R (l.map f) ts ↔ List.Forall₂ (fun b t => R (f b) t) l ts
  | [], ts => by simp
  | a :: l, ts => by
    cases ts with
    | nil => simp
    | cons t ts => simp [fa_map_left (l := l)]

theorem fa_mem_right : ∀ {l : List β} {ts : List γ}, List.Forall₂ R l ts → ∀ t ∈ ts, ∃ b ∈ l, R b t
  | [], [], .nil, t, ht => by simp at ht
  | b :: l, t' :: ts, .cons h h', t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h''⟩ := fa_mem_right h' t ht
      exact ⟨b', List.mem_cons_of_mem _ hb', h''⟩

theorem fa_map_eq {f : γ → β} : ∀ {l : List β} {ts : List γ},
    List.Forall₂ (fun b t => f t = b) l ts → ts.map f = l
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h h' => by simp [h, fa_map_eq h']

end Lists

variable {q : Param} {α : Type} [Inhabited α]

theorem items_of_get {F : Frame q α} {a : RAtom} (h : F.σ.1.body[F.j]? = some a) :
    F.items = ginst F.h a :: F.next.items := by
  unfold Frame.items Frame.next
  simp only [Frame.h]
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
  simp [(List.getElem?_eq_some_iff.mp h).2]

theorem items_of_end {F : Frame q α} (h : F.j = F.σ.1.body.length) : F.items = [] := by
  simp [Frame.items, h]

theorem pend_top (pre : List (Frame q α)) (F : Frame q α) :
    pendAux [] (pre ++ [F]) = pendAux [] pre ++
      F.items.map (fun β => (β, pre.map Frame.fact ++ [F.fact])) := by
  rw [pendAux_append]; simp [pendAux]

theorem pend_top2 (pre : List (Frame q α)) (F F' : Frame q α) :
    pendAux [] (pre ++ [F, F']) = pendAux [] pre ++
      (F.items.map (fun β => (β, pre.map Frame.fact ++ [F.fact])) ++
       F'.items.map (fun β => (β, pre.map Frame.fact ++ [F.fact] ++ [F'.fact]))) := by
  rw [pendAux_append]; simp [pendAux]

theorem count_node' (a g : GFact α) {cs : List (GTree α)} (h : cs ≠ []) :
    (GTree.node a cs).leaves.count g = (cs.map fun c => c.leaves.count g).sum := by
  rw [GTree.leaves_flat a cs h, List.count_flatMap]; rfl

theorem occ_node' {a b : GFact α} {cs : List (GTree α)} :
    GOccurs b (.node a cs) ↔ b = a ∨ ∃ c ∈ cs, GOccurs b c := by
  constructor
  · intro h
    cases h with
    | root => exact Or.inl rfl
    | child _ _ c hc ho => exact Or.inr ⟨c, hc, ho⟩
  · rintro (rfl | ⟨c, hc, ho⟩)
    · exact .root _ _
    · exact .child _ _ _ c hc ho

theorem leaves_mem_node {a l : GFact α} {cs : List (GTree α)} (h : cs ≠ [])
    (hl : l ∈ (GTree.node a cs).leaves) : ∃ c ∈ cs, l ∈ c.leaves := by
  rw [GTree.leaves_flat a cs h, List.mem_flatMap] at hl
  exact hl

/-- The tree built from a pushed frame and the trees of its children. -/
theorem okp_node (X : Inst α) {anc : List (GFact α)} {F' : Frame q α} (hF'j : F'.j = 0)
    (hbase : X.InBase q F'.fact) (hnot : F'.fact ∉ anc) {ts : List (GTree α)}
    (h : List.Forall₂ (fun β T => OKp q X (β, anc ++ [F'.fact]) T) F'.items ts) :
    OKp q X (F'.fact, anc) (.node F'.fact ts) := by
  have hitems : F'.items = F'.σ.1.body.map (ginst F'.h) := by simp [Frame.items, hF'j]
  have hlab : ts.map GTree.label = F'.items :=
    fa_map_eq (List.Forall₂.imp (fun b t (h : OKp q X _ t) => h.2.1) h)
  have hne : ts ≠ [] := by
    intro he; subst he
    rw [hitems] at hlab
    exact q.body_nonempty F'.σ.1 F'.σ.2 (List.map_eq_nil_iff.mp hlab.symm)
  have hmem : ∀ c ∈ ts, OKp q X (c.label, anc ++ [F'.fact]) c := by
    intro c hc
    obtain ⟨b, -, hb⟩ := fa_mem_right h c hc
    rw [hb.2.1]; exact hb
  refine ⟨.step _ _ F'.σ.1 F'.h hbase hne F'.σ.2 rfl (by rw [hlab, hitems]) fun c hc =>
    (hmem c hc).1, rfl, ?_, ?_, ?_⟩
  · refine .node _ _ (fun c hc ho => ?_) (fun c hc => (hmem c hc).2.2.1)
    exact (hmem c hc).2.2.2.1 F'.fact (by simp) ho
  · intro b hb ho
    rcases occ_node'.mp ho with rfl | ⟨c, hc, hoc⟩
    · exact hnot hb
    · exact (hmem c hc).2.2.2.1 b (List.mem_append_left _ hb) hoc
  · intro l hl
    obtain ⟨c, hc, hlc⟩ := leaves_mem_node hne hl
    exact (hmem c hc).2.2.2.2 l hlc

theorem count_node_sum (a g : GFact α) {ts : List (GTree α)} (h : ts ≠ []) :
    (GTree.node a ts).leaves.count g = (ts.map fun T => T.leaves.count g).sum :=
  count_node' a g h

/-- **Soundness of a step**: a step backwards preserves `Good`. -/
theorem good_of_step (X : Inst α) {s s' : State q α} (hst : AStep q X s s')
    (hg : Good q X s') : Good q X s := by
  obtain ⟨pre, F, hs, hcase⟩ := hst
  obtain ⟨hj', ts', hfa, hcnt⟩ := hg
  rcases hcase with ⟨hj, hs1, hs2⟩ | ⟨a, ha, hpush | hleaf⟩
  · -- pop
    refine ⟨fun G hG => ?_, ts', ?_, fun g => by rw [hcnt, hs2]⟩
    · rw [hs] at hG
      rcases List.mem_append.mp hG with hG | hG
      · exact hj' G (hs1 ▸ hG)
      · simp at hG; subst hG; omega
    · rw [hs, pend_top, items_of_end hj, List.map_nil, List.append_nil, ← hs1]
      exact hfa
  · -- push
    obtain ⟨hidb, hbase, hnot, F', hF'j, hF'f, hs1, hs2⟩ := hpush
    have hjlt : F.j < F.σ.1.body.length := (List.getElem?_eq_some_iff.mp ha).1
    rw [hs1, pend_top2] at hfa
    obtain ⟨ts1, tsr, rfl, h1, hr⟩ := fa_split hfa
    obtain ⟨ts2, ts3, rfl, h2, h3⟩ := fa_split hr
    rw [fa_map_left] at h3
    simp only [Frame.next_fact] at h2 h3
    have hnot' : F'.fact ∉ pre.map Frame.fact ++ [F.fact] := by
      rw [hF'f]; rw [hs] at hnot; simpa using hnot
    have hT := okp_node X hF'j (hF'f ▸ hbase) hnot' h3
    have hts3 : ts3 ≠ [] := by
      intro he; subst he
      have hlab : ([] : List (GTree α)).map GTree.label = F'.items :=
        fa_map_eq (List.Forall₂.imp (fun b t (h : OKp q X _ t) => h.2.1) h3)
      simp [Frame.items, hF'j] at hlab
      exact q.body_nonempty F'.σ.1 F'.σ.2 hlab
    refine ⟨fun G hG => ?_, ts1 ++ (GTree.node F'.fact ts3 :: ts2), ?_, fun g => ?_⟩
    · rw [hs] at hG
      rcases List.mem_append.mp hG with hG | hG
      · exact hj' G (by rw [hs1]; exact List.mem_append_left _ hG)
      · simp at hG; subst hG; omega
    · rw [hs, pend_top, items_of_get ha]
      simp only [List.map_cons]
      refine fa_append h1 (.cons ?_ h2)
      rw [← hF'f]; exact hT
    · rw [← hs2, ← hcnt g]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        count_node_sum _ _ hts3]
      omega
  · -- leaf
    obtain ⟨hnidb, hbase, hdb, hbag, hpos, hs1, hs2⟩ := hleaf
    rw [hs1, pend_top] at hfa
    obtain ⟨ts1, ts2, rfl, h1, h2⟩ := fa_split hfa
    simp only [Frame.next_fact] at h2
    refine ⟨fun G hG => ?_, ts1 ++ (GTree.node (ginst F.h a) [] :: ts2), ?_, fun g => ?_⟩
    · rw [hs] at hG
      have hjlt : F.j < F.σ.1.body.length := (List.getElem?_eq_some_iff.mp ha).1
      rcases List.mem_append.mp hG with hG | hG
      · exact hj' G (by rw [hs1]; exact List.mem_append_left _ hG)
      · simp at hG; subst hG; omega
    · rw [hs, pend_top, items_of_get ha]
      simp only [List.map_cons]
      refine fa_append h1 (.cons ⟨.leaf _ hbase hdb, rfl, .node _ _ (by simp) (by simp), ?_, ?_⟩ h2)
      · intro b hb ho
        rw [occ_node'] at ho
        rcases ho with rfl | ⟨c, hc, -⟩
        · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb
          rcases hb with ⟨G, -, hG⟩ | hb
          · have := fact_head_idb (F := G); rw [hG] at this; exact hnidb this
          · have := fact_head_idb (F := F); rw [← hb] at this; exact hnidb this
        · simp at hc
      · intro l hl; simp [GTree.leaves] at hl; subst hl; exact hbag
    · have hc := hcnt g
      rw [hs2] at hc
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hc ⊢
      simp only [GTree.leaves, List.count_singleton]
      by_cases hg : g = ginst F.h a
      · subst hg
        simp only [Function.update_self] at hc
        simp only [beq_self_eq_true, ↓reduceIte]; omega
      · rw [Function.update_of_ne hg] at hc
        have : ¬ ((ginst F.h a) == g) = true := by simpa using Ne.symm hg
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        omega
where fact_head_idb {F : Frame q α} : IsIdb q F.fact.pred := ⟨F.σ.1, F.σ.2, rfl⟩

end Mem
