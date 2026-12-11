import Proof.Complete

/-! Correctness of the reduction from vertex cover (Proposition 5 of the paper, with a star in
place of the full binary tree). -/

namespace PT

open Problem Cslib.Complexity

theorem labels_node (l : α) (cs : List (OTree α)) :
    (OTree.node l cs).labels = l :: (cs.map OTree.labels).flatten := by
  rw [OTree.labels]

/-- A pattern instantiated to a leaf: its variables get the leaf's label or the leaf. -/
theorem leaf_lemma {c : Pattern} (hc : IsTreePattern c) {β : Valuation} {b : ℕ}
    (h : c.inst β = .node b []) :
    (∀ y, PLabel.nvar y ∈ c.labels → β.node y = b) ∧
      (∀ Y, PLabel.tvar Y ∈ c.labels → β.tree Y = .node b []) := by
  cases hc with
  | sym a cs _ =>
    rw [inst_node_sym] at h
    simp only [OTree.node.injEq, List.map_eq_nil_iff] at h
    obtain ⟨-, rfl⟩ := h
    simp [labels_node]
  | nvar z cs _ =>
    rw [inst_node_nvar] at h
    simp only [OTree.node.injEq, List.map_eq_nil_iff] at h
    obtain ⟨hz, rfl⟩ := h
    simp [labels_node, hz]
  | tvar Z =>
    rw [inst_node_tvar] at h
    simp [labels_node, h]

/-- The vertex chosen for a transformation. -/
def wpick (D : List ℕ) (ρ : Transformation) : ℕ :=
  match ρ.head with
  | .node (.sym a) _ => a - 1
  | .node l _ => match ρ.body with
    | .node _ cs => D.getD (cs.findIdx (fun c => decide (l ∈ c.labels))) 0

theorem lab_ne_zero {e : ℕ × ℕ} {d : ℕ} (h : lab e d ≠ 0) : d = e.1 ∨ d = e.2 := by
  unfold lab at h; split_ifs at h with h'; exact h'; exact absurd rfl h

theorem lab_pos {e : ℕ × ℕ} {d : ℕ} (h : d = e.1 ∨ d = e.2) : lab e d = e.1 + 1 := by
  simp [lab, h]

/-- A variable occurring below the root of a body matched onto a source tree. -/
theorem child_var {bl : PLabel} {cs : List Pattern} (hb : IsTreePattern (.node bl cs))
    (hbl : isTvar bl = false) {β : Valuation} {D : List ℕ} {e : ℕ × ℕ}
    (hinst : Pattern.inst β (.node bl cs) = srcTree D e) {l : PLabel}
    (hl : l ∈ (OTree.node bl cs).labels) (hne : l ≠ bl) :
    ∃ (i : ℕ) (hi : i < D.length), cs.findIdx (fun c => decide (l ∈ c.labels)) = i ∧
      (∀ y, l = .nvar y → β.node y = lab e D[i]) ∧
      (∀ Y, l = .tvar Y → β.tree Y = .node (lab e D[i]) []) := by
  have hcs : ∀ c ∈ cs, IsTreePattern c := by
    cases hb with
    | sym _ _ h => exact h
    | nvar _ _ h => exact h
    | tvar _ => simp [isTvar] at hbl
  have hmap : cs.map (Pattern.inst β) = D.map (fun d => .node (lab e d) []) := by
    cases bl with
    | sym a => rw [inst_node_sym, srcTree] at hinst; exact (OTree.node.inj hinst).2
    | nvar z => rw [inst_node_nvar, srcTree] at hinst; exact (OTree.node.inj hinst).2
    | tvar Z => simp [isTvar] at hbl
  have hlen : cs.length = D.length := by simpa using congrArg List.length hmap
  rw [labels_node, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact absurd rfl hne
  obtain ⟨_, hmem, hlc⟩ := List.mem_flatten.1 hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
  have hlt : cs.findIdx (fun c => decide (l ∈ c.labels)) < cs.length :=
    List.findIdx_lt_length.2 ⟨c, hc, by simpa using hlc⟩
  set i := cs.findIdx (fun c => decide (l ∈ c.labels))
  have hget := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hget
  have hci : cs[i].inst β = .node (lab e D[i]) [] := by
    have := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show i < D.length by omega), Option.map_some,
      Option.some.injEq] at this
    exact this
  obtain ⟨h1, h2⟩ := leaf_lemma (hcs _ (List.getElem_mem hlt)) hci
  exact ⟨i, by omega, rfl, fun y hy => h1 y (hy ▸ hget), fun Y hY => h2 Y (hY ▸ hget)⟩

theorem srcTree_ne (D : List ℕ) (e : ℕ × ℕ) : srcTree D e ≠ .node (e.1 + 1) [] := by
  simp [srcTree]

/-- **The key observation.** A transformation transforming a source tree into the target
tree of an edge determines a vertex of that edge, independently of the edge. -/
theorem key {ρ : Transformation} (hρ : ρ.IsValid) (D : List ℕ) (e : ℕ × ℕ)
    (h : Transforms ρ (srcTree D e) (.node (e.1 + 1) [])) :
    wpick D ρ = e.1 ∨ wpick D ρ = e.2 := by
  obtain ⟨v, β, β', hb, hh, -, hN, hT⟩ := h
  have hv : v = [] := by
    rcases v with _ | ⟨i, p⟩
    · rfl
    · simp [IsMatch, subtree?_cons] at hh
  subst hv
  simp only [IsMatch, subtree?_nil, Option.some.injEq] at hb hh
  obtain ⟨⟨bl, cs⟩, ⟨hl, hs⟩⟩ := ρ
  have hvars := hρ.2.2
  have hbody := hρ.1
  simp only at hb hh hvars hbody hN hT ⊢
  cases hl with
  | sym a =>
    rw [inst_node_sym] at hh
    have : a = e.1 + 1 := (OTree.node.inj hh).1.symm
    left; simp [wpick, this]
  | nvar y =>
    rw [inst_node_nvar] at hh
    have hy' : β'.node y = e.1 + 1 := (OTree.node.inj hh).1.symm
    have hyh : PLabel.nvar y ∈ (OTree.node (PLabel.nvar y) hs).labels := by simp [labels_node]
    have hyb := hvars _ hyh trivial
    have hy : β.node y = e.1 + 1 := (hN y hyb hyh).trans hy'
    cases bl with
    | tvar Z =>
      cases hbody
      simp [labels_node] at hyb
    | sym a =>
      obtain ⟨i, hi, hidx, h1, -⟩ := child_var hbody rfl hb.symm hyb (by simp)
      have := (h1 y rfl).symm.trans hy
      simp only [wpick, hidx, List.getD_eq_getElem _ _ hi]
      exact lab_ne_zero (by omega)
    | nvar z =>
      by_cases hzy : z = y
      · subst hzy
        rw [inst_node_nvar, srcTree] at hb
        have := (OTree.node.inj hb).1
        omega
      · obtain ⟨i, hi, hidx, h1, -⟩ := child_var hbody rfl hb.symm hyb (by simpa using Ne.symm hzy)
        have := (h1 y rfl).symm.trans hy
        simp only [wpick, hidx, List.getD_eq_getElem _ _ hi]
        exact lab_ne_zero (by omega)
  | tvar Y =>
    rw [inst_node_tvar] at hh
    have hYh : PLabel.tvar Y ∈ (OTree.node (PLabel.tvar Y) hs).labels := by simp [labels_node]
    have hYb := hvars _ hYh trivial
    have hY : β.tree Y = .node (e.1 + 1) [] := (hT Y hYb hYh).trans hh.symm
    cases bl with
    | tvar Z =>
      cases hbody
      simp [labels_node] at hYb
      subst hYb
      rw [inst_node_tvar, hY] at hb
      exact absurd hb (srcTree_ne D e)
    | sym a =>
      obtain ⟨i, hi, hidx, -, h2⟩ := child_var hbody rfl hb.symm hYb (by simp)
      have := (h2 Y rfl).symm.trans hY
      simp only [wpick, hidx, List.getD_eq_getElem _ _ hi]
      exact lab_ne_zero (by simp at this; omega)
    | nvar z =>
      obtain ⟨i, hi, hidx, -, h2⟩ := child_var hbody rfl hb.symm hYb (by simp)
      have := (h2 Y rfl).symm.trans hY
      simp only [wpick, hidx, List.getD_eq_getElem _ _ hi]
      exact lab_ne_zero (by simp at this; omega)


theorem mem_keptEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ keptEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [keptEdges, and_assoc]

/-- The body of the transformations built from a cover. -/
def coverBody (n : ℕ) : Pattern := .node (.sym 0) ((List.range n).map (fun i => .node (.nvar i) []))

def coverRho (D : List ℕ) (c : ℕ) : Transformation :=
  ⟨coverBody D.length, .node (.nvar (D.idxOf c)) []⟩

theorem coverRho_valid (D : List ℕ) {c : ℕ} (hc : c ∈ D) : (coverRho D c).IsValid := by
  refine ⟨.sym 0 _ (fun c hc => ?_), .nvar _ _ (by simp), ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
    exact .nvar _ _ (by simp)
  · intro l hl _
    simp only [coverRho, labels_node, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    subst hl
    simp only [coverRho, coverBody, labels_node, List.map_map, List.mem_cons, List.mem_flatten,
      List.mem_map, List.mem_range, Function.comp_apply]
    right
    refine ⟨_, ⟨D.idxOf c, List.idxOf_lt_length_iff.2 hc, rfl⟩, ?_⟩
    simp [labels_node]

theorem map_range_getD (D : List ℕ) (f : ℕ → OTree ℕ) :
    (List.range D.length).map (fun i => f (D.getD i 0)) = D.map f := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem coverRho_transforms (D : List ℕ) {c : ℕ} (hc : c ∈ D) (e : ℕ × ℕ)
    (hce : c = e.1 ∨ c = e.2) :
    Transforms (coverRho D c) (srcTree D e) (.node (e.1 + 1) []) := by
  let β : Valuation := ⟨fun i => lab e (D.getD i 0), fun _ => .node 0 []⟩
  have hhead : Pattern.inst β (coverRho D c).head = .node (e.1 + 1) [] := by
    simp only [coverRho, inst_node_nvar, List.map_nil, β]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hc), List.getElem_idxOf,
      lab_pos hce]
  refine ⟨[], β, β, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · simp only [IsMatch, subtree?_nil, Option.some.injEq, coverRho, coverBody, inst_node_sym,
      List.map_map, srcTree]
    congr 1
    rw [← map_range_getD D (fun d => .node (lab e d) [])]
    apply List.map_congr_left
    intro i _
    simp [inst_node_nvar, β]
  · simp [IsMatch, subtree?_nil, hhead]
  · rw [replaceAt_nil, hhead]

/-- **Correctness of the reduction.** -/
theorem red_correct (x : VertexCoverInstance) : x ∈ VertexCover ↔ IsYes (red x) := by
  classical
  obtain ⟨G, k⟩ := x
  set D := G.distinctVertices
  rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices]
  simp only [red]
  split_ifs with hk
  · simp only [hk, true_and]
    constructor
    · rintro ⟨S, hSV, hS, hcard⟩
      have hSD : ∀ c ∈ S, c ∈ D := fun c hc => Graph.mem_distinctVertices.2 (hSV c hc)
      refine ⟨S.toList.map (coverRho D), by simpa using hcard, ?_, ?_⟩
      · intro ρ hρ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hρ
        exact coverRho_valid D (hSD c (Finset.mem_toList.1 hc))
      · intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        obtain ⟨heG, h1, h2, hne⟩ := mem_keptEdges.1 he
        have hadj : G.toSimpleGraph.Adj e.1 e.2 :=
          (Cslib.Complexity.Graph.toSimpleGraph_adj).2 ⟨hne, Or.inl heG⟩
        rcases hS e.1 h1 e.2 h2 hadj with hc | hc
        · exact explains_one (List.mem_map_of_mem (Finset.mem_toList.2 hc))
            (coverRho_transforms D (hSD _ hc) e (Or.inl rfl))
        · exact explains_one (List.mem_map_of_mem (Finset.mem_toList.2 hc))
            (coverRho_transforms D (hSD _ hc) e (Or.inr rfl))
    · rintro ⟨Γ, hlen, hval, hexp⟩
      let used : Transformation → Prop := fun ρ =>
        ∃ e ∈ keptEdges G, Transforms ρ (srcTree D e) (.node (e.1 + 1) [])
      refine ⟨((Γ.filter (fun ρ => decide (used ρ))).map (wpick D)).toFinset, ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
        obtain ⟨ρ, ⟨hρ, e, he, htr⟩, rfl⟩ := hw
        obtain ⟨-, h1, h2, -⟩ := mem_keptEdges.1 he
        rcases key (hval ρ hρ) D e htr with h | h <;> rw [h] <;> assumption
      · intro u hu v hv hadj
        have hadj' := (Cslib.Complexity.Graph.toSimpleGraph_adj).1 hadj
        obtain ⟨hne, hed⟩ := hadj'
        -- the kept edge joining `u` and `v`
        obtain ⟨e, he, huv⟩ : ∃ e ∈ keptEdges G, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
          rcases hed with h | h
          · exact ⟨(u, v), mem_keptEdges.2 ⟨h, hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(v, u), mem_keptEdges.2 ⟨h, hv, hu, Ne.symm hne⟩, Or.inr ⟨rfl, rfl⟩⟩
        have hp : (srcTree D e, OTree.node (e.1 + 1) []) ∈
            (keptEdges G).map (fun e => (srcTree D e, OTree.node (e.1 + 1) [])) :=
          List.mem_map_of_mem he
        obtain ⟨j, hj, hs⟩ := hexp _ hp
        have hj1 : j ≤ 1 := hj
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj1 with rfl | rfl
        · exact absurd hs (srcTree_ne D e)
        · obtain ⟨t'', ⟨ρ, hρ, htr⟩, hs'⟩ := hs
          have ht'' : t'' = OTree.node (e.1 + 1) [] := hs'
          subst ht''
          have hw : wpick D ρ ∈ ((Γ.filter (fun ρ => decide (used ρ))).map (wpick D)).toFinset := by
            simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨ρ, ⟨hρ, e, he, htr⟩, rfl⟩
          rcases key (hval ρ hρ) D e htr with h | h <;> rw [h] at hw <;>
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      · refine (List.toFinset_card_le _).trans ?_
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans hlen
  · simp only [hk, false_and, false_iff]
    rintro ⟨Γ, hlen, -, hexp⟩
    have hΓ : Γ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hΓ
    obtain ⟨j, hj, hs⟩ := hexp _ (List.mem_singleton_self _)
    have hj1 : j ≤ 1 := hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj1 with rfl | rfl
    · simp [StepsExactly] at hs
    · obtain ⟨_, ⟨ρ, hρ, _⟩, _⟩ := hs
      simp at hρ

end PT
