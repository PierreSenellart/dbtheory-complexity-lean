import Proof.Key

/-!
# Correctness of the reduction
-/

namespace Proof

open Problem Problem.OTree Cslib.Complexity

/-! ## Binary trees -/

theorem isBinary_node {a : Bool} {cs : List STree} (h1 : cs.length ≤ 2)
    (h2 : ∀ c ∈ cs, IsBinary c) : IsBinary (.node a cs) := by
  intro u hu
  rcases mem_subtrees_node.1 hu with rfl | ⟨c, hc, hu⟩
  · exact h1
  · exact h2 c hc u hu

theorem isBinary_combG {a : Bool} : ∀ {L : List STree}, (∀ x ∈ L, IsBinary x) →
    IsBinary (combG a L)
  | [], _ => isBinary_node (by simp) (by simp)
  | x :: L, h => isBinary_node (by simp) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h c (by simp)
      · exact isBinary_combG (fun y hy => h y (by simp [hy])))

theorem isBinary_lf (b : Bool) : IsBinary (lf b) := isBinary_node (by simp) (by simp)

theorem isBinary_markT (V : List ℕ) (e : ℕ × ℕ) : IsBinary (markT V e) := by
  rw [markT_eq]
  refine isBinary_combG fun t ht => ?_
  obtain ⟨b, rfl⟩ := mem_marks ht
  exact isBinary_lf b

theorem isBinary_srcT (V : List ℕ) (e : ℕ × ℕ) : IsBinary (srcT V e) := by
  rw [srcT_eq]
  refine isBinary_node (by simp) fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  refine isBinary_combG fun t ht => ?_
  rcases mem_sides ht with rfl | rfl
  · exact isBinary_markT V e
  · exact isBinary_lf false

/-! ## The intended transformations -/

/-- The body of the intended transformations: the source shape with tree variables at the
sides. -/
def bodyP (n : ℕ) : Pattern :=
  .node (.sym false) [combG (.sym false) ((List.range n).map fun i => .node (.tvar i) [])]

/-- The intended transformation selecting vertex number `j`. -/
def rhoJ (n j : ℕ) : Transformation := ⟨bodyP n, .node (.tvar j) []⟩

theorem instantiate_combG (θ : Valuation) (a : Sigma2) : ∀ L : List Pattern,
    instantiate θ (combG (.sym a) L) = combG a (L.map (instantiate θ))
  | [] => by simp [combG]
  | x :: L => by simp [combG, instantiate_combG θ a L]

theorem isTreePattern_sym {a : Sigma2} {cs : List Pattern} (h : ∀ c ∈ cs, IsTreePattern c) :
    IsTreePattern (.node (.sym a) cs) := by
  intro u hu X hX
  rcases mem_subtrees_node.1 hu with rfl | ⟨c, hc, hu⟩
  · simp [label] at hX
  · exact h c hc u hu X hX

theorem isTreePattern_tvar_leaf (X : ℕ) : IsTreePattern (.node (.tvar X) []) := by
  intro u hu Y _
  rcases mem_subtrees_node.1 hu with rfl | ⟨c, hc, _⟩
  · rfl
  · simp at hc

theorem isTreePattern_combG {a : Sigma2} : ∀ {L : List Pattern}, (∀ x ∈ L, IsTreePattern x) →
    IsTreePattern (combG (.sym a) L)
  | [], _ => isTreePattern_sym (by simp)
  | x :: L, h => isTreePattern_sym (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h c (by simp)
      · exact isTreePattern_combG (fun y hy => h y (by simp [hy])))

theorem isTreePattern_bodyP (n : ℕ) : IsTreePattern (bodyP n) := by
  refine isTreePattern_sym fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  refine isTreePattern_combG fun t ht => ?_
  simp only [List.mem_map, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  exact isTreePattern_tvar_leaf i

theorem rhoJ_valid {n j : ℕ} (hj : j < n) : (rhoJ n j).Valid := by
  refine ⟨isTreePattern_bodyP n, isTreePattern_tvar_leaf j, ?_, ?_⟩
  · intro x hx
    simp [rhoJ, labels, subtrees, subtreesList, label] at hx
  · intro X hX
    simp [rhoJ, labels, subtrees, subtreesList, label] at hX
    subst hX
    have : get? (bodyP n) (cpos X) = some (.node (.tvar X) []) := by
      rw [← List.append_nil (cpos X), cpos_append, bodyP, get?_cons]
      simp only [List.getElem?_cons_zero, Option.bind_some]
      rw [get?_combG_side _ _ X (.node (.tvar X) []) []]
      · simp
      · simp [hj]
    exact mem_labels_of_get? this

theorem map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem rhoJ_transforms {V : List ℕ} {e : ℕ × ℕ} {j : ℕ} (hj : j < V.length)
    (hend : isEnd e V[j] = true) :
    Transforms (rhoJ V.length j) (srcT V e) (markT V e) := by
  let θ : Valuation := ⟨fun _ => false, fun i => (sides V e).getD i (lf false)⟩
  have hb : instantiate θ (bodyP V.length) = srcT V e := by
    rw [bodyP, instantiate_sym, srcT_eq]
    simp only [List.map_cons, List.map_nil, instantiate_combG, List.map_map]
    have : (fun i => instantiate θ (OTree.node (PLabel.tvar i) [])) =
        fun i => (sides V e).getD i (lf false) := by
      funext i; simp [θ]
    rw [Function.comp_def, this]
    have hl : V.length = (sides V e).length := by simp [sides]
    rw [hl, map_getD_range]
  have hh : instantiate θ (rhoJ V.length j).head = markT V e := by
    simp [rhoJ, θ, sides, hj, hend]
  refine ⟨θ, ?_⟩
  change SameContext (srcT V e) (markT V e) (instantiate θ (bodyP V.length))
    (instantiate θ (rhoJ V.length j).head)
  rw [hb, hh]
  exact SameContext.here _ _

/-! ## Explanations in one step -/

theorem explainsIn_one {Γ : Set Transformation} {t t' : STree} :
    ExplainsIn Γ s t t' ↔ t = t' ∨ ∃ ρ ∈ Γ, Transforms ρ t t' := by
  change (t = t' ∨ ∃ ρ ∈ Γ, ∃ t'' : STree, Transforms ρ t t'' ∧ t'' = t') ↔ _
  constructor
  · rintro (h | ⟨ρ, hρ, t'', h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ρ, hρ, h⟩
  · rintro (h | ⟨ρ, hρ, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ρ, hρ, t', h, rfl⟩

theorem not_isYes_noInst : ¬ IsYes noInst := by
  rintro ⟨_, Γ, _, hcard, hex⟩
  have hΓ : Γ = ∅ := by
    have : Γ.encard = 0 := by simpa [noInst] using hcard
    exact Set.encard_eq_zero.1 this
  have := hex (lf true, lf false) (by simp [noInst])
  rw [explainsIn_one, hΓ] at this
  simp [lf] at this

theorem mem_goodEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdges, goodEdge, and_assoc]

theorem isEnd_iff {e : ℕ × ℕ} {d : ℕ} : isEnd e d = true ↔ d = e.1 ∨ d = e.2 := by
  simp [isEnd]

/-! ## The main equivalence -/

theorem mainInst_isYes {x : VertexCoverInstance} (h : x ∈ VertexCover) : IsYes (mainInst x) := by
  obtain ⟨S, hSV, hcover, hcard⟩ := mem_VertexCover_iff.1 h
  set V := x.graph.vertices with hV
  let Γ : Set Transformation := (fun d => rhoJ V.length (V.idxOf d)) '' (S : Set ℕ)
  refine ⟨?_, Γ, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mainInst, List.mem_map] at hp
    obtain ⟨e, _, rfl⟩ := hp
    exact ⟨isBinary_srcT _ _, isBinary_markT _ _⟩
  · rintro ρ ⟨d, hd, rfl⟩
    exact rhoJ_valid (List.idxOf_lt_length_iff.2 (hSV d hd))
  · calc Γ.encard ≤ (S : Set ℕ).encard := Set.encard_image_le _ _
      _ = S.card := Set.encard_coe_eq_coe_finsetCard S
      _ = (mainInst x).r := by simp [mainInst, hcard]
  · intro p hp
    simp only [mainInst, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨heE, he1, he2, hne⟩ := mem_goodEdges.1 he
    rw [explainsIn_one]
    right
    have hadj : x.graph.toSimpleGraph.Adj e.1 e.2 :=
      Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl heE⟩
    have key : ∀ d ∈ S, (d = e.1 ∨ d = e.2) →
        ∃ ρ ∈ Γ, Transforms ρ (srcT V e) (markT V e) := by
      intro d hd hde
      have hdl := List.idxOf_lt_length_iff.2 (hSV d hd)
      refine ⟨_, ⟨d, hd, rfl⟩, rhoJ_transforms hdl ?_⟩
      rw [List.getElem_idxOf hdl, isEnd_iff]
      exact hde
    rcases hcover e.1 he1 e.2 he2 hadj with h1 | h2
    · exact key _ h1 (Or.inl rfl)
    · exact key _ h2 (Or.inr rfl)

theorem mem_VertexCover_of_isYes {x : VertexCoverInstance}
    (hk : x.k ≤ x.graph.vertices.toFinset.card) (h : IsYes (mainInst x)) : x ∈ VertexCover := by
  classical
  obtain ⟨_, Γ, hvalid, hcard, hex⟩ := h
  set V := x.graph.vertices with hV
  have hcard' : Γ.encard ≤ x.k := by simpa [mainInst] using hcard
  have hfin : Γ.Finite := Set.finite_of_encard_le_coe hcard'
  let sel : Transformation → Prop := fun ρ => ∃ j, j < V.length ∧ P ρ j
  let c : Transformation → ℕ := fun ρ => if h : sel ρ then Nat.find h else 0
  have hc : ∀ ρ, sel ρ → c ρ < V.length ∧ P ρ (c ρ) := by
    intro ρ hρ
    simp only [c, hρ]
    exact Nat.find_spec hρ
  let S : Finset ℕ := (hfin.toFinset.filter sel).image (fun ρ => V.getD (c ρ) 0)
  rw [mem_VertexCover_iff_exists_card_le]
  refine ⟨hk, S, ?_, ?_, ?_⟩
  · intro v hv
    simp only [S, Finset.mem_image, Finset.mem_filter] at hv
    obtain ⟨ρ, ⟨_, hρ⟩, rfl⟩ := hv
    have := (hc ρ hρ).1
    rw [List.getD_eq_getElem _ _ this]
    exact List.getElem_mem this
  · -- every good edge has an endpoint in `S`
    have hedge : ∀ e ∈ goodEdges x.graph, e.1 ∈ S ∨ e.2 ∈ S := by
      intro e he
      obtain ⟨_, he1, _, _⟩ := mem_goodEdges.1 he
      have hVne : V ≠ [] := List.ne_nil_of_mem he1
      have hp : (srcT V e, markT V e) ∈ (mainInst x).pairs := by
        simp only [mainInst, List.mem_map]
        exact ⟨e, he, rfl⟩
      have := hex _ hp
      rw [explainsIn_one] at this
      rcases this with h | ⟨ρ, hρΓ, hρ⟩
      · exact absurd h (srcT_ne_markT V e hVne)
      obtain ⟨θ, h1, h2⟩ := transforms_root hVne hρ
      have hsel : sel ρ := P_complete he1 (hvalid ρ hρΓ) h1 h2
      obtain ⟨hlt, hP⟩ := hc ρ hsel
      have hend := P_sound hVne (hvalid ρ hρΓ) h1 h2 hlt hP
      have hmem : V[c ρ] ∈ S := by
        simp only [S, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨ρ, ⟨hρΓ, hsel⟩, List.getD_eq_getElem _ _ hlt⟩
      rcases isEnd_iff.1 hend with h | h
      · rw [h] at hmem; exact Or.inl hmem
      · rw [h] at hmem; exact Or.inr hmem
    intro u hu v hv hadj
    obtain ⟨hne, huv | hvu⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
    · exact hedge (u, v) (mem_goodEdges.2 ⟨huv, hu, hv, hne⟩)
    · exact (hedge (v, u) (mem_goodEdges.2 ⟨hvu, hv, hu, Ne.symm hne⟩)).symm
  · calc S.card ≤ (hfin.toFinset.filter sel).card := Finset.card_image_le
      _ ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ ≤ x.k := by
        have := hfin.encard_eq_coe_toFinset_card ▸ hcard'
        exact_mod_cast this

theorem red_correct (x : VertexCoverInstance) : x ∈ VertexCover ↔ IsYes (red x) := by
  unfold red
  split_ifs with hk
  · exact ⟨mainInst_isYes, mem_VertexCover_of_isYes hk⟩
  · refine ⟨fun h => absurd (mem_VertexCover_iff_exists_card_le.1 h).1 hk,
      fun h => absurd h not_isYes_noInst⟩

end Proof
