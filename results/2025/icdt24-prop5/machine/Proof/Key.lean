import Proof.Gadget

/-!
# A transformation explaining an edge pair selects one endpoint
-/

namespace Proof

open Problem Problem.OTree

/-- The property of a transformation `ρ` that selects vertex number `j`. -/
def P (ρ : Transformation) (j : ℕ) : Prop :=
  (∃ r τ, r ≠ [] ∧ get? ρ.body (cpos j ++ r) = some τ) ∨
  (∃ Y cs cs', ρ.head = .node (.tvar Y) cs ∧ get? ρ.body (cpos j) = some (.node (.tvar Y) cs')) ∨
  (∃ cs, get? ρ.head (mpos j) = some (.node (.sym true) cs))

theorem sides_getElem? (V : List ℕ) (e : ℕ × ℕ) (j : ℕ) (hj : j < V.length) :
    (sides V e)[j]? = some (if isEnd e V[j] then markT V e else lf false) := by
  simp [sides, hj]

/-- The vertices selected by `ρ` are endpoints of every edge whose pair `ρ` explains. -/
theorem P_sound {V : List ℕ} {e : ℕ × ℕ} (hV : V ≠ []) {ρ : Transformation} (hρ : ρ.Valid)
    {θ : Valuation} (h1 : instantiate θ ρ.body = srcT V e)
    (h2 : instantiate θ ρ.head = markT V e) {j : ℕ} (hj : j < V.length) (hP : P ρ j) :
    isEnd e V[j] = true := by
  have hs := sides_getElem? V e j hj
  by_contra hne
  simp only [Bool.not_eq_true] at hne
  rw [hne] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  rcases hP with ⟨r, τ, hr, hτ⟩ | ⟨Y, cs, cs', hh, hb⟩ | ⟨cs, hc⟩
  · have := get?_instantiate θ _ _ _ hρ.1 hτ
    rw [h1, get?_srcT_cpos V e j _ r hs] at this
    exact hr (get?_leaf this).1
  · have := get?_instantiate θ _ _ _ hρ.1 hb
    rw [h1, ← List.append_nil (cpos j), get?_srcT_cpos V e j _ [] hs] at this
    rw [hh, instantiate_tvar] at h2
    simp only [instantiate_tvar, get?_nil, Option.some.injEq] at this
    exact markT_ne_lf V e hV false (h2.symm.trans this.symm)
  · have := get?_instantiate θ _ _ _ hρ.2.1 hc
    rw [h2, get?_markT_mpos V e j hj, hne] at this
    simp [lf] at this

/-- The labels of the top positions of the source tree are `false`. -/
theorem label_top {V : List ℕ} {e : ℕ × ℕ} {T : STree}
    (h : T = srcT V e ∨ (∃ i, T = combG false ((sides V e).drop i)) ∨
      (∃ j : ℕ, (sides V e)[j]? = some T)) : T.label = false := by
  rcases h with rfl | ⟨i, rfl⟩ | ⟨j, hj⟩
  · rfl
  · simp
  · exact label_of_mem_sides (List.mem_of_getElem? hj)

/-- Some vertex is selected by every transformation that explains an edge pair. -/
theorem P_complete {V : List ℕ} {e : ℕ × ℕ} (he : e.1 ∈ V) {ρ : Transformation} (hρ : ρ.Valid)
    {θ : Valuation} (h1 : instantiate θ ρ.body = srcT V e)
    (h2 : instantiate θ ρ.head = markT V e) : ∃ j < V.length, P ρ j := by
  have hV : V ≠ [] := List.ne_nil_of_mem he
  by_contra hcon
  push Not at hcon
  -- positions of the body are top positions of the source tree
  have hshallow : ∀ q τ, get? ρ.body q = some τ →
      instantiate θ τ = srcT V e ∨ (∃ i, instantiate θ τ = combG false ((sides V e).drop i)) ∨
      (∃ j : ℕ, q = cpos j ∧ (sides V e)[j]? = some (instantiate θ τ)) := by
    intro q τ hτ
    have hget := get?_instantiate θ _ _ _ hρ.1 hτ
    rw [h1] at hget
    rcases get?_srcT_inv V e q _ hget with h | h | ⟨j, t, r, ht, hq, hr⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      have hjlt : j < V.length := by
        have := (List.getElem?_eq_some_iff.1 ht).1
        simpa [sides] using this
      by_cases hr0 : r = []
      · subst hr0
        simp only [get?_nil, Option.some.injEq] at hr
        exact ⟨j, by simpa using hq, by rw [ht, hr]⟩
      · exact absurd (Or.inl ⟨r, τ, hr0, hq ▸ hτ⟩) (hcon j hjlt)
  have hshallow' : ∀ q τ, get? ρ.body q = some τ →
      instantiate θ τ = srcT V e ∨ (∃ i, instantiate θ τ = combG false ((sides V e).drop i)) ∨
      (∃ j : ℕ, (sides V e)[j]? = some (instantiate θ τ)) := by
    intro q τ hτ
    rcases hshallow q τ hτ with h | h | ⟨j, _, hj⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, hj⟩)
  -- the mark of the first endpoint
  set jU := V.idxOf e.1 with hjU
  have hjUlt : jU < V.length := List.idxOf_lt_length_iff.2 he
  have hVjU : V[jU] = e.1 := List.getElem_idxOf hjUlt
  have hend : isEnd e V[jU] = true := by simp [isEnd, hVjU]
  have hM := get?_markT_mpos V e jU hjUlt
  rw [hend, ← h2] at hM
  rcases get?_instantiate_inv θ _ _ _ hM with ⟨τ, hτ, hnt, hT⟩ | ⟨p, r, Y, cs, hπ, hp, hr⟩
  · obtain ⟨l, cs⟩ := τ
    cases l with
    | sym b =>
      simp only [instantiate_sym, lf, OTree.node.injEq] at hT
      rw [← hT.1] at hτ
      exact hcon jU hjUlt (Or.inr (Or.inr ⟨cs, hτ⟩))
    | nvar x =>
      simp only [instantiate_nvar, lf, OTree.node.injEq] at hT
      have hx : PLabel.nvar x ∈ labels ρ.head := mem_labels_of_get? hτ
      obtain ⟨q, cs', hq⟩ := exists_get?_of_mem_labels (hρ.2.2.1 x hx)
      have := label_top (hshallow' q _ hq)
      simp [label] at this
      rw [this] at hT
      simp at hT
    | tvar X => exact absurd rfl (hnt X)
  · have hY : PLabel.tvar Y ∈ labels ρ.head := mem_labels_of_get? hp
    obtain ⟨q, cs', hq⟩ := exists_get?_of_mem_labels (hρ.2.2.2 Y hY)
    have htop := hshallow q _ hq
    simp only [instantiate_tvar] at htop
    have hpM := get?_instantiate θ _ _ _ hρ.2.1 hp
    rw [h2, instantiate_tvar] at hpM
    by_cases hp0 : p = []
    · subst hp0
      simp only [get?_nil, Option.some.injEq] at hp hpM
      rcases htop with h | ⟨i, h⟩ | ⟨j, hqj, hj⟩
      · exact srcT_ne_markT V e hV (h.symm.trans hpM.symm)
      · rw [← hpM, markT_eq] at h
        have hL := combG_inj h
        have hmem : lf true ∈ marks V e := by
          simp only [marks, List.mem_map]
          exact ⟨V[jU], List.getElem_mem hjUlt, by rw [hend]⟩
        rw [hL] at hmem
        exact lf_true_not_mem_sides V e hV (List.mem_of_mem_drop hmem)
      · have hjlt : j < V.length := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          simpa [sides] using this
        exact hcon j hjlt (Or.inr (Or.inl ⟨Y, cs, cs', hp, hqj ▸ hq⟩))
    · rw [markT_eq] at hpM
      rcases get?_combG_inv false _ p _ hpM with ⟨i, hi, hpi, hT⟩ | ⟨i, t, r', ht, _, hr'⟩
      · -- `θ.tv Y` is a proper comb suffix of the marker tree
        have hi1 : 1 ≤ i := by
          rcases i with _ | i
          · simp at hpi; exact absurd hpi hp0
          · omega
        rcases htop with h | ⟨i', h⟩ | ⟨j, _, hj⟩
        · have h' := hT.symm.trans h
          rw [srcT_eq] at h'
          cases hL : (marks V e).drop i with
          | nil => rw [hL] at h'; simp [combG] at h'
          | cons x L => rw [hL] at h'; simp [combG] at h'
        · rw [hT] at hr h
          obtain ⟨t, ht, r'', htr⟩ := combG_false_true_leaf _ r hr
          rw [combG_inj h] at ht
          have ht' := List.mem_of_mem_drop ht
          rcases mem_sides ht' with rfl | rfl
          · rw [← combG_inj h] at ht
            obtain ⟨b, hb⟩ := mem_marks (List.mem_of_mem_drop ht)
            exact markT_ne_lf V e hV b hb
          · have := (get?_leaf htr).2
            simp [lf] at this
        · rcases mem_sides (List.mem_of_getElem? hj) with h | h
          · rw [h, markT_eq] at hT
            have hlen := congrArg List.length (combG_inj hT)
            rw [List.length_drop] at hlen
            have : 0 < (marks V e).length := by
              simp [marks, List.length_pos_iff, hV]
            omega
          · rw [h] at hr
            have := (get?_leaf hr).2
            simp [lf] at this
      · obtain ⟨b, rfl⟩ := mem_marks (List.mem_of_getElem? ht)
        have hT := (get?_leaf hr').2
        rw [hT] at hr
        have hb := (get?_leaf hr).2
        simp only [lf, OTree.node.injEq, and_true] at hb
        subst hb
        rcases htop with h | ⟨i', h⟩ | ⟨j, _, hj⟩
        · rw [hT] at h
          have := congrArg (fun t => t.children.length) h
          simp [srcT, children] at this
        · rw [hT] at h
          have := congrArg OTree.label h
          rw [label_combG] at this
          simp [label] at this
        · rw [hT] at hj
          exact lf_true_not_mem_sides V e hV (List.mem_of_getElem? hj)

/-- A transformation from a source tree to its marker tree applies at the root. -/
theorem transforms_root {V : List ℕ} {e : ℕ × ℕ} (hV : V ≠ []) {ρ : Transformation}
    (h : Transforms ρ (srcT V e) (markT V e)) :
    ∃ θ, instantiate θ ρ.body = srcT V e ∧ instantiate θ ρ.head = markT V e := by
  obtain ⟨θ, h⟩ := h
  refine ⟨θ, ?_⟩
  generalize hs : srcT V e = s at h
  generalize hm : markT V e = m at h
  cases h with
  | here => exact ⟨rfl, rfl⟩
  | child a ls rs c c' u u' _ =>
    have h1 := congrArg (fun t => t.children.length) hs
    have h2 := children_markT V e hV
    rw [hm] at h2
    simp [srcT, children] at h1 h2
    omega

end Proof
