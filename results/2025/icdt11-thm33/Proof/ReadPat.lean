import Proof.ReadNode

/-!
# Reading the interpreted structure: the pattern at every node
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec Problem

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

section ReadPat

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] {l : List (B A)}
  (hl : Spec.Enumerates l)
include hmn hG hl

theorem coord1_min {y : B A} {k : RK} {s : Bool} {i : NId} (hy : tg y = .node k s i)
    (hnl : ∀ lab, (tmpl k s).label? i = some lab → ∀ b, lab ≠ .letter b) : co y 1 = mn := by
  have hd := dom_of y
  rw [hy] at hd
  obtain ⟨lab, hlab, _, hld⟩ := nodeDom_lab hd.1
  cases lab with
  | letter b => exact absurd rfl (hnl _ hlab b)
  | var _ => exact isMin_eq hld hmn
  | sym _ => exact isMin_eq hld hmn

theorem lt_of_child {n c : B A} (h : TRWChild n c) : Lt n c :=
  let h' := wf_child_typed hG n c h
  ⟨h'.2.2.1, h'.2.2.2⟩

theorem readPat_eq : ∀ (K : ℕ) (n : B A) (k : RK) (s : Bool) (i : NId), tg n = .node k s i →
    cntAfter l n < K →
      readPat (relOf (B A)) l K n = nodePat hmn hG l (tmpl k s) i (co n 0) (co n 1) := by
  intro K
  induction K with
  | zero => intro n k s i _ h; omega
  | succ K ih =>
  intro n k s i hn hK
  have hd := dom_of n
  rw [hn] at hd
  obtain ⟨lab, hlab, hrk, hld⟩ := nodeDom_lab hd.1
  have IHn : ∀ c i', TRWChild n c → tg c = .node k s i' →
      readPat (relOf (B A)) l K c = nodePat hmn hG l (tmpl k s) i' (co c 0) (co c 1) :=
    fun c i' hc h => ih c k s i' h (by have := cntAfter_lt hG hl (lt_of_child hmn hG hl hc); omega)
  rw [readPat_succ hmn hG hl, isVar_rel hmn hG hl, hn]
  have hiv : (Tag.node k s i).isVarB = lab.isVar := by
    simp only [Tag.isVarB]; rw [← labelOf, hlab]; cases lab <;> rfl
  rw [hiv]
  have hch : ∀ y, TRWChild n y ↔ ∃ i', tg y = .node k s i' ∧ co y 0 = co n 0 ∧
      ChildT (tmpl k s) i i' (co n 0) (co n 1) (co y 1) := fun y => child_iff hmn hG hl hn
  have mkN : ∀ i' lab' p', (tmpl k s).label? i' = some lab' → LabDom lab' (co n 0) p' →
      NodeDom k s i' (co n 0) p' := fun i' lab' p' h1 h2 => nodeDom_of_lab h1 hrk h2
  have c1min : ∀ y i', tg y = .node k s i' →
      (∀ lab, (tmpl k s).label? i' = some lab → ∀ b, lab ≠ .letter b) → co y 1 = mn :=
    fun y i' h hnl => coord1_min hmn hG hl h hnl
  have hlab' : (tmpl k s).label? i = some lab := hlab
  have htally : lab.isVar = false →
      tallyOf (relOf (B A)) l n = idx l (sigmaOf hmn lab (co n 0) (co n 1)) :=
    fun hv => tally_eq hmn hG hl hn hlab hv
  have hval : ∀ y, lab = .var y → valueOf (relOf (B A)) l n = if y then 1 else 0 := by
    rintro y rfl; exact valueOf_var hmn hG hl hn hlab
  have hnoch : (∀ y, ¬ TRWChild n y) → childrenOf (relOf (B A)) l n = [] :=
    fun h => childrenOf_eq hmn hG hl [] List.Pairwise.nil fun y => by simp [h y]
  have ydom : ∀ (y : B A) i', tg y = .node k s i' →
      ∃ lab', (tmpl k s).label? i' = some lab' ∧ LabDom lab' (co y 0) (co y 1) := by
    intro y i' hy
    have dy := dom_of y
    rw [hy] at dy
    obtain ⟨lab', h1, _, h2⟩ := nodeDom_lab dy.1
    exact ⟨lab', h1, h2⟩
  generalize tmpl k s = T at hch mkN c1min hlab' IHn ydom ⊢
  have leafNL : ∀ (l' : Leaf) b, l'.label ≠ .letter b := by intro l' b; cases l' <;> simp [Leaf.label]
  have ltN : ∀ {i₁ i₂ : NId} {d₁ p₁ d₂ p₂ : A} (h₁ : NodeDom k s i₁ d₁ p₁) (h₂ : NodeDom k s i₂ d₂ p₂),
      (i₁.idx : ℕ) < i₂.idx → Lt (nodeE hmn k s i₁ d₁ p₁ h₁) (nodeE hmn k s i₂ d₂ p₂ h₂) :=
    fun h₁ h₂ h => lt_of_rank hG (by
      show (Tag.node k s _).rank < (Tag.node k s _).rank
      simp only [Tag.rank]; omega)
  have chE : ∀ {i' : NId} {p' : A} (h : NodeDom k s i' (co n 0) p'),
      ChildT T i i' (co n 0) (co n 1) p' → TRWChild n (nodeE hmn k s i' (co n 0) p' h) :=
    fun h hT => (hch _).mpr ⟨_, rfl, rfl, hT⟩
  cases T <;> cases i <;> simp only [Tmpl.label?, Option.some.injEq, reduceCtorEq] at hlab'
  all_goals subst hlab'
  -- binary templates
  · rename_i h l₁ l₂
    have h1 := mkN .c1 _ mn rfl ((leaf_labDom hG l₁ _ _).mpr hmn)
    have h2 := mkN .c2 _ mn rfl ((leaf_labDom hG l₂ _ _).mpr hmn)
    have hc : childrenOf (relOf (B A)) l n = [nodeE hmn k s .c1 _ _ h1, nodeE hmn k s .c2 _ _ h2] := by
      refine childrenOf_eq hmn hG hl _ (by simp [ltN h1 h2 (by decide)]) fun y => ?_
      rw [hch]
      simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
      constructor
      · rintro ⟨i', ht, h0, hT⟩
        have nl : ∀ i' lab, (Tmpl.bin h l₁ l₂).label? i' = some lab → ∀ b, lab ≠ .letter b := by
          intro i' lab hl b
          cases i' <;> simp only [Tmpl.label?, Option.some.injEq, reduceCtorEq] at hl <;>
            subst hl <;> first | exact leafNL _ b | simp
        cases i' <;> simp only [ChildT] at hT
        · exact Or.inl ⟨ht, h0, c1min y _ ht (nl _)⟩
        · exact Or.inr ⟨ht, h0, c1min y _ ht (nl _)⟩
      · rintro (⟨ht, h0, _⟩ | ⟨ht, h0, _⟩)
        · exact ⟨_, ht, h0, trivial⟩
        · exact ⟨_, ht, h0, trivial⟩
    simp only [Label.isVar, Bool.false_eq_true, ite_false]
    rw [htally rfl, hc]
    simp only [List.map_cons, List.map_nil]
    rw [IHn _ _ (chE h1 trivial) rfl, IHn _ _ (chE h2 trivial) rfl]
    rfl
  -- leaves of binary templates
  · rename_i h l₁ l₂
    cases l₁
    · simp [Leaf.label, Label.isVar, hval false rfl, nodePat, leafPat]
    · simp [Leaf.label, Label.isVar, hval true rfl, nodePat, leafPat]
    · simp only [Leaf.label, Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hnoch (fun y hy => by
        obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
      rfl
    · simp only [Leaf.label, Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hnoch (fun y hy => by
        obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
      rfl
  · rename_i h l₁ l₂
    cases l₂
    · simp [Leaf.label, Label.isVar, hval false rfl, nodePat, leafPat]
    · simp [Leaf.label, Label.isVar, hval true rfl, nodePat, leafPat]
    · simp only [Leaf.label, Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hnoch (fun y hy => by
        obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
      rfl
    · simp only [Leaf.label, Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hnoch (fun y hy => by
        obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
      rfl
  -- leaf templates
  · simp only [Label.isVar, Bool.false_eq_true, ite_false]
    rw [htally rfl, hnoch (fun y hy => by
      obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
    rfl
  -- unary goal template
  · have h1 := mkN .c1 _ mn rfl hmn
    have hc : childrenOf (relOf (B A)) l n = [nodeE hmn k s .c1 _ _ h1] := by
      refine childrenOf_eq hmn hG hl _ (by simp) fun y => ?_
      rw [hch]
      simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
      constructor
      · rintro ⟨i', ht, h0, hT⟩
        cases i' <;> simp only [ChildT] at hT
        have nl : ∀ lab, Tmpl.ug.label? .c1 = some lab → ∀ b, lab ≠ .letter b := by
          intro lab hl b
          simp only [Tmpl.label?, Option.some.injEq] at hl
          subst hl
          simp
        exact ⟨ht, h0, c1min y _ ht nl⟩
      · rintro ⟨ht, h0, _⟩
        exact ⟨_, ht, h0, trivial⟩
    simp only [Label.isVar, Bool.false_eq_true, ite_false]
    rw [htally rfl, hc]
    simp only [List.map_cons, List.map_nil]
    rw [IHn _ _ (chE h1 trivial) rfl]
    rfl
  · simp only [Label.isVar, Bool.false_eq_true, ite_false]
    rw [htally rfl, hnoch (fun y hy => by
      obtain ⟨i', _, _, hT⟩ := (hch y).mp hy; cases i' <;> simp [ChildT] at hT)]
    rfl
  -- word templates
  · rename_i h b
    set d := co n 0 with hd_def
    have h1 := mkN .c1 _ mn rfl hmn
    have hps := posL_pairwise hG b d
    have hmem : ∀ p, p ∈ posL hG b d ↔ Used b d p := fun p => mem_posL hG
    have nlc1 : ∀ lab, (Tmpl.word h b).label? .c1 = some lab → ∀ b', lab ≠ .letter b' := by
      intro lab hl b'
      simp only [Tmpl.label?, Option.some.injEq] at hl
      subst hl
      simp
    have nlwy : ∀ lab, (Tmpl.word h b).label? .wy = some lab → ∀ b', lab ≠ .letter b' := by
      intro lab hl b'
      simp only [Tmpl.label?, Option.some.injEq] at hl
      subst hl
      simp
    have usedwc : ∀ (y : B A), tg y = .node k s .wc → Used b (co y 0) (co y 1) := by
      intro y hy
      obtain ⟨lab', h1, h2⟩ := ydom y _ hy
      simp only [Tmpl.label?, Option.some.injEq] at h1
      subst h1
      exact h2
    by_cases hemp : posL hG b d = []
    · have hy := mkN .wy _ mn rfl hmn
      have hnp : NoPos b d := (noPos_iff hG hps hmem).mpr hemp
      have hc : childrenOf (relOf (B A)) l n =
          [nodeE hmn k s .c1 _ _ h1, nodeE hmn k s .wy _ _ hy] := by
        refine childrenOf_eq hmn hG hl _ (by simp [ltN h1 hy (by decide)]) fun y => ?_
        rw [hch]
        simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
        constructor
        · rintro ⟨i', ht, h0, hT⟩
          cases i' <;> simp only [ChildT] at hT
          · exact Or.inl ⟨ht, h0, c1min y _ ht nlc1⟩
          · have := usedwc y ht
            rw [h0] at this
            exact absurd this (hnp _)
          · exact Or.inr ⟨ht, h0, c1min y _ ht nlwy⟩
        · rintro (⟨ht, h0, _⟩ | ⟨ht, h0, _⟩)
          · exact ⟨_, ht, h0, trivial⟩
          · exact ⟨_, ht, h0, hnp⟩
      simp only [Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hc]
      simp only [List.map_cons, List.map_nil]
      rw [IHn _ _ (chE h1 trivial) rfl, IHn _ _ (chE hy hnp) rfl]
      simp only [co_nodeE0, co_nodeE1]
      simp [nodePat, wordI, hemp, sigmaOf, uI]
    · have h0' : 0 < (posL hG b d).length := List.length_pos_of_ne_nil hemp
      set q := (posL hG b d)[0] with hq_def
      have hqu : Used b d q := (hmem q).mp (List.getElem_mem _)
      have hwc := mkN .wc _ q rfl hqu
      have hfq : First b d q := ((first_iff hG hps hmem q).mpr ⟨h0', rfl⟩).2
      have hc : childrenOf (relOf (B A)) l n =
          [nodeE hmn k s .c1 _ _ h1, nodeE hmn k s .wc _ _ hwc] := by
        refine childrenOf_eq hmn hG hl _ (by simp [ltN h1 hwc (by decide)]) fun y => ?_
        rw [hch]
        simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
        constructor
        · rintro ⟨i', ht, h0, hT⟩
          cases i' <;> simp only [ChildT] at hT
          · exact Or.inl ⟨ht, h0, c1min y _ ht nlc1⟩
          · have hu := usedwc y ht
            rw [h0] at hu
            obtain ⟨_, he⟩ := (first_iff hG hps hmem _).mp ⟨hu, hT⟩
            exact Or.inr ⟨ht, h0, he⟩
          · exact absurd ((noPos_iff hG hps hmem).mp hT) hemp
        · rintro (⟨ht, h0, _⟩ | ⟨ht, h0, he⟩)
          · exact ⟨_, ht, h0, trivial⟩
          · exact ⟨_, ht, h0, he ▸ hfq⟩
      simp only [Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hc]
      simp only [List.map_cons, List.map_nil]
      rw [IHn _ _ (chE h1 trivial) rfl, IHn _ _ (chE hwc hfq) rfl]
      simp only [co_nodeE0, co_nodeE1]
      simp only [nodePat, sigmaOf]
      congr 3
      simp only [sufI, wordI, hq_def, idxOf_get hG hps h0', List.drop_zero]
  · rename_i h b
    have hx := mkN .wx _ mn rfl hmn
    have hc : childrenOf (relOf (B A)) l n = [nodeE hmn k s .wx _ _ hx] := by
      refine childrenOf_eq hmn hG hl _ (by simp) fun y => ?_
      rw [hch]
      simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
      have nl : ∀ lab, (Tmpl.word h b).label? .wx = some lab → ∀ b', lab ≠ .letter b' := by
        intro lab hl b'
        simp only [Tmpl.label?, Option.some.injEq] at hl
        subst hl
        simp
      constructor
      · rintro ⟨i', ht, h0, hT⟩
        cases i' <;> simp only [ChildT] at hT
        exact ⟨ht, h0, c1min y _ ht nl⟩
      · rintro ⟨ht, h0, _⟩
        exact ⟨_, ht, h0, trivial⟩
    simp only [Label.isVar, Bool.false_eq_true, ite_false]
    rw [htally rfl, hc]
    simp only [List.map_cons, List.map_nil]
    rw [IHn _ _ (chE hx trivial) rfl]
    rfl
  · simp [Label.isVar, hval false rfl, nodePat]
  · rename_i h b
    set d := co n 0 with hd_def
    set p := co n 1 with hp_def
    have hps := posL_pairwise hG b d
    have hmem : ∀ p, p ∈ posL hG b d ↔ Used b d p := fun p => mem_posL hG
    have usedwc : ∀ (y : B A), tg y = .node k s .wc → Used b (co y 0) (co y 1) := by
      intro y hy
      obtain ⟨lab', h1, h2⟩ := ydom y _ hy
      simp only [Tmpl.label?, Option.some.injEq] at h1
      subst h1
      exact h2
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem ((hmem p).mpr hld)
    have hidx : (posL hG b d).idxOf p = j := by rw [← hpj]; exact idxOf_get hG hps hj
    have hdrop := List.drop_eq_getElem_cons hj
    by_cases hj1 : j + 1 < (posL hG b d).length
    · set q := (posL hG b d)[j + 1] with hq_def
      have hqu : Used b d q := (hmem q).mp (List.getElem_mem _)
      have hwc := mkN .wc _ q rfl hqu
      have hnext : Next b d p q := by
        have := (next_iff hG hps hmem hj q).mpr ⟨hj1, rfl⟩
        rw [hpj] at this
        exact this.2
      have hc : childrenOf (relOf (B A)) l n = [nodeE hmn k s .wc _ _ hwc] := by
        refine childrenOf_eq hmn hG hl _ (by simp) fun y => ?_
        rw [hch]
        simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
        constructor
        · rintro ⟨i', ht, h0, hT⟩
          cases i' <;> simp only [ChildT] at hT
          · have hu := usedwc y ht
            rw [h0] at hu
            rw [← hpj] at hT
            obtain ⟨_, he⟩ := (next_iff hG hps hmem hj _).mp ⟨hu, hT⟩
            exact ⟨ht, h0, he⟩
          · rw [← hpj] at hT
            have := (last_iff hG hps hmem hj).mp hT
            omega
        · rintro ⟨ht, h0, he⟩
          exact ⟨_, ht, h0, he ▸ hnext⟩
      simp only [Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hc]
      simp only [List.map_cons, List.map_nil]
      rw [IHn _ _ (chE hwc hnext) rfl]
      simp only [co_nodeE0, co_nodeE1]
      have hidx' : (posL hG b d).idxOf q = j + 1 := idxOf_get hG hps hj1
      simp only [nodePat, sufI, sigmaOf, hidx, hidx', hdrop, List.map_cons, Sem.wordT_cons, hpj]
      rfl
    · have hwy := mkN .wy _ mn rfl hmn
      have hlast : Last b d p := by
        have := (last_iff hG hps hmem hj).mpr (by omega)
        rw [hpj] at this
        exact this
      have nlwy : ∀ lab, (Tmpl.word h b).label? .wy = some lab → ∀ b', lab ≠ .letter b' := by
        intro lab hl b'
        simp only [Tmpl.label?, Option.some.injEq] at hl
        subst hl
        simp
      have hc : childrenOf (relOf (B A)) l n = [nodeE hmn k s .wy _ _ hwy] := by
        refine childrenOf_eq hmn hG hl _ (by simp) fun y => ?_
        rw [hch]
        simp only [List.mem_cons, List.not_mem_nil, or_false, eq_nodeE_iff hmn hG hl]
        constructor
        · rintro ⟨i', ht, h0, hT⟩
          cases i' <;> simp only [ChildT] at hT
          · have hu := usedwc y ht
            rw [h0] at hu
            rw [← hpj] at hT
            obtain ⟨h', _⟩ := (next_iff hG hps hmem hj _).mp ⟨hu, hT⟩
            exact absurd h' hj1
          · exact ⟨ht, h0, c1min y _ ht nlwy⟩
        · rintro ⟨ht, h0, _⟩
          exact ⟨_, ht, h0, hlast⟩
      simp only [Label.isVar, Bool.false_eq_true, ite_false]
      rw [htally rfl, hc]
      simp only [List.map_cons, List.map_nil]
      rw [IHn _ _ (chE hwy hlast) rfl]
      have hnil : (posL hG b d).drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [nodePat, sufI, sigmaOf, hidx, hdrop, hnil, List.map_cons, List.map_nil,
        Sem.wordT_cons, Sem.wordT_nil, hpj]
      rfl
  · simp [Label.isVar, hval true rfl, nodePat]

end ReadPat

end Red

end
