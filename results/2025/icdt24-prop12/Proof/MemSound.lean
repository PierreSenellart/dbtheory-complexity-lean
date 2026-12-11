import Proof.MemDefs

/-!
# Membership in NP: soundness of the certificate
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

section Labels

variable {S : FinPresentation L} (hw : WF S)
include hw

theorem plab_kS (x : Fin S.card) (h : kS S x) : plabOf S x = .sym (numOf S x) := by
  simp [plabOf, h]

theorem plab_kN (x : Fin S.card) (h : kN S x) : plabOf S x = .nodeVar (numOf S x) := by
  have h1 : R1 S tpSym x = false := by
    cases h' : R1 S tpSym x
    · rfl
    · exact absurd h ((hw.kind_sym x h').1)
  simp [plabOf, h1, h]

theorem plab_kT (x : Fin S.card) (h : kT S x) : plabOf S x = .treeVar (numOf S x) := by
  have h1 : R1 S tpSym x = false := by
    cases h' : R1 S tpSym x
    · rfl
    · exact absurd h ((hw.kind_sym x h').2.1)
  have h2 : R1 S tpNvar x = false := by
    cases h' : R1 S tpNvar x
    · rfl
    · exact absurd h ((hw.kind_nvar x h').1)
  simp [plabOf, h1, h2, h]

theorem plab_kI (x : Fin S.card) (h : kI S x) : plabOf S x = .intVar (numOf S x) := by
  have h1 : R1 S tpSym x = false := by
    cases h' : R1 S tpSym x
    · rfl
    · exact absurd h ((hw.kind_sym x h').2.2)
  have h2 : R1 S tpNvar x = false := by
    cases h' : R1 S tpNvar x
    · rfl
    · exact absurd h ((hw.kind_nvar x h').2)
  have h3 : R1 S tpTvar x = false := by
    cases h' : R1 S tpTvar x
    · rfl
    · exact absurd h (hw.kind_tvar x h')
  simp [plabOf, h1, h2, h3, h]

omit hw in
theorem plab_treeOrInt (x : Fin S.card) (h : (plabOf S x).IsTreeOrIntVar) : kT S x ∨ kI S x := by
  unfold plabOf at h
  split_ifs at h with h1 h2 h3 h4 <;> simp_all [PLabel.IsTreeOrIntVar, kT, kI]

omit hw in
theorem plab_var (x : Fin S.card) (h : (plabOf S x).IsVar) : kN S x ∨ kT S x ∨ kI S x := by
  unfold plabOf at h
  split_ifs at h with h1 h2 h3 h4 <;> simp_all [PLabel.IsVar, kN, kT, kI]

omit hw in
theorem plab_not_int (x : Fin S.card) (h : ¬ kI S x) (Z : ℕ) : plabOf S x ≠ .intVar Z := by
  unfold plabOf
  split_ifs <;> simp_all

theorem kind_of_pat (x : Fin S.card) (h : Bd S x ∨ Hd S x) : kS S x ∨ kN S x ∨ kT S x ∨ kI S x := by
  have h' : srtOf S x = .body ∨ srtOf S x = .head := by
    rcases h with h | h
    · exact Or.inl ((hw.body_iff x).mp h)
    · exact Or.inr ((hw.head_iff x).mp h)
  exact (hw.kind_iff x).mp h'

end Labels

/-- `MatchesWithRoot`, with the case of an interval-variable root made explicit. -/
theorem matchesWithRoot_iff (θ : Valuation) (σ : Pattern) (t : OTree ℕ) (v : List ℕ) :
    MatchesWithRoot θ σ t v ↔ ∃ s, t.subtreeAt v = some s ∧
      ((∃ Z, σ = .node (.intVar Z) [] ∧ v ≠ [] ∧ θ.intVal Z = [s]) ∨
       ((∀ Z cs, σ ≠ .node (.intVar Z) cs) ∧ Matches θ σ s)) := by
  unfold MatchesWithRoot
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  rcases σ with ⟨a, cs⟩
  cases a with
  | intVar Z =>
    simp only [OTree.node.injEq, PLabel.intVar.injEq]
    constructor
    · rintro ⟨rfl, h1, h2⟩; exact Or.inl ⟨Z, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro (⟨Z', ⟨rfl, rfl⟩, h1, h2⟩ | ⟨h, -⟩)
      · exact ⟨rfl, h1, h2⟩
      · exact absurd rfl (h Z cs)
  | sym a =>
    simp only [OTree.node.injEq, reduceCtorEq, false_and, false_or]
    simp
  | nodeVar a =>
    simp only [OTree.node.injEq, reduceCtorEq, false_and, false_or]
    simp
  | treeVar a =>
    simp only [OTree.node.injEq, reduceCtorEq, false_and, false_or]
    simp

theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => f a = g b) l₁ l₂ → l₁.map f = l₂.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ => by
    simp only [List.map_cons, h₁, map_eq_of_forall₂ h₂]

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => a ∈ l₁ ∧ R a b) l₁ l₂
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ =>
    List.Forall₂.cons ⟨by simp, h₁⟩ ((forall₂_mem h₂).imp fun _ _ h => ⟨by simp [h.1], h.2⟩)

section Sound

open Classical

variable {S : FinPresentation L} (hw : WF S)
variable {Y Y' : Fin S.card → Prop} {M E SI C : Fin S.card → Fin S.card → Prop}
  {W : Fin S.card → Fin S.card → Fin S.card → Fin S.card → Prop}
  (hk : KS S Y Y' M E SI C W)
include hw hk

/-- Same index: the siblings related by `SI` have the same index. -/
theorem si_idx (p p' c c' : Fin S.card) (hp : Ch S p c) (hp' : Ch S p' c') (h : SI c c') :
    (kids S p).idxOf c = (kids S p').idxOf c' := by
  have key := aligned_idx (kids_pairwise S p) (kids_pairwise S p')
    (fun a b => SI a b ∧ Ch S p a ∧ Ch S p' b)
    (fun a b hab => ⟨(mem_kids S).mpr hab.2.1, (mem_kids S).mpr hab.2.2⟩)
    (fun a b hab => by
      obtain ⟨hs, ha, hb⟩ := hab
      have h3 := (hk.sidef a b hs).2.2.1
      constructor
      · intro h1
        have : ∀ q d, Ch S q a → Ch S q d → ¬ d < a := fun q d hq hd => by
          rw [hw.par_uniq _ _ _ hq ha] at hd; exact h1 d ((mem_kids S).mpr hd)
        intro d hd
        exact h3.mp this p' d hb ((mem_kids S).mp hd)
      · intro h1
        have : ∀ q d, Ch S q b → Ch S q d → ¬ d < b := fun q d hq hd => by
          rw [hw.par_uniq _ _ _ hq hb] at hd; exact h1 d ((mem_kids S).mpr hd)
        intro d hd
        exact h3.mpr this p d ha ((mem_kids S).mp hd))
    (fun a b hab hex => by
      obtain ⟨hs, ha, hb⟩ := hab
      obtain ⟨d, hd, hlt⟩ := hex
      obtain ⟨d, d', ⟨q, hq1, hq2, hq3, hq4⟩, ⟨q', hq1', hq2', hq3', hq4'⟩, hsd⟩ :=
        (hk.sidef a b hs).2.2.2 ⟨p, d, ha, (mem_kids S).mp hd, hlt⟩
      have e1 := hw.par_uniq _ _ _ hq1 ha
      have e2 := hw.par_uniq _ _ _ hq1' hb
      subst e1; subst e2
      refine ⟨d, d', ⟨(mem_kids S).mpr hq2, hq3, fun e he => hq4 e ((mem_kids S).mp he)⟩,
        ⟨(mem_kids S).mpr hq2', hq3', fun e he => hq4' e ((mem_kids S).mp he)⟩, hsd, hq2, hq2'⟩)
  exact key c c' ⟨h, hp, hp'⟩

theorem kids_aligned (x z : Fin S.card) (Q : Fin S.card → Fin S.card → Prop)
    (h₁ : ∀ c, Ch S x c → ∃ c', Ch S z c' ∧ SI c c' ∧ Q c c')
    (h₂ : ∀ c', Ch S z c' → ∃ c, Ch S x c ∧ SI c c') :
    List.Forall₂ Q (kids S x) (kids S z) := by
  apply aligned_forall₂ (kids_pairwise S x) (kids_pairwise S z)
    (fun a b => SI a b ∧ Ch S x a ∧ Ch S z b) Q
  · intro a b ⟨hs, ha, hb⟩
    exact ⟨(mem_kids S).mpr ha, (mem_kids S).mpr hb, si_idx hw hk x z a b ha hb hs⟩
  · intro a ha
    obtain ⟨b, hb, hs, hq⟩ := h₁ a ((mem_kids S).mp ha)
    exact ⟨b, ⟨hs, (mem_kids S).mp ha, hb⟩, hq⟩
  · intro b hb
    obtain ⟨a, ha, hs⟩ := h₂ b ((mem_kids S).mp hb)
    exact ⟨a, hs, ha, (mem_kids S).mp hb⟩

/-- `E` is equality of subtrees. -/
theorem e_sound : ∀ x z, E x z → tau S (numOf S) x = tau S (numOf S) z := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    intro z hxz
    obtain ⟨hn, h1, h2⟩ := hk.edef x z hxz
    have hf := kids_aligned hw hk x z E h1 h2
    rw [tau_eq hw, tau_eq hw, (numEq_iff hw x z).mp hn]
    congr 1
    apply map_eq_of_forall₂
    refine (forall₂_mem hf).imp ?_
    intro a b ⟨ha, hab⟩
    exact ih a (hw.ch_lt _ _ ((mem_kids S).mp ha)) b hab

/-- The image of a pattern node, as a sorted list. -/
noncomputable def block (M : Fin S.card → Fin S.card → Prop) (u : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter fun c => decide (M u c)

omit hw hk in
theorem block_pairwise (u : Fin S.card) : (block M u).Pairwise (· < ·) :=
  (List.sortedLT_finRange _).pairwise.filter _

omit hw hk in
theorem mem_block (u c : Fin S.card) : c ∈ block M u ↔ M u c := by
  simp [block]

theorem w_sound (u₁ u₂ : Fin S.card) (h₁ : kI S u₁) (h₂ : kI S u₂) (hn : NumEq S u₁ u₂) :
    (block M u₁).map (tau S (numOf S)) = (block M u₂).map (tau S (numOf S)) := by
  have hidx := aligned_idx (block_pairwise u₁) (block_pairwise u₂) (W u₁ u₂)
    (fun a b h => ⟨(mem_block u₁ a).mpr (hk.wdef _ _ _ _ h).1,
      (mem_block u₂ b).mpr (hk.wdef _ _ _ _ h).2.1⟩)
    (fun a b h => by
      have h3 := (hk.wdef _ _ _ _ h).2.2.2.1
      constructor
      · intro hf d hd
        exact h3.mp (fun d' hd' => hf d' ((mem_block _ _).mpr hd')) d ((mem_block _ _).mp hd)
      · intro hf d hd
        exact h3.mpr (fun d' hd' => hf d' ((mem_block _ _).mpr hd')) d ((mem_block _ _).mp hd))
    (fun a b h hex => by
      obtain ⟨d, hd, hlt⟩ := hex
      obtain ⟨d₁, d₂, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, hw'⟩ :=
        (hk.wdef _ _ _ _ h).2.2.2.2 ⟨d, (mem_block _ _).mp hd, hlt⟩
      exact ⟨d₁, d₂, ⟨(mem_block _ _).mpr e1, e2, fun e he => e3 e ((mem_block _ _).mp he)⟩,
        ⟨(mem_block _ _).mpr f1, f2, fun e he => f3 e ((mem_block _ _).mp he)⟩, hw'⟩)
  have hf := aligned_forall₂ (block_pairwise u₁) (block_pairwise u₂) (W u₁ u₂) E
    (fun a b h => ⟨(mem_block u₁ a).mpr (hk.wdef _ _ _ _ h).1,
      (mem_block u₂ b).mpr (hk.wdef _ _ _ _ h).2.1, hidx a b h⟩)
    (fun a ha => by
      obtain ⟨b, hb⟩ := hk.civ₁ u₁ u₂ a h₁ h₂ hn ((mem_block _ _).mp ha)
      exact ⟨b, hb, (hk.wdef _ _ _ _ hb).2.2.1⟩)
    (fun b hb => hk.civ₂ u₁ u₂ b h₁ h₂ hn ((mem_block _ _).mp hb))
  apply map_eq_of_forall₂
  exact hf.imp fun a b h => e_sound hw hk a b h

/-- The valuation read off the certificate. -/
noncomputable def theta (S : FinPresentation L) (M : Fin S.card → Fin S.card → Prop) : Valuation where
  nodeVal k := if h : ∃ q : Fin S.card × Fin S.card, kN S q.1 ∧ numOf S q.1 = k ∧ M q.1 q.2
    then numOf S h.choose.2 else 0
  treeVal k := if h : ∃ q : Fin S.card × Fin S.card, kT S q.1 ∧ numOf S q.1 = k ∧ M q.1 q.2
    then tau S (numOf S) h.choose.2 else .node 0 []
  intVal k := if h : ∃ u : Fin S.card, kI S u ∧ numOf S u = k
    then (block M h.choose).map (tau S (numOf S)) else []

theorem theta_nv (u x : Fin S.card) (hu : kN S u) (hm : M u x) :
    (theta S M).nodeVal (numOf S u) = numOf S x := by
  have hex : ∃ q : Fin S.card × Fin S.card, kN S q.1 ∧ numOf S q.1 = numOf S u ∧ M q.1 q.2 :=
    ⟨(u, x), hu, rfl, hm⟩
  simp only [theta, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact (numEq_iff hw _ _).mp (hk.cnv _ _ _ _ h1 hu ((numEq_iff hw _ _).mpr h2) h3 hm)

theorem theta_tv (u x : Fin S.card) (hu : kT S u) (hm : M u x) :
    (theta S M).treeVal (numOf S u) = tau S (numOf S) x := by
  have hex : ∃ q : Fin S.card × Fin S.card, kT S q.1 ∧ numOf S q.1 = numOf S u ∧ M q.1 q.2 :=
    ⟨(u, x), hu, rfl, hm⟩
  simp only [theta, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact e_sound hw hk _ _ (hk.ctv _ _ _ _ h1 hu ((numEq_iff hw _ _).mpr h2) h3 hm)

theorem theta_iv (u : Fin S.card) (hu : kI S u) :
    (theta S M).intVal (numOf S u) = (block M u).map (tau S (numOf S)) := by
  have hex : ∃ u' : Fin S.card, kI S u' ∧ numOf S u' = numOf S u := ⟨u, hu, rfl⟩
  simp only [theta, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  exact w_sound hw hk _ _ h1 hu ((numEq_iff hw _ _).mpr h2)

theorem leaf_kids (u : Fin S.card) (h : kT S u ∨ kI S u) : kids S u = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  exact hk.leaves u c h ((mem_kids S).mp hc)

/-- Sequences of children. -/
theorem seq_sound (u : Fin S.card)
    (ih : ∀ u', u < u' → ∀ x, M u' x → ¬ kI S u' →
      Matches (theta S M) (tau S (plabOf S) u') (tau S (numOf S) x)) :
    ∀ (lu : List (Fin S.card)), (∀ u' ∈ lu, Ch S u u') → lu.Pairwise (· < ·) →
      ∀ (lx : List (Fin S.card)), lx.Pairwise (· < ·) → (∀ c ∈ lx, ∃ u' ∈ lu, M u' c) →
      (∀ u' ∈ lu, ∀ c, M u' c → c ∈ lx) → (∀ u' ∈ lu, ¬ kI S u' → ∃ c, M u' c) →
      MatchesSeq (theta S M) (lu.map (tau S (plabOf S))) (lx.map (tau S (numOf S))) := by
  intro lu
  induction lu with
  | nil =>
    intro _ _ lx _ hcov _ _
    have : lx = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro c hc
      obtain ⟨u', hu', -⟩ := hcov c hc
      simp at hu'
    subst this
    exact MatchesSeq.nil
  | cons u₁ lu ih' =>
    intro hch hsort lx hlx hcov hcont hne
    rw [List.pairwise_cons] at hsort
    have hsib : ∀ u' ∈ lu, ∃ z, Ch S z u₁ ∧ Ch S z u' :=
      fun u' hu' => ⟨u, hch u₁ (by simp), hch u' (by simp [hu'])⟩
    by_cases hI : kI S u₁
    · -- an interval variable
      have hleaf : tau S (plabOf S) u₁ = .node (.intVar (numOf S u₁)) [] := by
        rw [tau_eq hw, leaf_kids hw hk u₁ (Or.inr hI), plab_kI hw u₁ hI]; rfl
      let P : Fin S.card → Bool := fun c => decide (M u₁ c)
      have hsplit := filter_split hlx P (by
        intro c hc d hd hPc hPd
        obtain ⟨u', hu', hmd⟩ := hcov d hd
        rcases List.mem_cons.mp hu' with rfl | hu'
        · simp [P, hmd] at hPd
        · exact hk.mmono _ _ _ _ (by simpa [P] using hPc) hmd (hsort.1 u' hu') (hsib u' hu'))
      have hblock : lx.filter P = block M u₁ := by
        apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (hlx.filter _) (block_pairwise u₁)
        intro c
        rw [mem_block, List.mem_filter]
        exact ⟨fun h => by simpa [P] using h.2, fun h => ⟨hcont u₁ (by simp) c h, by simpa [P] using h⟩⟩
      rw [hsplit, List.map_append, hblock, List.map_cons, hleaf, ← theta_iv hw hk u₁ hI]
      apply MatchesSeq.interval
      apply ih' (fun u' hu' => hch u' (by simp [hu'])) hsort.2 _ (hlx.filter _)
      · intro c hc
        rw [List.mem_filter] at hc
        obtain ⟨u', hu', hm⟩ := hcov c hc.1
        rcases List.mem_cons.mp hu' with rfl | hu'
        · simp [P, hm] at hc
        · exact ⟨u', hu', hm⟩
      · intro u' hu' c hm
        rw [List.mem_filter]
        refine ⟨hcont u' (by simp [hu']) c hm, ?_⟩
        simp only [P, Bool.not_eq_true', decide_eq_false_iff_not]
        intro hm₁
        exact lt_irrefl _ (hk.mmono _ _ _ _ hm₁ hm (hsort.1 u' hu') (hsib u' hu'))
      · exact fun u' hu' => hne u' (by simp [hu'])
    · -- a single node
      obtain ⟨c, hc⟩ := hne u₁ (by simp) hI
      have hcx := hcont u₁ (by simp) c hc
      cases lx with
      | nil => simp at hcx
      | cons a rest =>
        rw [List.pairwise_cons] at hlx
        have hac : a = c := by
          by_contra hne'
          have hcr : c ∈ rest := by
            rcases List.mem_cons.mp hcx with h | h
            · exact absurd h.symm hne'
            · exact h
          have h1 := hlx.1 c hcr
          obtain ⟨u', hu', hm⟩ := hcov a (by simp)
          rcases List.mem_cons.mp hu' with rfl | hu'
          · exact hne' (hk.msing _ _ _ hm hc hI)
          · exact absurd (hk.mmono _ _ _ _ hc hm (hsort.1 u' hu') (hsib u' hu'))
              (not_lt.mpr h1.le)
        subst hac
        rw [List.map_cons, List.map_cons]
        apply MatchesSeq.single
        · exact ih u₁ (hw.ch_lt _ _ (hch u₁ (by simp))) a hc hI
        · apply ih' (fun u' hu' => hch u' (by simp [hu'])) hsort.2 rest hlx.2
          · intro d hd
            obtain ⟨u', hu', hm⟩ := hcov d (by simp [hd])
            rcases List.mem_cons.mp hu' with rfl | hu'
            · have := hk.msing _ _ _ hm hc hI
              subst this
              exact absurd hd (fun h => lt_irrefl _ (hlx.1 _ h))
            · exact ⟨u', hu', hm⟩
          · intro u' hu' d hm
            have hd := hcont u' (by simp [hu']) d hm
            rcases List.mem_cons.mp hd with rfl | hd
            · exact absurd (hk.mmono _ _ _ _ hc hm (hsort.1 u' hu') (hsib u' hu')) (lt_irrefl _)
            · exact hd
          · exact fun u' hu' => hne u' (by simp [hu'])

/-- The match. -/
theorem m_sound : ∀ u x, M u x → ¬ kI S u →
    Matches (theta S M) (tau S (plabOf S) u) (tau S (numOf S) x) := by
  intro u
  induction u using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ u ih =>
    intro x hm hI
    have hpat : Bd S u ∨ Hd S u := by
      rcases hk.mtyp u x hm with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hseq : kS S u ∨ kN S u →
        MatchesSeq (theta S M) ((kids S u).map (tau S (plabOf S)))
          ((kids S x).map (tau S (numOf S))) := by
      intro hsn
      apply seq_sound hw hk u (fun u' h x' h1 h2 => ih u' h x' h1 h2) (kids S u)
        (fun u' hu' => (mem_kids S).mp hu') (kids_pairwise S u) (kids S x) (kids_pairwise S x)
      · intro c hc
        obtain ⟨u', hu', hm'⟩ := hk.mcover u x c hm hsn ((mem_kids S).mp hc)
        exact ⟨u', (mem_kids S).mpr hu', hm'⟩
      · intro u' hu' c hm'
        obtain ⟨pu, pc, h1, h2, h3⟩ := hk.mpar u' c hm' ⟨u, (mem_kids S).mp hu'⟩
        have := hw.par_uniq _ _ _ h1 ((mem_kids S).mp hu')
        subst this
        have := hk.msing _ _ _ h3 hm hI
        subst this
        exact (mem_kids S).mpr h2
      · intro u' hu' hI'
        obtain ⟨c, -, hc⟩ := hk.mne u x u' hm hsn ((mem_kids S).mp hu') hI'
        exact ⟨c, hc⟩
    rcases kind_of_pat hw u hpat with hs | hn | ht | hi
    · rw [tau_eq hw _ u, tau_eq hw _ x, plab_kS hw u hs,
        (numEq_iff hw u x).mp (hk.msym u x hm hs)]
      exact Matches.sym _ _ _ (hseq (Or.inl hs))
    · rw [tau_eq hw _ u, tau_eq hw _ x, plab_kN hw u hn, ← theta_nv hw hk u x hn hm]
      exact Matches.nodeVar _ _ _ (hseq (Or.inr hn))
    · rw [tau_eq hw _ u, plab_kT hw u ht, leaf_kids hw hk u (Or.inl ht), List.map_nil,
        ← theta_tv hw hk u x ht hm]
      exact Matches.treeVar _
    · exact absurd hi hI

/-- The path to the chosen nodes. -/
theorem c_sound (yv yv' : Fin S.card) (hy : Y yv) (hy' : Y' yv') :
    ∀ x x', C x x' → ∃ p : List ℕ, (tau S (numOf S) x).subtreeAt p = some (tau S (numOf S) yv) ∧
      (tau S (numOf S) x').subtreeAt p = some (tau S (numOf S) yv') ∧
      tau S (numOf S) x' = (tau S (numOf S) x).replaceAt p (tau S (numOf S) yv') ∧
      (p = [] → x = yv) := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    intro x' hc
    by_cases hY : Y x
    · have e1 := hk.yuniq _ _ hY hy
      have e2 := hk.yuniq' _ _ (hk.cY x x' hc hY) hy'
      subst e1; subst e2
      exact ⟨[], rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨hn, h1, h2, c, c', hc1, hc2, hsi, hcc, hE⟩ := hk.cstep x x' hc hY
    have hf := kids_aligned hw hk x x' SI (fun d hd => by
      obtain ⟨d', hd', hs⟩ := h1 d hd; exact ⟨d', hd', hs, hs⟩) h2
    have hlen := hf.length_eq
    set j := (kids S x).idxOf c with hj
    have hj' : (kids S x').idxOf c' = j := (si_idx hw hk x x' c c' hc1 hc2 hsi).symm
    have hjl : j < (kids S x).length := List.idxOf_lt_length_of_mem ((mem_kids S).mpr hc1)
    have hgj : (kids S x)[j] = c := List.getElem_idxOf hjl
    have hjl' : j < (kids S x').length := by omega
    have hgj' : (kids S x')[j] = c' := by
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_kids S).mpr hc2))
      simp only [hj'] at this
      exact this
    obtain ⟨p', hp1, hp2, hp3, -⟩ := ih c (hw.ch_lt _ _ hc1) c' hcc
    refine ⟨j :: p', ?_, ?_, ?_, fun h => by simp at h⟩
    · rw [tau_eq hw _ x, OTree.subtreeAt]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjl, hgj, Option.map_some]
      exact hp1
    · rw [tau_eq hw _ x', OTree.subtreeAt]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjl', hgj', Option.map_some]
      exact hp2
    · rw [tau_eq hw _ x', tau_eq hw _ x, OTree.replaceAt, (numEq_iff hw x x').mp hn]
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp only [List.getElem_mapIdx, List.getElem_map]
        have hil : i < (kids S x).length := by simpa using hi₂
        have hil' : i < (kids S x').length := by simpa using hi₁
        split_ifs with hij
        · subst hij
          simp only [hgj, hgj']
          exact hp3
        · have hsi' : SI (kids S x)[i] (kids S x')[i] := by
            rw [List.forall₂_iff_get] at hf
            simpa using hf.2 i hil hil'
          have hne : (kids S x)[i] ≠ c := by
            intro h
            apply hij
            rw [← h, List.Nodup.idxOf_getElem (kids_pairwise S x).nodup] at hj
            exact hj.symm
          exact (e_sound hw hk _ _ (hE _ _ ((mem_kids S).mp (List.getElem_mem hil))
            ((mem_kids S).mp (List.getElem_mem hil')) hsi' hne)).symm

/-- **Soundness of the certificate.** -/
theorem sound : IsYes (decodeStd S) := by
  obtain ⟨rB, rH, rS, rT, hB, hH, hS, hT, hdec⟩ := decodeStd_eq hw
  rw [hdec]
  obtain ⟨yv, hy⟩ := hk.yex
  obtain ⟨yv', hy'⟩ := hk.yex'
  have hBd : Bd S rB := (hw.body_iff rB).mpr hB.1
  have hHd : Hd S rH := (hw.head_iff rH).mpr hH.1
  have hcr := hk.croot rS rT ((hw.src_iff rS).mpr hS.1) hS.2.1 ((hw.tgt_iff rT).mpr hT.1) hT.2.1
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := c_sound hw hk yv yv' hy hy' rS rT hcr
  -- the roots of the patterns
  have hroot : ∀ (r : Fin S.card) (Yr : Fin S.card → Prop) (yr t : Fin S.card),
      (∀ x, M r x ↔ Yr x) → Yr yr → (∀ y, Yr y → y = yr) → (kI S r → ∃ z, Ch S z yr) →
      (∀ z, ¬ Ch S z t) → (p = [] → t = yr) → (tau S (numOf S) t).subtreeAt p = some (tau S (numOf S) yr) →
      MatchesWithRoot (theta S M) (tau S (plabOf S) r) (tau S (numOf S) t) p := by
    intro r Yr yr t hM hyr huniq hiv htr hpt hsub
    rw [matchesWithRoot_iff]
    refine ⟨_, hsub, ?_⟩
    by_cases hI : kI S r
    · left
      refine ⟨numOf S r, ?_, ?_, ?_⟩
      · rw [tau_eq hw, leaf_kids hw hk r (Or.inr hI), plab_kI hw r hI]; rfl
      · intro h
        obtain ⟨z, hz⟩ := hiv hI
        rw [← hpt h] at hz
        exact htr z hz
      · rw [theta_iv hw hk r hI]
        have : block M r = [yr] := by
          apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (block_pairwise r) (by simp)
          intro c
          rw [mem_block, hM, List.mem_singleton]
          exact ⟨huniq c, fun h => h ▸ hyr⟩
        rw [this]; rfl
    · right
      refine ⟨fun Z cs h => ?_, m_sound hw hk r yr ((hM yr).mpr hyr) hI⟩
      rw [tau_eq hw] at h
      exact plab_not_int r hI Z (OTree.node.inj h).1
  refine ⟨?_, ?_, ?_, theta S M, p, ?_, ?_, _, hp2, hp3⟩
  · -- the body is well-formed
    intro s hs hl
    obtain ⟨y, -, rfl⟩ := (mem_subtrees hw _ rB s).mp hs
    rw [label_tau hw] at hl
    rw [children_tau hw, leaf_kids hw hk y (plab_treeOrInt y hl), List.map_nil]
  · intro s hs hl
    obtain ⟨y, -, rfl⟩ := (mem_subtrees hw _ rH s).mp hs
    rw [label_tau hw] at hl
    rw [children_tau hw, leaf_kids hw hk y (plab_treeOrInt y hl), List.map_nil]
  · -- the variables of the head occur in the body
    intro l hl hv
    obtain ⟨y, hy, rfl⟩ := (mem_labels hw _ rH l).mp hl
    have hyH : Hd S y := (hw.head_iff y).mpr ((desc_srt hw hy).symm.trans hH.1)
    have hk' := plab_var y hv
    obtain ⟨u', hu', e1, e2, e3, hn⟩ := hk.hvars y hyH hk'
    rw [mem_labels hw]
    refine ⟨u', desc_root hw hB u' ((hw.body_iff u').mp hu'), ?_⟩
    rcases hk' with h | h | h
    · rw [plab_kN hw y h, plab_kN hw u' (e1.mp h), (numEq_iff hw _ _).mp hn]
    · rw [plab_kT hw y h, plab_kT hw u' (e2.mp h), (numEq_iff hw _ _).mp hn]
    · rw [plab_kI hw y h, plab_kI hw u' (e3.mp h), (numEq_iff hw _ _).mp hn]
  · exact hroot rB Y yv rS (fun x => hk.mrootB rB x hBd hB.2.1) hy
      (fun y h => hk.yuniq _ _ h hy) (fun h => hk.ivrootB rB yv hBd hB.2.1 h hy) hS.2.1 hp4 hp1
  · have hp4' : p = [] → rT = yv' := by
      intro h
      have hyv : rS = yv := hp4 h
      have := hk.cY rS rT hcr (hyv ▸ hy)
      exact hk.yuniq' _ _ this hy'
    exact hroot rH Y' yv' rT (fun x => hk.mrootH rH x hHd hH.2.1) hy'
      (fun y h => hk.yuniq' _ _ h hy') (fun h => hk.ivrootH rH yv' hHd hH.2.1 h hy') hT.2.1 hp4' hp2

end Sound

end PF
