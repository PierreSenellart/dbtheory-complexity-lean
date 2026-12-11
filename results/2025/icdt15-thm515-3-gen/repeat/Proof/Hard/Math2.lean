import Proof.Hard.Math1

/-!
# The hardness instance is a yes-instance iff the quantified formula is true
-/

set_option linter.unusedSimpArgs false

namespace Hard

open Problem

variable {A : Type}

namespace QData

open Classical

variable {D : QData A}

theorem answers_bool {p : CQ} (hp : p.answer = []) {I : Finset Atom} :
    Answers p I [] ↔ ∃ h, ∀ α ∈ p.body, renameAtom h α ∈ I := by
  simp [Answers, hp]

theorem renameAtom_fst (h : ℕ → ℕ) (α : Atom) : (renameAtom h α).1 = α.1 := rfl

/-- A fact of the positive example with a symbol of class `κ` comes from `pf κ`. -/
theorem posEx_sym (hD : D.Good) {κ : Cls A} {β : Atom} (hβ : β ∈ D.posEx.facts)
    (hs : β.1 ∈ D.symsOf κ) : β ∈ D.pf κ := by
  rcases mem_posEx.mp hβ with ⟨κ', -, h⟩ | h
  · have := symsOf_inj hD (pf_sym h).1 hs; subst this; exact h
  · exact absurd ((pathF_atom h).1 ▸ hs) (sR_not_mem_symsOf κ)

theorem mainNeg_sym (hD : D.Good) {κ : Cls A} {β : Atom} (hβ : β ∈ D.mainNeg.facts)
    (hs : β.1 ∈ D.symsOf κ) : β ∈ D.nf κ := by
  rcases mem_mainNeg.mp hβ with ⟨κ', -, h⟩ | h
  · have := symsOf_inj hD (nf_sym h).1 hs; subst this; exact h
  · exact absurd ((pathF_atom h).1 ▸ hs) (sR_not_mem_symsOf κ)

theorem forceNeg_sym (hD : D.Good) {κ : Cls A} {β : Atom} (hβ : β ∈ (D.forceNeg κ).facts)
    (hs : β.1 ∈ D.symsOf κ) : False := by
  rcases mem_forceNeg.mp hβ with h | h
  · obtain ⟨κ', -, hne, h1, -⟩ := mf_sym h
    exact hne (symsOf_inj hD h1 hs)
  · exact sR_not_mem_symsOf κ ((pathF_atom h).1 ▸ hs)

theorem pf_names {κ : Cls A} {α : Atom} (h : α ∈ D.pf κ) :
    ∀ w ∈ α.2, ∃ j l, w = nm (un j ++ l) := by
  have hpK : ∃ j l, pK = nm (un j ++ l) := ⟨0, [], by simp [pK]⟩
  cases κ with
  | K c =>
    simp only [pf, List.mem_singleton] at h; subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨_, _, rfl⟩
    · exact hpK
  | E b c x =>
    cases b <;> simp only [pf, List.mem_singleton] at h <;> subst h <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;> rintro w (rfl | rfl) <;>
      exact ⟨_, _, rfl⟩
  | X x =>
    simp only [pf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro w (rfl | rfl)
    all_goals first | exact ⟨_, _, rfl⟩ | exact hpK

/-! ### The candidate -/

theorem cand_inL : InLanguage D.inst D.cand := by
  rw [inLanguage_iff]
  refine ⟨rfl, fun α hα => ?_⟩
  obtain ⟨h1, u, v, h2, -⟩ := pathF_atom hα
  exact ⟨by simp [syms, h1], by simp [h2]⟩

theorem sR_facts_mainNeg (hD : D.Good) :
    ∀ β ∈ D.mainNeg.facts.toFinset, β.1 = sR → ∃ e < D.d, β = (sR, [pi e, pi (e + 1)]) := by
  intro β hβ hs
  rw [List.mem_toFinset] at hβ
  rcases mem_mainNeg.mp hβ with ⟨κ, -, h⟩ | h
  · exact absurd (hs ▸ (nf_sym h).1) (sR_not_mem_symsOf κ)
  · exact mem_pathF.mp h

theorem sR_facts_forceNeg (hD : D.Good) (κ : Cls A) :
    ∀ β ∈ (D.forceNeg κ).facts.toFinset, β.1 = sR → ∃ e < D.d, β = (sR, [pi e, pi (e + 1)]) := by
  intro β hβ hs
  rw [List.mem_toFinset] at hβ
  rcases mem_forceNeg.mp hβ with h | h
  · obtain ⟨κ', -, -, h1, -⟩ := mf_sym h
    exact absurd (hs ▸ h1) (sR_not_mem_symsOf κ')
  · exact mem_pathF.mp h

theorem neg_tuple {e : DataExample} (he : e ∈ D.inst.neg) : e.tuple = [] := by
  simp only [inst, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨κ, -, rfl⟩ <;> rfl

theorem cand_fits (hD : D.Good) : Fits D.cand D.inst.pos D.inst.neg := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [inst, List.mem_singleton] at he; subst he
    show Answers _ _ []
    rw [answers_bool rfl]
    refine ⟨id, fun α hα => ?_⟩
    rw [renameAtom_id, List.mem_toFinset, mem_posEx]; exact Or.inr hα
  · intro e he hans
    rw [neg_tuple he, answers_bool (p := D.cand) rfl] at hans
    obtain ⟨h, hh⟩ := hans
    simp only [inst, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨κ, -, rfl⟩
    · have := path_noHom (sR_facts_mainNeg hD) hh (by omega); omega
    · have := path_noHom (sR_facts_forceNeg hD κ) hh (by omega); omega

theorem cand_gen (hD : D.Good) : GenCandidate D.inst D.cand :=
  ⟨cand_fits hD, contained_of_inLanguage cand_inL⟩

theorem cand_core : IsCoreExample (canonicalFacts D.cand) D.cand.answer := pathF_core _

theorem editDist_cand :
    editDist D.qmax D.cand = (canonicalFacts D.qmax).card + (D.d + 1) := by
  rw [editDist_qmax rfl (fun α hα => (pathF_atom hα).2), mc_of_core cand_core]
  simp [canonicalFacts, cand, card_pathF]

/-- Fitting queries of the language have no reflexive binary atom. -/
theorem irr_of_fits {p : CQ} (hp : InLanguage D.inst p) (hf : Fits p D.inst.pos D.inst.neg) :
    ∀ α ∈ p.body, ∃ u v, α.2 = [u, v] ∧ u ≠ v := by
  rw [inLanguage_iff] at hp
  have := hf.1 D.posEx (by simp [inst])
  change Answers _ _ [] at this
  rw [answers_bool hp.1] at this
  obtain ⟨h, hh⟩ := this
  intro α hα
  obtain ⟨u, v, he⟩ := atom_pair (hp.2 α hα).2
  refine ⟨u, v, by rw [he], fun huv => ?_⟩
  have h1 := hh α hα
  rw [he, renameAtom_pair, List.mem_toFinset, mem_posEx] at h1
  subst huv
  rcases h1 with ⟨κ, -, h1⟩ | h1
  · obtain ⟨-, u', v', h2, hne⟩ := pf_sym h1
    simp only [List.cons.injEq, and_true] at h2
    exact hne (h2.1.symm.trans h2.2)
  · obtain ⟨-, u', v', h2, hne⟩ := pathF_atom h1
    simp only [List.cons.injEq, and_true] at h2
    exact hne (h2.1.symm.trans h2.2)

/-! ### Replacing a query by its core -/

theorem core_query {p : CQ} {C : Finset Atom} (hC : IsCoreOf p C) (hp : InLanguage D.inst p) :
    InLanguage D.inst ⟨p.answer, C.toList⟩ ∧
    (Fits p D.inst.pos D.inst.neg ↔ Fits ⟨p.answer, C.toList⟩ D.inst.pos D.inst.neg) ∧
    (canonicalFacts (⟨p.answer, C.toList⟩ : CQ)).card = C.card := by
  have hcf : canonicalFacts (⟨p.answer, C.toList⟩ : CQ) = C := by
    simp [canonicalFacts]
  obtain ⟨hsub, -, ⟨f, hf⟩, -⟩ := hC
  refine ⟨?_, ?_, by rw [hcf]⟩
  · rw [inLanguage_iff] at hp ⊢
    refine ⟨hp.1, fun α hα => hp.2 α ?_⟩
    rw [Finset.mem_toList] at hα
    exact mem_canonicalFacts.mp (hsub hα)
  · refine fits_congr (f := f) (g := id) ?_ ?_ _ _
    · rw [hcf]; exact hf
    · rw [hcf]; exact isHom_id_of_subset hsub _

/-! ### The gadget -/

/-- The query `Q_ν0` of the intended solutions. -/
noncomputable def qf (ν0 : A → Prop) : Cls A → List Atom
  | .X x => if ν0 x then [(D.sT x, [D.pZ x, pK])] else [(D.sF x, [D.pZ x, pK])]
  | κ => D.pf κ

theorem qf_sub {ν0 : A → Prop} {κ : Cls A} {α : Atom} (h : α ∈ D.qf ν0 κ) : α ∈ D.pf κ := by
  cases κ with
  | X x =>
    simp only [qf] at h
    split at h <;> simp only [List.mem_singleton] at h <;> subst h <;> simp [pf]
  | _ => exact h

theorem qf_ex (ν0 : A → Prop) (κ : Cls A) : ∃ α ∈ D.qf ν0 κ, α.1 ∈ D.symsOf κ := by
  cases κ with
  | K c => exact ⟨(D.sK c, [D.pU c, pK]), by simp [qf, pf], by simp [symsOf]⟩
  | E b c x =>
    cases b
    · exact ⟨(D.sE false c x, [D.pU c, D.pZ x]), by simp [qf, pf], by simp [symsOf]⟩
    · exact ⟨(D.sE true c x, [D.pU c, D.pW x]), by simp [qf, pf], by simp [symsOf]⟩
  | X x =>
    by_cases h : ν0 x
    · exact ⟨(D.sT x, [D.pZ x, pK]), by simp [qf, h], by simp [symsOf]⟩
    · exact ⟨(D.sF x, [D.pZ x, pK]), by simp [qf, h], by simp [symsOf]⟩

theorem length_qf (ν0 : A → Prop) (κ : Cls A) : (D.qf ν0 κ).length = 1 := by
  cases κ with
  | K c => rfl
  | E b c x => cases b <;> rfl
  | X x => simp only [qf]; split <;> rfl

theorem length_flatMap_one {α β : Type} (l : List α) (f : α → List β)
    (hf : ∀ a, (f a).length = 1) : (l.flatMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; omega

theorem mem_occs (hD : D.Good) {c : A} {o : Occ A} : o ∈ D.occs c ↔
    (∃ x, o = Occ.p x false ∧ D.pos c x ∧ D.b0 x) ∨ (∃ x, o = Occ.p x true ∧ D.pos c x ∧ D.b1 x) ∨
      (∃ x, o = Occ.n x ∧ D.neg c x) := by
  simp only [occs, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨x, -, h⟩
    rcases h with (h | h) | h <;> split at h <;> simp only [List.mem_singleton,
      List.not_mem_nil] at h
    · exact Or.inl ⟨x, h, by assumption⟩
    · exact Or.inr (Or.inl ⟨x, h, by assumption⟩)
    · exact Or.inr (Or.inr ⟨x, h, by assumption⟩)
  · rintro (⟨x, rfl, h⟩ | ⟨x, rfl, h⟩ | ⟨x, rfl, h⟩)
    · exact ⟨x, hD.mem x, Or.inl (Or.inl (by simp [h]))⟩
    · exact ⟨x, hD.mem x, Or.inl (Or.inr (by simp [h]))⟩
    · exact ⟨x, hD.mem x, Or.inr (by simp [h])⟩

theorem occNm_inj (hD : D.Good) {c c' : A} {o o' : Occ A} (h : D.occNm c o = D.occNm c' o') :
    c = c' ∧ o = o' := by
  cases o with
  | p x b =>
    cases o' with
    | p x' b' =>
      have := nm3_inj hD h
      refine ⟨this.2.1, ?_⟩
      have hb : b = b' := by cases b <;> cases b' <;> simp_all
      rw [this.2.2, hb]
    | n x' =>
      have := (nm3_inj hD h).1
      cases b <;> simp at this
  | n x =>
    cases o' with
    | p x' b' =>
      have := (nm3_inj hD h).1
      cases b' <;> simp at this
    | n x' =>
      have := nm3_inj hD h
      exact ⟨this.2.1, by rw [this.2.2]⟩

theorem nOne_ne_nZero : nOne ≠ nZero := fun h => by
  have := nm_un_inj₁ h; omega

theorem mem_allowed {o : Occ A} {b : Bool} {x : A} {v : ℕ} :
    v ∈ allowed o b x ↔ (o ≠ Occ.n x ∧ v = nOne) ∨ (o ≠ Occ.p x b ∧ v = nZero) := by
  unfold allowed
  by_cases h1 : o = Occ.n x <;> by_cases h2 : o = Occ.p x b <;> simp [h1, h2]

theorem nf_K (_hD : D.Good) {c : A} {w v : ℕ} :
    (D.sK c, [w, v]) ∈ D.nf (Cls.K c) ↔ ∃ o ∈ D.occs c, w = D.occNm c o ∧ v = nA := by
  simp only [nf, List.mem_map, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
  constructor
  · rintro ⟨o, ho, h1, h2⟩; exact ⟨o, ho, h1.symm, h2.symm⟩
  · rintro ⟨o, ho, h1, h2⟩; exact ⟨o, ho, h1.symm, h2.symm⟩

theorem nf_E (_hD : D.Good) {b : Bool} {c x : A} {w v : ℕ} :
    (D.sE b c x, [w, v]) ∈ D.nf (Cls.E b c x) ↔
      ∃ o ∈ D.occs c, w = D.occNm c o ∧ v ∈ allowed o b x := by
  simp only [nf, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.cons.injEq, and_true,
    true_and]
  constructor
  · rintro ⟨o, ho, v', hv', h1, h2⟩; exact ⟨o, ho, h1.symm, h2 ▸ hv'⟩
  · rintro ⟨o, ho, h1, h2⟩; exact ⟨o, ho, v, h2, h1.symm, rfl⟩

theorem nf_T (hD : D.Good) {x : A} {w v : ℕ} :
    (D.sT x, [w, v]) ∈ D.nf (Cls.X x) ↔ w = nOne ∧ v = nA := by
  simp only [nf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.cons.injEq, and_true, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h, -⟩)
    · exact ⟨h1, h2⟩
    · exact absurd h (sT_ne_sF _ _)
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩

theorem nf_F (hD : D.Good) {x : A} {w v : ℕ} :
    (D.sF x, [w, v]) ∈ D.nf (Cls.X x) ↔ w = nZero ∧ v = nA := by
  simp only [nf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.cons.injEq, and_true, true_and]
  constructor
  · rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact absurd h.symm (sT_ne_sF _ _)
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩

theorem mem_body_qf {ν0 : A → Prop} {α : Atom} :
    α ∈ (⟨[], D.cls.flatMap (D.qf ν0)⟩ : CQ).body ↔ ∃ κ ∈ D.cls, α ∈ D.qf ν0 κ := by
  simp [List.mem_flatMap]

/-- The direction `∃ ν0 ∀ ν1 ¬ cnf → small fitting query`. -/
theorem small_fit_of (hD : D.Good) {ν0 : A → Prop} (hν : ∀ ν1, ¬ D.cnf ν0 ν1) :
    ∃ p, InLanguage D.inst p ∧ Fits p D.inst.pos D.inst.neg ∧
      (canonicalFacts p).card ≤ D.d := by
  let p : CQ := ⟨[], D.cls.flatMap (D.qf ν0)⟩
  have hbody : ∀ α ∈ p.body, ∃ κ ∈ D.cls, α ∈ D.qf ν0 κ := fun α hα => mem_body_qf.mp hα
  refine ⟨p, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [inLanguage_iff]
    refine ⟨rfl, fun α hα => ?_⟩
    obtain ⟨κ, hκ, h⟩ := hbody α hα
    obtain ⟨h1, u, v, h2, -⟩ := pf_sym (qf_sub h)
    exact ⟨mem_syms_of_cls hκ h1, by simp [h2]⟩
  · intro e he
    simp only [inst, List.mem_singleton] at he; subst he
    show Answers _ _ []
    rw [answers_bool rfl]
    refine ⟨id, fun α hα => ?_⟩
    obtain ⟨κ, hκ, h⟩ := hbody α hα
    rw [renameAtom_id, List.mem_toFinset, mem_posEx]
    exact Or.inl ⟨κ, hκ, qf_sub h⟩
  · intro e he hans
    rw [neg_tuple he, answers_bool (p := p) rfl] at hans
    obtain ⟨g, hg⟩ := hans
    simp only [inst, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨κ, hκ, rfl⟩
    · -- the main negative example: read off a satisfying `ν1`
      apply hν (fun y => g (D.pW y) = nOne)
      intro c hc
      have hK : Cls.K c ∈ D.cls := (mem_cls hD).mpr hc
      have hKa : (D.sK c, [D.pU c, pK]) ∈ p.body := mem_body_qf.mpr ⟨_, hK, by simp [qf, pf]⟩
      have := mainNeg_sym hD (List.mem_toFinset.mp (hg _ hKa)) (κ := Cls.K c) (by simp [symsOf, renameAtom])
      rw [renameAtom_pair, nf_K hD] at this
      obtain ⟨o, ho, hgu, hgk⟩ := this
      -- the X-atoms of `p`
      have hX : ∀ x, D.b0 x → (ν0 x ↔ g (D.pZ x) = nOne) := by
        intro x hx
        have hXc : Cls.X x ∈ D.cls := (mem_cls hD).mpr hx
        by_cases h0 : ν0 x
        · have ha : (D.sT x, [D.pZ x, pK]) ∈ p.body :=
            mem_body_qf.mpr ⟨_, hXc, by simp [qf, h0]⟩
          have := mainNeg_sym hD (List.mem_toFinset.mp (hg _ ha)) (κ := Cls.X x)
            (by simp [symsOf, renameAtom])
          rw [renameAtom_pair, nf_T hD] at this
          exact ⟨fun _ => this.1, fun _ => h0⟩
        · have ha : (D.sF x, [D.pZ x, pK]) ∈ p.body :=
            mem_body_qf.mpr ⟨_, hXc, by simp [qf, h0]⟩
          have := mainNeg_sym hD (List.mem_toFinset.mp (hg _ ha)) (κ := Cls.X x)
            (by simp [symsOf, renameAtom])
          rw [renameAtom_pair, nf_F hD] at this
          exact ⟨fun h => absurd h h0, fun h => absurd (h.symm.trans this.1) nOne_ne_nZero⟩
      have hE : ∀ (b : Bool) x, (b = false → D.b0 x) → (b = true → D.b1 x) →
          g (if b then D.pW x else D.pZ x) ∈ allowed o b x := by
        intro b x h0 h1
        have hEc : Cls.E b c x ∈ D.cls := by
          rw [mem_cls hD]; cases b <;> simp_all [clsOk]
        have ha : (D.sE b c x, [D.pU c, if b then D.pW x else D.pZ x]) ∈ p.body := by
          refine mem_body_qf.mpr ⟨_, hEc, ?_⟩
          cases b <;> simp [qf, pf]
        have := mainNeg_sym hD (List.mem_toFinset.mp (hg _ ha)) (κ := Cls.E b c x)
          (by simp [symsOf, renameAtom])
        rw [renameAtom_pair, nf_E hD] at this
        obtain ⟨o', -, h1, h2⟩ := this
        rw [hgu] at h1
        rw [(occNm_inj hD h1).2]; exact h2
      rcases (mem_occs hD).mp ho with ⟨x, rfl, hpx, hbx⟩ | ⟨x, rfl, hpx, hbx⟩ | ⟨x, rfl, hnx⟩
      · refine ⟨x, Or.inl ⟨hpx, Or.inl ⟨hbx, ?_⟩⟩⟩
        have := hE false x (fun _ => hbx) (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, mem_allowed] at this
        rcases this with ⟨-, h⟩ | ⟨h, -⟩
        · exact (hX x hbx).mpr h
        · exact absurd rfl h
      · refine ⟨x, Or.inl ⟨hpx, Or.inr ⟨hbx, ?_⟩⟩⟩
        have := hE true x (by simp) (fun _ => hbx)
        simp only [↓reduceIte, mem_allowed] at this
        rcases this with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd rfl h
      · refine ⟨x, Or.inr ⟨hnx, ?_⟩⟩
        rintro (⟨hb0, h0⟩ | ⟨hb1, h1⟩)
        · have := hE false x (fun _ => hb0) (by simp)
          simp only [Bool.false_eq_true, ↓reduceIte, mem_allowed] at this
          rcases this with ⟨h, -⟩ | ⟨-, h⟩
          · exact h rfl
          · exact nOne_ne_nZero (((hX x hb0).mp h0).symm.trans h)
        · have := hE true x (by simp) (fun _ => hb1)
          simp only [↓reduceIte, mem_allowed] at this
          rcases this with ⟨h, -⟩ | ⟨-, h⟩
          · exact h rfl
          · exact nOne_ne_nZero (h1.symm.trans h)
    · obtain ⟨α, hα, hs⟩ := qf_ex ν0 κ
      have := hg α (mem_body_qf.mpr ⟨κ, hκ, hα⟩)
      exact forceNeg_sym hD (List.mem_toFinset.mp this) (by rw [renameAtom_fst]; exact hs)
  · calc (canonicalFacts p).card ≤ p.body.length := List.toFinset_card_le _
      _ = D.d := length_flatMap_one _ _ (length_qf ν0)

end QData

end Hard
