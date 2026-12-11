import Proof.HardInstance

/-!
# Correctness of the hardness reduction
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-! ## Counting atoms in classes -/

theorem card_classes {C : Finset Atom} {cls : List (List ℕ)} (hnd : cls.Nodup)
    (hdisj : ∀ K ∈ cls, ∀ K' ∈ cls, ∀ s ∈ K, s ∈ K' → K = K')
    (hmeet : ∀ K ∈ cls, ∃ α ∈ C, α.1 ∈ K) :
    cls.length ≤ C.card ∧
      (C.card ≤ cls.length → ∀ K ∈ cls, ∀ α ∈ C, ∀ β ∈ C, α.1 ∈ K → β.1 ∈ K → α = β) := by
  classical
  choose! f hfC hfK using hmeet
  have hinj : Set.InjOn f (cls.toFinset : Set (List ℕ)) := by
    intro K hK K' hK' he
    have hK := List.mem_toFinset.mp (Finset.mem_coe.mp hK)
    have hK' := List.mem_toFinset.mp (Finset.mem_coe.mp hK')
    exact hdisj K hK K' hK' _ (hfK K hK) (he ▸ hfK K' hK')
  have hmaps : ∀ K ∈ cls.toFinset, f K ∈ C := fun K hK => hfC K (List.mem_toFinset.mp hK)
  have hcard : cls.toFinset.card = cls.length := List.toFinset_card_of_nodup hnd
  have h1 : cls.length ≤ C.card := hcard ▸ Finset.card_le_card_of_injOn f hmaps hinj
  refine ⟨h1, fun hle K hK α hα β hβ hαK hβK => ?_⟩
  have himg : cls.toFinset.image f = C := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps K hK
    · rw [Finset.card_image_of_injOn hinj, hcard]; exact hle
  have key : ∀ γ ∈ C, γ.1 ∈ K → γ = f K := by
    intro γ hγ hγK
    rw [← himg] at hγ
    obtain ⟨K1, hK1, rfl⟩ := Finset.mem_image.mp hγ
    have hK1' := List.mem_toFinset.mp hK1
    rw [hdisj K hK K1 hK1' _ hγK (hfK K1 hK1')]
  rw [key α hα hαK, key β hβ hβK]

/-! ## Non-reflexive atoms -/

/-- An atom with two distinct arguments. -/
def NR (α : Atom) : Prop := ∃ x ∈ α.2, ∃ y ∈ α.2, x ≠ y

theorem NR.of_rename {h : ℕ → ℕ} {α : Atom} (hα : NR (renameAtom h α)) : NR α := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hα
  simp only [renameAtom_snd, List.mem_map] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨x, hx, y, hy, fun h => hxy (h ▸ rfl)⟩

theorem NR.rename {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) {α : Atom} (hα : NR α) :
    NR (renameAtom ρ α) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hα
  exact ⟨ρ x, by simpa using ⟨x, hx, rfl⟩, ρ y, by simpa using ⟨y, hy, rfl⟩,
    fun h => hxy (hρ h)⟩

theorem not_NR_zeroAtom (s : ℕ × ℕ) : ¬ NR (zeroAtom s) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  simp only [zeroAtom, List.mem_replicate] at hx hy
  exact hxy (hx.2.trans hy.2.symm)

theorem NR_posFacts (a : PrenexQBF) : ∀ α ∈ posFacts a, NR α := by
  intro α hα
  simp only [posFacts, gadget_eq, List.mem_append, List.mem_cons, List.mem_flatMap] at hα
  rcases hα with hα | rfl | rfl | rfl | ⟨v, -, hα⟩
  · exact gad_nonrefl _ _ α hα
  · exact ⟨nd 0, by simp [rootFact], u, by simp [rootFact], by simp [nd, u]⟩
  · exact ⟨dd, by simp [dumT], u, by simp [dumT], by simp [dd, u]⟩
  · exact ⟨dd, by simp [dumF], u, by simp [dumF], by simp [dd, u]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl
    · exact ⟨ev v, by simp [litT], u, by simp [litT], by simp [ev, u]⟩
    · exact ⟨ev v, by simp [litF], u, by simp [litF], by simp [ev, u]⟩

/-- The canonical facts of `qmax`. -/
abbrev qF (a : PrenexQBF) : Finset Atom := canonicalFacts (qmax a)

theorem disjoint_qF {a : PrenexQBF} {C : Finset Atom} (hC : ∀ α ∈ C, NR α) (ρ : Equiv.Perm ℕ) :
    Disjoint (qF a) (C.image (renameAtom ρ)) := by
  rw [Finset.disjoint_left]
  intro β hβ hβ'
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ'
  simp only [qF, canonicalFacts, qmax, List.mem_toFinset, List.mem_map] at hβ
  obtain ⟨s, -, hs⟩ := hβ
  exact not_NR_zeroAtom s (hs ▸ (hC α hα).rename ρ.injective)

theorem card_symmDiff_qF {a : PrenexQBF} {C : Finset Atom} (hC : ∀ α ∈ C, NR α)
    (ρ : Equiv.Perm ℕ) :
    (symmDiff (qF a) (C.image (renameAtom ρ))).card = (qF a).card + C.card := by
  rw [(disjoint_qF hC ρ).symmDiff_eq_sup, Finset.sup_eq_union,
    Finset.card_union_of_disjoint (disjoint_qF hC ρ), card_image_renameAtom_perm]

/-! ## Facts about the instance -/

theorem mem_schema_of_annotated {a : PrenexQBF} {α : Atom} (h : α ∈ annotatedAtoms (red a)) :
    (α.1, α.2.length) ∈ schema (red a) :=
  List.mem_map_of_mem (f := fun α : Atom => (α.1, α.2.length)) h

theorem table_functional (a : PrenexQBF) {s : ℕ} {n n' : ℕ} (h : (s, n) ∈ table a)
    (h' : (s, n') ∈ table a) : n = n' := by
  have := List.inj_on_of_nodup_map (nodup_map_fst_table a) h h' rfl
  simpa using this

theorem wellFormed_red (a : PrenexQBF) : WellFormed (red a) := by
  refine ⟨⟨by simp [red, qmax], by simp [red, qmax], by simp [red, qmax], fun α hα => ?_⟩, ?_, ?_⟩
  · exact mem_schema_of_annotated (mem_annotated_red.mpr (Or.inl hα))
  · intro α hα β hβ he
    have h1 := mem_table_of_mem_annotated a α hα
    have h2 := mem_table_of_mem_annotated a β hβ
    rw [he] at h1
    exact table_functional a h1 h2
  · intro e he
    have : e.tuple = [] := by
      simp only [red] at he
      rcases List.mem_append.mp he with h | h
      · rw [List.mem_singleton.mp h]
      · rcases List.mem_cons.mp h with h | h
        · rw [h]
        · obtain ⟨K, -, rfl⟩ := List.mem_map.mp h; rfl
    simp [this, red, qmax]

theorem query_red (a : PrenexQBF) : (red a).query = qmax a := rfl

/-- In-language CQs of the reduction are Boolean. -/
theorem answer_eq_nil {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p) : p.answer = [] := by
  have := hp.1
  simp only [query_red, qmax, List.length_nil] at this
  exact List.length_eq_zero_iff.mp this

theorem mem_table_of_inLanguage {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p) :
    ∀ α ∈ p.body, (α.1, α.2.length) ∈ table a :=
  fun α hα => schema_subset_table a _ (hp.2.2.2 α hα)

theorem contained_qmax {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p) :
    Contained (qmax a) p := by
  rw [contained_iff]
  refine ⟨fun _ => 0, fun α hα => ?_, by simp [answer_eq_nil hp, qmax]⟩
  rw [canonicalFacts, List.mem_toFinset] at hα
  have := mem_table_of_inLanguage hp α hα
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map]
  exact ⟨_, this, by simp [zeroAtom, renameAtom, List.map_const']⟩

/-- A CQ with an atom whose symbol is in `K` does not answer on the example of `K`. -/
theorem not_answers_nFacts {a : PrenexQBF} {p : CQ} {K : List ℕ} {α : Atom} (hα : α ∈ p.body)
    (hK : α.1 ∈ K) (b : List ℕ) : ¬ Answers p (nFacts a K).toFinset b := by
  rintro ⟨h, hh, -⟩
  have := hh α hα
  simp only [List.mem_toFinset, nFacts, List.mem_map, List.mem_filter] at this
  obtain ⟨s, ⟨-, hs⟩, he⟩ := this
  have : s.1 = α.1 := by rw [← renameAtom_fst h α, ← he]; rfl
  simp [this, hK] at hs

/-- Symbols `0, 1, 2` in `B`. -/
theorem mem_bFacts_small {a : PrenexQBF} {s : ℕ} (hs : s < 3) {l : List ℕ} :
    (s, l) ∈ bFacts a ↔ (s, l) ∈ bFixed := by
  simp only [bFacts, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | h | ⟨v, -, h⟩)
    · obtain ⟨i, -, hi⟩ := fst_mem_bNodes h
      simp [symS] at hi <;> omega
    · exact h
    · simp [bLits, symT, symF] at h <;> omega
  · exact fun h => Or.inr (Or.inl h)

theorem mem_bFacts_symT {a : PrenexQBF} {v : ℕ} {l : List ℕ} (h : (symT v, l) ∈ bFacts a) :
    l = [1, 0] ∨ l = [1, 1] := by
  simp only [bFacts, List.mem_append, List.mem_flatMap] at h
  rcases h with h | h | ⟨w, -, h⟩
  · obtain ⟨i, -, hi⟩ := fst_mem_bNodes h
    simp [symS, symT] at hi <;> omega
  · simp [bFixed, symT] at h
  · simp only [bLits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [symT, symF] at h <;> omega
    · simp [symT, symF] at h <;> omega

theorem mem_bFacts_symF {a : PrenexQBF} {v : ℕ} {l : List ℕ} (h : (symF v, l) ∈ bFacts a) :
    l = [0, 0] ∨ l = [0, 1] := by
  simp only [bFacts, List.mem_append, List.mem_flatMap] at h
  rcases h with h | h | ⟨w, -, h⟩
  · obtain ⟨i, -, hi⟩ := fst_mem_bNodes h
    simp [symS, symF] at hi <;> omega
  · simp [bFixed, symF] at h
  · simp only [bLits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [symT, symF] at h <;> omega
    · simp [symT, symF] at h <;> omega
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem mem_bFacts_symS {a : PrenexQBF} {i : ℕ} {l : List ℕ} (h : (symS i, l) ∈ bFacts a) :
    (symS i, l) ∈ bNodes (toks a) := by
  simp only [bFacts, List.mem_append, List.mem_flatMap] at h
  rcases h with h | h | ⟨w, -, h⟩
  · exact h
  · simp [bFixed, symS] at h <;> omega
  · simp [bLits, symS, symT, symF] at h <;> omega

theorem inLanguage_of_subset_posFacts {a : PrenexQBF} {p : CQ} (hans : p.answer = [])
    (hsub : ∀ α ∈ p.body, α ∈ posFacts a) : InLanguage (red a) p :=
  ⟨by simp [hans, red, qmax], by simp [hans], by simp [hans],
    fun α hα => mem_schema_of_annotated (mem_annotated_red.mpr (Or.inr (Or.inl (hsub α hα))))⟩

theorem gad_sub_posFacts {a : PrenexQBF} {α : Atom} (h : α ∈ gad a.matrix 0) :
    α ∈ posFacts a := by
  simp [posFacts, gadget_eq, h]

theorem litT_mem_posFacts {a : PrenexQBF} {v : ℕ} (hv : v ∈ Xp a) : litT v ∈ posFacts a := by
  simp only [posFacts, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, by simp⟩)))

theorem litF_mem_posFacts {a : PrenexQBF} {v : ℕ} (hv : v ∈ Xp a) : litF v ∈ posFacts a := by
  simp only [posFacts, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, by simp⟩)))

theorem symS_mem_gad (a : PrenexQBF) {i : ℕ} (hi : i < (toks a).length) :
    ∃ α ∈ gad a.matrix 0, α.1 = symS i := by
  have : symS i ∈ (gad a.matrix 0).map Prod.fst := by
    rw [map_fst_gad]; exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by
      simpa [toks] using hi⟩)
  obtain ⟨α, hα, he⟩ := List.mem_map.mp this
  exact ⟨α, hα, he⟩

/-- A CQ meeting every class fits the negative examples of the classes. -/
theorem not_answers_classes {a : PrenexQBF} {p : CQ}
    (hmeet : ∀ K ∈ classes a, ∃ α ∈ p.body, α.1 ∈ K) :
    ∀ e ∈ (classes a).map (fun K => (⟨nFacts a K, []⟩ : DataExample)),
      ¬ Answers p e.facts.toFinset e.tuple := by
  intro e he
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp he
  obtain ⟨α, hα, hαK⟩ := hmeet K hK
  exact not_answers_nFacts hα hαK _

/-! ## The candidate -/

theorem cand_sub_posFacts (a : PrenexQBF) : ∀ α ∈ (cand a).body, α ∈ posFacts a := by
  intro α hα
  simp only [cand, List.mem_append, List.mem_cons, List.mem_map] at hα
  rcases hα with hα | rfl | rfl | rfl | ⟨v, hv, rfl⟩
  · simpa [posFacts] using Or.inl hα
  · simp [posFacts]
  · simp [posFacts]
  · simp [posFacts]
  · exact litT_mem_posFacts hv

theorem cand_meets (a : PrenexQBF) : ∀ K ∈ classes a, ∃ α ∈ (cand a).body, α.1 ∈ K := by
  intro K hK
  simp only [classes, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hK
  rcases hK with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨rootFact, by simp [cand], by simp [rootFact]⟩
  · exact ⟨dumT, by simp [cand], by simp [dumT]⟩
  · obtain ⟨α, hα, he⟩ := symS_mem_gad a hi
    exact ⟨α, by simp [cand, gadget_eq, hα], by simp [he]⟩
  · refine ⟨litT v, ?_, by simp [litT]⟩
    simp only [cand, List.mem_append, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)))

theorem fits_cand (a : PrenexQBF) : Fits (cand a) (red a).pos (red a).neg := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [red, List.mem_singleton] at he; subst he
    exact ⟨id, fun α hα => by simpa using cand_sub_posFacts a α hα, by simp [cand]⟩
  · simp only [red, List.mem_cons] at he
    rcases he with rfl | he
    · rintro ⟨h, hh, -⟩
      have h1 := hh dumT (by simp [cand])
      have h2 := hh dumF (by simp [cand])
      simp only [List.mem_toFinset, renameAtom, dumT, dumF, List.map_cons, List.map_nil] at h1 h2
      rw [mem_bFacts_small (by norm_num)] at h1 h2
      simp [bFixed] at h1 h2
      omega
    · exact not_answers_classes (cand_meets a) e he

theorem inLanguage_cand (a : PrenexQBF) : InLanguage (red a) (cand a) :=
  inLanguage_of_subset_posFacts rfl (cand_sub_posFacts a)

/-! ## Cores of `qmax` -/

theorem eq_qF_of_isCoreOf {a : PrenexQBF} {C : Finset Atom} (hC : IsCoreOf (qmax a) C) :
    C = qF a := by
  obtain ⟨hsub, -, ⟨h, hh⟩, -⟩ := hC
  refine eq_of_isHom_of_nodup (sym_unique_of_nodup ?_) hsub hh
  simp only [qmax, List.map_map]
  exact nodup_map_fst_table a

theorem isCoreOf_qF (a : PrenexQBF) : IsCoreOf (qmax a) (qF a) := by
  refine ⟨subset_rfl, ?_, ⟨id, IsHom.id_of_subset subset_rfl⟩, ⟨id, IsHom.id_of_subset subset_rfl⟩⟩
  intro g hg v hv
  have h0 : (0, [0, 0]) ∈ qF a := by
    simp only [qF, canonicalFacts, qmax, List.mem_toFinset, List.mem_map]
    exact ⟨(0, 2), mem_table_fixed (by simp), rfl⟩
  have hv0 : v = 0 := by
    obtain ⟨α, hα, hvα⟩ := hv
    simp only [qF, canonicalFacts, qmax, List.mem_toFinset, List.mem_map] at hα
    obtain ⟨s, -, rfl⟩ := hα
    simp only [zeroAtom, List.mem_replicate] at hvα
    exact hvα.2
  refine ⟨0, ⟨_, h0, by simp⟩, ?_⟩
  have := hg.1 _ h0
  simp only [qF, canonicalFacts, qmax, List.mem_toFinset, List.mem_map, renameAtom,
    List.map_cons, List.map_nil, zeroAtom] at this
  obtain ⟨s, -, hs⟩ := this
  rw [hv0]
  have := congrArg (fun p : Atom => p.2) hs
  simp only at this
  have h2 := List.eq_replicate_iff.mp this.symm
  exact h2.2 _ (by simp)

end Hard
