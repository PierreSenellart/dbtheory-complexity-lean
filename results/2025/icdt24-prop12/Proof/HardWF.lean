import Proof.HardComb

/-!
# The reduction from 3-colorability: the output is well-formed
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF.Hard

theorem idx_inj : ∀ s t : HT, idx s = idx t → s = t := by decide

theorem chK_lt : ∀ s t : HT, chK s t ≠ 0 → idx s < idx t ∧ srtT s ≠ .pos ∧ srtT s = srtT t := by
  decide

theorem chK_par : ∀ s s' t : HT, chK s t ≠ 0 → chK s' t ≠ 0 → s = s' := by decide

theorem chK_one_dom : ∀ s t : HT, chK s t = 1 → domT s = 0 := by decide

theorem chK_two_dom : ∀ s t : HT, chK s t = 2 → domT s = domT t := by decide

theorem chK_cases : ∀ s t : HT, chK s t = 0 ∨ chK s t = 1 ∨ chK s t = 2 := by decide

/-- The root tag of a sort. -/
def rootT : Srt → HT
  | .body => .bR | .head => .hR | .src => .sR | .tgt => .tR | .pos => .pV

theorem root_tag : ∀ t : HT, srtT t ≠ .pos → (∀ s, chK s t = 0) → t = rootT (srtT t) := by decide

theorem rootT_spec : ∀ s : Srt, s ≠ .pos →
    srtT (rootT s) = s ∧ domT (rootT s) = 0 ∧ ∀ t, chK t (rootT s) = 0 := by
  intro s hs; cases s <;> first | exact absurd rfl hs | decide

theorem kind_tag : ∀ t : HT, (srtT t = .body ∨ srtT t = .head) ↔ kndT t ≠ none := by decide

theorem bitK_pos : ∀ s t : HT, bitK s t ≠ 0 → srtT s ≠ .pos ∧ srtT t = .pos := by decide

section WF

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

omit [Language.graph.Structure A] in
theorem lex_irrefl (a : Fin 2 → A) : ¬ LexP a a := by
  unfold LexP; simp

omit [Language.graph.Structure A] in
theorem lex_trans {a b c : Fin 2 → A} (h₁ : LexP a b) (h₂ : LexP b c) : LexP a c := by
  unfold LexP at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₂ ▸ h₁)
  · exact Or.inl (h₁ ▸ h₂)
  · exact Or.inr ⟨h₁.trans h₂, h₁'.trans h₂'⟩

omit [Language.graph.Structure A] in
theorem lex_total {a b : Fin 2 → A} (h : a ≠ b) : LexP a b ∨ LexP b a := by
  unfold LexP
  rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · exact absurd (fin2_ext.mpr ⟨h0, h1⟩) h
    · exact Or.inr (Or.inr ⟨h0.symm, h1⟩)
  · exact Or.inr (Or.inl h0)

/-- An element of the output. -/
def mk (t : HT) (w : Fin 2 → A) (h : DomP t w) : O A := ⟨(t, w), (dom_iff t w).mpr h⟩

@[simp] theorem mk_t (t : HT) (w : Fin 2 → A) (h : DomP t w) : (mk t w h).1.1 = t := rfl
@[simp] theorem mk_w (t : HT) (w : Fin 2 → A) (h : DomP t w) : (mk t w h).1.2 = w := rfl

theorem O_ext {x y : O A} : x = y ↔ x.1.1 = y.1.1 ∧ x.1.2 = y.1.2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)

omit [Language.graph.Structure A] [LinearOrder A] in
theorem chP_ne {s t : HT} {a b : Fin 2 → A} (h : ChP s t a b) : chK s t ≠ 0 := by
  unfold ChP at h; intro h0; simp [h0] at h

omit [Language.graph.Structure A] [LinearOrder A] in
theorem bitP_ne {s t : HT} {a b : Fin 2 → A} (h : BitP s t a b) : bitK s t ≠ 0 := by
  unfold BitP at h; intro h0; simp [h0] at h

/-- The interpreted structure is well-formed. -/
theorem wf_O [Finite A] [Nonempty A] : wellFormed (O A) := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hmin : ∀ w : Fin 2 → A, (∀ a, w 0 ≤ a) → (∀ a, w 1 ≤ a) → w = ![m, m] := by
    intro w h0 h1
    exact fin2_ext.mpr ⟨le_antisymm (h0 m) (hm _), le_antisymm (h1 m) (hm _)⟩
  have hmm : ∀ t, domT t = 0 → DomP t ![m, m] := by
    intro t ht; unfold DomP; simp only [ht, if_true]
    exact ⟨fun a => hm a, fun a => hm a⟩
  -- parents of non-root elements
  have hpar : ∀ y : O A, (∃ s, chK s y.1.1 ≠ 0) → ∃ x : O A, RelMap tpChild ![x, y] := by
    intro y ⟨s, hs⟩
    rcases chK_cases s y.1.1 with h | h | h
    · exact absurd h hs
    · refine ⟨mk s ![m, m] (hmm s (chK_one_dom _ _ h)), ?_⟩
      rw [child_O]; unfold ChP; simp [h]
    · have hd := mem_O y
      refine ⟨mk s y.1.2 ?_, ?_⟩
      · unfold DomP at hd ⊢; rw [chK_two_dom _ _ h]; exact hd
      · rw [child_O]; unfold ChP; simp [h]
  have hroot : ∀ (K : L.Relations 1) (s : Srt), s ≠ .pos →
      (∀ x : O A, RelMap K ![x] ↔ srtT x.1.1 = s) → O A ⊨ wfRoot K := by
    intro K s hs hK
    obtain ⟨h1, h2, h3⟩ := rootT_spec s hs
    rw [wfRoot]
    simp only [Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
      Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two]
    refine ⟨mk (rootT s) ![m, m] (hmm _ h2), (hK _).mpr h1, ?_, ?_⟩
    · intro y hy
      rw [child_O] at hy
      exact chP_ne hy (h3 _)
    · rintro z ⟨hz1, hz2⟩
      rw [hK] at hz1
      by_cases hc : ∃ s', chK s' z.1.1 ≠ 0
      · obtain ⟨x, hx⟩ := hpar z hc
        exact absurd hx (hz2 x)
      · push Not at hc
        have ht := root_tag z.1.1 (by rw [hz1]; exact hs) hc
        rw [hz1] at ht
        have hd := mem_O z
        unfold DomP at hd
        rw [ht, h2] at hd
        simp only [if_true] at hd
        exact O_ext.mpr ⟨ht, hmin _ hd.1 hd.2⟩
  refine (realize_wfSentence (A := O A)).mpr ⟨?_, ?_, ?_, ?_, ?_, hroot tpBody .body (by simp)
    (fun x => body_O x), hroot tpHead .head (by simp) (fun x => head_O x),
    hroot tpSrc .src (by simp) (fun x => src_O x), hroot tpTgt .tgt (by simp) (fun x => tgt_O x),
    ?_⟩
  · rw [wfOrder]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two,
      lt_O]
    refine ⟨fun x => ?_, fun x y z => ?_, fun x y => ?_⟩
    · rintro (h | ⟨-, h⟩)
      · exact lt_irrefl _ h
      · exact lex_irrefl _ h
    · rintro ⟨h1 | ⟨e1, l1⟩, h2 | ⟨e2, l2⟩⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1 ▸ h2)
      · exact Or.inr ⟨e1.trans e2, lex_trans l1 l2⟩
    · by_cases he : x = y
      · exact Or.inl he
      right
      by_cases ht : x.1.1 = y.1.1
      · have hw : x.1.2 ≠ y.1.2 := fun hw => he (O_ext.mpr ⟨ht, hw⟩)
        rcases lex_total hw with h | h
        · exact Or.inl (Or.inr ⟨ht, h⟩)
        · exact Or.inr (Or.inr ⟨ht.symm, h⟩)
      · have : idx x.1.1 ≠ idx y.1.1 := fun h => ht (idx_inj _ _ h)
        rcases lt_or_gt_of_ne this with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
  · rw [wfSorts]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
      body_O, head_O, src_O, tgt_O, pos_O]
    intro x
    cases srtT x.1.1 <;> simp
  · rw [wfKinds]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_iff,
      Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
      body_O, head_O, sym_O, nvar_O, tvar_O, ivar_O]
    intro x
    rw [kind_tag]
    cases kndT x.1.1 with
    | none => simp
    | some k => cases k <;> simp
  · rw [wfChild]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_iff,
      Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
      body_O, head_O, src_O, tgt_O, pos_O, child_O, lt_O]
    intro x y h
    obtain ⟨h1, h2, h3⟩ := chK_lt _ _ (chP_ne h)
    exact ⟨Or.inl h1, h2, by rw [h3], by rw [h3], by rw [h3], by rw [h3]⟩
  · rw [wfParent]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
      Fin.cons_zero, Fin.cons_one, fin_cons_two, child_O]
    rintro x x' y ⟨h1, h2⟩
    have hs := chK_par _ _ _ (chP_ne h1) (chP_ne h2)
    refine O_ext.mpr ⟨hs, ?_⟩
    rcases chK_cases x.1.1 y.1.1 with h | h | h
    · exact absurd h (chP_ne h1)
    · have d1 := mem_O x
      have d2 := mem_O x'
      unfold DomP at d1 d2
      rw [chK_one_dom _ _ h] at d1
      rw [← hs, chK_one_dom _ _ h] at d2
      simp only [if_true] at d1 d2
      rw [hmin _ d1.1 d1.2, hmin _ d2.1 d2.2]
    · unfold ChP at h1 h2
      rw [← hs] at h2
      simp only [h, if_neg (by decide : ¬ (2 = 1)), if_true] at h1 h2
      exact h1.trans h2.symm
  · rw [wfBit]
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
      Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, bit_O, pos_O]
    intro x p h
    exact bitK_pos _ _ (bitP_ne h)

end WF

end PF.Hard
