import Proof.GadgetData

/-!
# Instances of the gadgets
-/

namespace Res

open Problem

/-- The empty word is not in a reduced language containing a non-empty word. -/
theorem nil_not_mem {L : Finset (List ℕ)} (red : IsReduced L) {w : List ℕ} (hw : w ∈ L)
    (hne : w ≠ []) : [] ∉ L :=
  fun h => red w hw [] h ⟨[], w, by simp, by simpa using hne⟩

/-- Generic discharge of the hypotheses on symbols. -/
theorem MG.hyp_of {M : MG} {Sig : Finset ℕ} {L : Finset (List ℕ)} (syms : List (List ℕ))
    (hlen : M.kind.length ≤ syms.length)
    (hL : ∀ p ∈ M.kind.zip syms, p.1 = 0 → p.2.length = 1)
    (hNE : ∀ p ∈ M.kind.zip syms, p.1 = 1 → p.2 ≠ [])
    (red : IsReduced L) (nil : [] ∉ L)
    (known : ∀ K ∈ M.known, K.flatMap (fun s => syms.getD s []) ∈ L)
    (noinf : ∀ N ∈ M.noinf, ∀ w, w <:+: N.flatMap (fun s => syms.getD s []) → w ∉ L)
    (spec : ∀ j, (M.mt.getD j ([], false)).2 = true →
      ∃ s t, ((((M.mt.getD j ([], false)).1.flatMap (M.word (fun s => syms.getD s []))).drop s).take t)
        ∈ L)
    (sig : ∀ w ∈ syms, ∀ c ∈ w, c ∈ Sig) : M.Hyp (fun s => syms.getD s []) Sig L := by
  have hz : ∀ s, s < M.kind.length → (M.kind[s]!, syms.getD s []) ∈ M.kind.zip syms := by
    intro s hs
    rw [List.getD_eq_getElem _ _ (by omega)]
    rw [List.mem_iff_getElem]
    exact ⟨s, by simp; omega, by simp [List.getElem!_eq_getElem?_getD, hs]⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, red, nil, known, noinf, spec, fun s c hc => ?_⟩
  · simp only [MG.isL, beq_iff_eq] at hs
    by_cases h : s < M.kind.length
    · have := hL _ (hz s h)
      simp only [List.getD_eq_getElem _ _ h] at hs
      exact this (by simp [List.getElem!_eq_getElem?_getD, h, hs])
    · rw [List.getD_eq_default _ _ (by omega)] at hs; simp at hs
  · simp only [MG.isNE, Bool.or_eq_true, beq_iff_eq] at hs
    by_cases h : s < M.kind.length
    · simp only [List.getD_eq_getElem _ _ h] at hs
      rcases hs with hs | hs
      · have := hL _ (hz s h) (by simp [List.getElem!_eq_getElem?_getD, h, hs])
        intro hn; rw [hn] at this; simp at this
      · exact hNE _ (hz s h) (by simp [List.getElem!_eq_getElem?_getD, h, hs])
    · rw [List.getD_eq_default _ _ (by omega)] at hs; simp at hs
  · by_cases h : s < syms.length
    · rw [List.getD_eq_getElem _ _ h] at hc
      exact sig _ (List.getElem_mem h) c hc
    · rw [List.getD_eq_default _ _ (by omega)] at hc; simp at hc

/-- **Figure 5** (four-legged, case 1). -/
theorem gadget5 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a b c d x : ℕ) (al be ga de : List ℕ)
    (hsig : ∀ w ∈ [[a], [b], [c], [d], [x], al, be, ga, de], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : a :: (al ++ x :: (be ++ [b])) ∈ L) (h2 : c :: (ga ++ x :: (de ++ [d])) ∈ L)
    (h3 : ∀ w, w <:+: a :: (al ++ x :: (de ++ [d])) → w ∉ L)
    (h4 : ∀ w, w <:+: c :: (ga ++ x :: (be ++ [b])) → w ∉ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig5.toSG _, gFig5.valid gFig5_check (MG.hyp_of [[a], [b], [c], [d], [x], al, be, ga, de]
    (by simp [gFig5]) (by simp [gFig5]) (by simp [gFig5]) red (nil_not_mem red h1 (by simp)) ?_ ?_ ?_ hsig)⟩
  · simp only [gFig5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [h1, h2]
  · simp only [gFig5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.append_nil, List.singleton_append, List.cons_append, List.append_assoc]
    exact ⟨h3, h4⟩
  · intro j hj
    have : j < 9 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig5]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig5] at hj

theorem drop_take_yax (x y a : ℕ) (eta : List ℕ) :
    ((x :: (eta ++ y :: a :: x :: (eta ++ [y]))).drop (eta.length + 1)).take 3 = [y, a, x] := by
  simp [List.drop_append_of_le_length]

/-- **Figure 6** (four-legged, case 2). -/
theorem gadget6 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a b c1 c2 d x : ℕ) (al be g1 g2 de : List ℕ)
    (hsig : ∀ w ∈ [[a], [b], [c1], [c2], [d], [x], al, be, g1, g2, de], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : a :: (al ++ x :: b :: be) ∈ L) (h2 : c1 :: (g1 ++ x :: (de ++ [d])) ∈ L)
    (h2' : g2 ++ c2 :: x :: (de ++ [d]) ∈ L)
    (h3 : ∀ w, w <:+: a :: (al ++ x :: (de ++ [d])) → w ∉ L)
    (h4 : ∃ s t, ((g2 ++ c2 :: x :: b :: be).drop s).take t ∈ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig6.toSG _, gFig6.valid gFig6_check
    (MG.hyp_of [[a], [b], [c1], [c2], [d], [x], al, be, g1, g2, de]
    (by simp [gFig6]) (by simp [gFig6]) (by simp [gFig6]) red (nil_not_mem red h1 (by simp))
      ?_ ?_ ?_ hsig)⟩
  · simp only [gFig6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [h1, h2, h2']
  · simp only [gFig6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.append_nil, List.singleton_append, List.cons_append, List.append_assoc]
    exact h3
  · intro j hj
    have : j < 9 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig6]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig6] at hj
    simp [gFig6, MG.word, MG.syms]
    simpa using h4

/-- **Figure 7** (Lemma 6.6, `δ = ε`, `γ ≠ ε`). -/
theorem gadget7 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a : ℕ) (g : List ℕ) (hg : g ≠ [])
    (hsig : ∀ w ∈ [[a], g], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : a :: (g ++ [a]) ∈ L) (h3 : ∀ w, w <:+: g ++ a :: g → w ∉ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig7w.toSG _, gFig7w.valid gFig7w_check (MG.hyp_of [[a], g]
    (by simp [gFig7w]) (by simp [gFig7w]) (by simp [gFig7w, hg]) red (nil_not_mem red h1 (by simp))
      ?_ ?_ ?_ hsig)⟩
  · simp [gFig7w, h1]
  · simp only [gFig7w, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    simpa using h3
  · intro j hj
    have : j < 5 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig7w]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig7w] at hj

/-- **Figure 7** with `γ = ε`. -/
theorem gadget7e {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a : ℕ) (hsig : ∀ w ∈ [[a]], ∀ ch ∈ w, ch ∈ Sig) (h1 : [a, a] ∈ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig7e.toSG _, gFig7e.valid gFig7e_check (MG.hyp_of [[a]]
    (by simp [gFig7e]) (by simp [gFig7e]) (by simp [gFig7e]) red (nil_not_mem red h1 (by simp))
      ?_ ?_ ?_ hsig)⟩
  · simp [gFig7e, h1]
  · simp only [gFig7e, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    intro w hw
    simp only [List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.append_nil] at hw
    exact not_mem_of_infix_lt red h1 (hw.trans ⟨[], [a], rfl⟩)
      (by have := hw.length_le; simp at this ⊢; omega)
  · intro j hj
    have : j < 5 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig7e]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig7e] at hj

/-- **Figure 8** (Lemma 6.6, `δ ≠ ε`, `γ ≠ ε`). -/
theorem gadget8 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a : ℕ) (g de : List ℕ) (hg : g ≠ []) (hde : de ≠ [])
    (hsig : ∀ w ∈ [[a], g, de], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : a :: (g ++ a :: de) ∈ L) (h3 : ∀ w, w <:+: g ++ a :: g → w ∉ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig8w.toSG _, gFig8w.valid gFig8w_check (MG.hyp_of [[a], g, de]
    (by simp [gFig8w]) (by simp [gFig8w]) (by simp [gFig8w, hg, hde]) red
      (nil_not_mem red h1 (by simp)) ?_ ?_ ?_ hsig)⟩
  · simp [gFig8w, h1]
  · simp only [gFig8w, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    simpa using h3
  · intro j hj
    have : j < 5 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig8w]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig8w] at hj

/-- **Figure 8** with `γ = ε`. -/
theorem gadget8e {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a : ℕ) (de : List ℕ) (hde : de ≠ [])
    (hsig : ∀ w ∈ [[a], de], ∀ ch ∈ w, ch ∈ Sig) (h1 : a :: a :: de ∈ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig8e.toSG _, gFig8e.valid gFig8e_check (MG.hyp_of [[a], de]
    (by simp [gFig8e]) (by simp [gFig8e]) (by simp [gFig8e, hde]) red
      (nil_not_mem red h1 (by simp)) ?_ ?_ ?_ hsig)⟩
  · simp [gFig8e, h1]
  · simp only [gFig8e, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    intro w hw
    simp only [List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.append_nil] at hw
    exact not_mem_of_infix_lt red h1 (hw.trans ⟨[], a :: de, rfl⟩)
      (by have := hw.length_le; simp at this ⊢; omega)
  · intro j hj
    have : j < 5 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig8e]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig8e] at hj

/-- **Figure 9** (Claim 6.10). -/
theorem gadget9 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a b : ℕ) (hsig : ∀ w ∈ [[a], [b]], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : [a, b, a] ∈ L) (h2 : [b, a, b] ∈ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig9.toSG _, gFig9.valid gFig9_check (MG.hyp_of [[a], [b]]
    (by simp [gFig9]) (by simp [gFig9]) (by simp [gFig9]) red
      (nil_not_mem red h1 (by simp)) ?_ ?_ ?_ hsig)⟩
  · simp [gFig9, h1, h2]
  · simp [gFig9]
  · intro j hj
    have : j < 5 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig9]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig9] at hj

/-- **Figure 12** (Claim 6.13). -/
theorem gadget12 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (a x y : ℕ) (eta : List ℕ) (hsig : ∀ w ∈ [[a], [x], [y], eta], ∀ ch ∈ w, ch ∈ Sig)
    (h1 : a :: x :: (eta ++ [y, a]) ∈ L) (h2 : [y, a, x] ∈ L) :
    ∃ G : SG, G.Valid Sig L := by
  refine ⟨gFig12.toSG _, gFig12.valid gFig12_check (MG.hyp_of [[a], [x], [y], eta]
    (by simp [gFig12]) (by simp [gFig12]) (by simp [gFig12]) red
      (nil_not_mem red h1 (by simp)) ?_ ?_ ?_ hsig)⟩
  · simp [gFig12, h1, h2]
  · simp [gFig12]
  · intro j hj
    have : j < 7 := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by simp [gFig12]; omega)] at hj
      simp at hj
    interval_cases j <;> simp [gFig12] at hj
    · refine ⟨eta.length + 1, 3, ?_⟩
      unfold MG.word MG.syms
      simpa [gFig12, drop_take_yax] using h2
    · refine ⟨eta.length + 1, 3, ?_⟩
      unfold MG.word MG.syms
      simpa [gFig12, drop_take_yax] using h2

end Res
