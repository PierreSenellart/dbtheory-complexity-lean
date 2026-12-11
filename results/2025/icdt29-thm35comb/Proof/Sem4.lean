import Proof.Sem3

/-!
# A frame derives the head of its rule
-/

namespace FCD

open Spec Problem

variable {l : List Token}

theorem wf_append {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : wf l i j ++ wf l j k = wf l i k := by
  unfold wf
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop]
  congr 3
  omega

/-- A chain of factors from `i1` to `i2`. -/
def Chain (st en : ℕ → ℕ) : ℕ → ℕ → List ℕ → Prop
  | i1, i2, [] => i1 = i2
  | i1, i2, s :: rest => st s = i1 ∧ Chain st en (en s) i2 rest

theorem chain_flatMap (st en : ℕ → ℕ) :
    ∀ (S : List ℕ) (i1 i2 : ℕ), (∀ s ∈ S, st s ≤ en s) → Chain st en i1 i2 S →
      i1 ≤ i2 ∧ S.flatMap (fun s => wf l (st s) (en s)) = wf l i1 i2
  | [], i1, i2, _, h => by
    simp only [Chain] at h; subst h
    simp [wf]
  | s :: rest, i1, i2, hle, ⟨h1, h2⟩ => by
    obtain ⟨h3, h4⟩ := chain_flatMap st en rest _ _
      (fun s' hs' => hle s' (List.mem_cons_of_mem _ hs')) h2
    have := hle s List.mem_cons_self
    refine ⟨by omega, ?_⟩
    rw [List.flatMap_cons, h4, h1, wf_append (by omega) (by omega)]

theorem chain_of_get (st en : ℕ → ℕ) :
    ∀ (S : List ℕ) (i1 i2 : ℕ), (S = [] → i1 = i2) → (∀ h : 0 < S.length, st S[0] = i1) →
      (∀ k (h : k + 1 < S.length), en S[k] = st S[k + 1]) →
      (∀ h : 0 < S.length, en (S[S.length - 1]) = i2) → Chain st en i1 i2 S
  | [], i1, i2, h0, _, _, _ => h0 rfl
  | s :: rest, i1, i2, _, h1, h2, h3 => by
    refine ⟨h1 (by simp), ?_⟩
    apply chain_of_get st en rest
    · intro he; subst he
      have := h3 (by simp); simpa using this
    · intro h; have := h2 0 (by simp; omega); simpa using this.symm
    · intro k hk; have := h2 (k + 1) (by simp; omega); simpa using this
    · intro h
      have := h3 (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at this
      rw [List.getElem_cons] at this
      simp only [show rest.length ≠ 0 by omega, dif_neg, not_false_eq_true] at this
      convert this using 2

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem slot_marker {o : ℕ} (ho : kp l isVSlotK o) : (kk l o).IsMarker = true := by
  have := ho.2; revert this; cases kk l o <;> decide

theorem theta_slot {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {r o : ℕ} (hD : DOK l D) (hE : EOK l E) (hF : FrameOK l D E Th r) (hro : InRule l r o)
    (ho : kp l isVSlotK o) : theta l Th r (nameAt l o) = slotWord l Th o := by
  have hol := inRule_lt hro
  have hex : ∃ o', o' < l.length ∧ InRule l r o' ∧ kp l isVSlotK o' ∧ nameAt l o' = nameAt l o :=
    ⟨o, hol, hro, ho, rfl⟩
  unfold theta
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec hex
  set o' := Classical.choose hex
  have hslot : ∀ x, kp l isVSlotK x → kp l isSlotK x := fun x hx =>
    ⟨hx.1, by unfold isSlotK; rw [hx.2]; rfl⟩
  obtain ⟨i, i', hi', hii, hT⟩ := funTh_get hg hn (hF.1 o hol hro (hslot o ho))
  obtain ⟨j, j', hj', hjj, hT'⟩ := funTh_get hg hn (hF.1 o' h1 h2 (hslot o' h3))
  rw [slotWord_eq hg hn (hF.1 o hol hro (hslot o ho)) hi' hii hT,
    slotWord_eq hg hn (hF.1 o' h1 h2 (hslot o' h3)) hj' hjj hT']
  have hne : NameEq l D o' o := (nameEq_iff hD (slot_marker hg hn h3) (slot_marker hg hn ho)).mpr h4
  have := hF.2.1 o' h1 o hol h2 hro h3 ho hne _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hj')
    _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hi') hT' hT
  exact (wordEq_get hg hn hD hE hj' hi' hjj hii).mp this

theorem wf_full : wf l 0 (letters l).length = wordL l := by
  simp [wf, wordL]

theorem theta_univ {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {r : ℕ} (hD : DOK l D) (hE : EOK l E) (hF : FrameOK l D E Th r) :
    theta l Th r (nameAt l 0) = wordL l := by
  by_cases hex : ∃ o, o < l.length ∧ InRule l r o ∧ kp l isVSlotK o ∧ nameAt l o = nameAt l 0
  · obtain ⟨o, hol, hro, ho, hname⟩ := hex
    rw [← hname, theta_slot hg hn hD hE hF hro ho]
    have hslot : kp l isSlotK o := ⟨ho.1, by unfold isSlotK; rw [ho.2]; rfl⟩
    obtain ⟨i, i', hi', hii, hT⟩ := funTh_get hg hn (hF.1 o hol hro hslot)
    rw [slotWord_eq hg hn (hF.1 o hol hro hslot) hi' hii hT]
    have hne : NameEq l D o 0 := (nameEq_iff hD (slot_marker hg hn ho)
      (by rw [g_first hg hn]; rfl)).mpr hname
    have hb0 : 0 < (bnds l).length := by rw [length_bnds]; omega
    have hlast : (letters l).length < (bnds l).length := by rw [length_bnds]; omega
    have := hF.2.2.1 o hol hro ho 0 hn ((isEnd_iff hn).mpr rfl) hne _ (bnds_lt hg hn (by omega))
      _ (bnds_lt hg hn hi') hT _ (bnds_lt hg hn hb0) ((firstB_get hg hn hb0).mpr rfl)
    have h' : WordEq l D E (bnds l)[i] (bnds l)[i'] (bnds l)[0] (bnds l)[(letters l).length] := by
      rw [bnds_get_last]; exact this
    rw [wordEq_get hg hn hD hE hi' hlast hii (Nat.zero_le _), wf_full hg hn] at h'
    exact h'
  · unfold theta
    rw [dif_neg hex, if_pos rfl]

theorem slot_of_var {r a x : ℕ} (hra : a ∈ atoms l r) (hr : kk l r = .rule)
    (hx : x ∈ (atomV l a).vars) :
    ∃ o, o < l.length ∧ InRule l r o ∧ kp l isVSlotK o ∧ nameAt l o = x := by
  obtain ⟨⟨hal, hak⟩, hra'⟩ := (mem_atoms hr).mp hra
  unfold atomV at hx
  split at hx
  · rename_i he
    simp only [Atom.vars, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, hal, hra', ⟨hal, by rw [he]; rfl⟩, rfl⟩
    · simp only [patternVars, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := hx
      by_cases hst : kk l s = .term
      · simp [symV, hst] at hxs
      · simp only [symV, hst, if_false, List.mem_singleton] at hxs
        obtain ⟨⟨hsl, hss⟩, has⟩ := (mem_syms hak).mp hs
        have hv : kk l s = .var := by revert hss hst; cases kk l s <;> simp [isSymK]
        exact ⟨s, hsl, inRule_of_inAtom hra' has, ⟨hsl, by rw [hv]; rfl⟩, hxs.symm⟩
  · simp only [Atom.vars, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨⟨hyl, hyk⟩, hay⟩ := (mem_args hak).mp hy
    exact ⟨y, hyl, inRule_of_inAtom hra' hay, ⟨hyl, by rw [hyk]; rfl⟩, rfl⟩

theorem slotWord_infix {Th : ℕ → ℕ → ℕ → Prop} (o : ℕ) : slotWord l Th o <:+: wordL l := by
  unfold slotWord
  split
  · exact wf_infix hg hn _ _
  · exact List.nil_infix

theorem theta_infix {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {r o : ℕ} (hD : DOK l D) (hE : EOK l E) (hF : FrameOK l D E Th r) (hro : InRule l r o)
    (ho : kp l isVSlotK o) : theta l Th r (nameAt l o) <:+: wordL l := by
  rw [theta_slot hg hn hD hE hF hro ho]; exact slotWord_infix hg hn _

end WithGrammar

end FCD
