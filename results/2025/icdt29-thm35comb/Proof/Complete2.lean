import Proof.Complete1

/-!
# Completeness, part 2: frames from substitutions
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The relation of slot factors held by a frame of rule `r` with boundary indices `th`. -/
def thRel (l : List Token) (r : ℕ) (th : ℕ → ℕ × ℕ) (o b b' : ℕ) : Prop :=
  InRule l r o ∧ kp l isSlotK o ∧ (th o).2 < (bnds l).length ∧ (th o).1 ≤ (th o).2 ∧
    b = bd l (th o).1 ∧ b' = bd l (th o).2

/-- The properties of the boundary indices of a frame for the substitution `θ`. -/
structure GoodTh (l : List Token) (θ : ℕ → List ℕ) (r : ℕ) (th : ℕ → ℕ × ℕ) : Prop where
  le : ∀ o, InRule l r o → kp l isSlotK o → (th o).1 ≤ (th o).2 ∧ (th o).2 < (bnds l).length
  word : ∀ o, InRule l r o → kp l isVSlotK o → wf l (th o).1 (th o).2 = θ (nameAt l o)
  term : ∀ s, InRule l r s → kd l .term s →
    (th s).2 = (th s).1 + 1 ∧ (wordL l)[(th s).1]? = some (nameAt l s)
  chain : ∀ a, InRule l r a → kd l .eqAtom a →
    Chain (fun s => (th s).1) (fun s => (th s).2) (th a).1 (th a).2 (syms l a)

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem thRel_get {r : ℕ} {th : ℕ → ℕ × ℕ} {o i j : ℕ} (hi : i < (bnds l).length)
    (hj : j < (bnds l).length) :
    thRel l r th o ((bnds l)[i]) ((bnds l)[j]) ↔ InRule l r o ∧ kp l isSlotK o ∧
      (th o).2 < (bnds l).length ∧ (th o).1 ≤ (th o).2 ∧ i = (th o).1 ∧ j = (th o).2 := by
  unfold thRel
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [← bd_eq hi] at h5; rw [← bd_eq hj] at h6
    exact ⟨h1, h2, h3, h4, bd_inj hg hn hi (by omega) h5, bd_inj hg hn hj h3 h6⟩
  · rintro ⟨h1, h2, h3, h4, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4, (bd_eq hi).symm, (bd_eq hj).symm⟩

theorem thRel_bd {r : ℕ} {th : ℕ → ℕ × ℕ} {o b b' : ℕ} (h : thRel l r th o b b') :
    ∃ i j, ∃ hi : i < (bnds l).length, ∃ hj : j < (bnds l).length, b = (bnds l)[i] ∧
      b' = (bnds l)[j] ∧ i = (th o).1 ∧ j = (th o).2 := by
  obtain ⟨h1, h2, h3, h4, rfl, rfl⟩ := h
  exact ⟨_, _, by omega, h3, bd_eq (by omega), bd_eq h3, rfl, rfl⟩

theorem funTh_thRel {r : ℕ} {th : ℕ → ℕ × ℕ} {o : ℕ} (hro : InRule l r o) (hs : kp l isSlotK o)
    (h1 : (th o).1 ≤ (th o).2) (h2 : (th o).2 < (bnds l).length) : FunTh l (thRel l r th) o := by
  refine ⟨bd l (th o).1, bd_lt hg hn (by omega), bd l (th o).2, bd_lt hg hn h2,
    ⟨hro, hs, h2, h1, rfl, rfl⟩, ?_, fun c _ c' _ hT => ⟨hT.2.2.2.2.1, hT.2.2.2.2.2⟩⟩
  rw [bd_eq (by omega), bd_eq h2]; exact (bLe_get hg hn (by omega) h2).mpr h1

theorem vslot_slot {o : ℕ} (h : kp l isVSlotK o) : kp l isSlotK o :=
  ⟨h.1, by unfold isSlotK; rw [h.2]; rfl⟩

/-- **A good frame is well formed.** -/
theorem frameOK_of_good {θ : ℕ → List ℕ} {r : ℕ} {th : ℕ → ℕ × ℕ} (hG : GoodTh l θ r th)
    (hu : θ (nameAt l 0) = wordL l) : FrameOK l (D0 l) (E0 l) (thRel l r th) r := by
  have hD := dok_D0 (l := l)
  have hE := eok_E0 hg hn
  have hbl := length_bnds (l := l)
  refine ⟨fun o _ hro hs => funTh_thRel hg hn hro hs (hG.le o hro hs).1 (hG.le o hro hs).2,
    ?_, ?_, ?_, ?_⟩
  · intro o1 _ o2 _ h1 h2 h3 h4 hne b1 _ b2 _ b3 _ b4 _ hT1 hT2
    obtain ⟨i, i', hi, hi', rfl, rfl, rfl, rfl⟩ := thRel_bd hg hn hT1
    obtain ⟨j, j', hj, hj', rfl, rfl, rfl, rfl⟩ := thRel_bd hg hn hT2
    rw [wordEq_get hg hn hD hE hi' hj' hT1.2.2.2.1 hT2.2.2.2.1, hG.word o1 h1 h3, hG.word o2 h2 h4,
      (nameEq_iff hD (slot_marker hg hn h3) (slot_marker hg hn h4)).mp hne]
  · intro o _ hro hv u _ hu' hne b _ b' _ hT f _ hf
    obtain ⟨i, i', hi, hi', rfl, rfl, rfl, rfl⟩ := thRel_bd hg hn hT
    obtain ⟨k, hk, rfl⟩ := bd_get hg hn (Or.inr hu')
    obtain ⟨m, hm, rfl⟩ := bd_get hg hn (show Bd l f from by
      rcases hf with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h)
    rw [firstB_get hg hn hm] at hf
    subst hf
    rw [isEnd_get hg hn hk] at hu'
    subst hu'
    rw [wordEq_get hg hn hD hE hi' hk hT.2.2.2.1 (Nat.zero_le _), hG.word o hro hv, wf_full hg hn]
    have hk0 : (bnds l)[(letters l).length] = 0 := bnds_get_last
    rw [hk0] at hne
    rw [(nameEq_iff hD (slot_marker hg hn hv) (by rw [g_first hg hn]; rfl)).mp hne, hu]
  · intro s _ hrs hst b _ b' _ hT
    obtain ⟨i, i', hi, hi', rfl, rfl, rfl, rfl⟩ := thRel_bd hg hn hT
    obtain ⟨h1, h2⟩ := hG.term s hrs hst
    refine ⟨(bSucc_get hg hn hi hi').mpr h1, ?_⟩
    have hil : (th s).1 < (letters l).length := by
      rcases Nat.lt_or_ge (th s).1 (letters l).length with h | h
      · exact h
      · exfalso
        rw [List.getElem?_eq_none (by simp [wordL]; omega)] at h2
        exact absurd h2 (by simp)
    rw [bnds_get_lt hil, nameEq_iff hD (by
        have := (kd_letter_iff.mpr (List.getElem_mem hil)).2; rw [this]; rfl)
      (by rw [hst.2]; rfl)]
    rw [wordL_get hil] at h2
    exact Option.some_injective _ h2
  · intro a _ hra hea b1 _ b2 _ hT
    obtain ⟨i, i', hi, hi', rfl, rfl, rfl, rfl⟩ := thRel_bd hg hn hT
    have hch := hG.chain a hra hea
    have hak : isAtomK (kk l a) = true := by rw [hea.2]; rfl
    set S := syms l a with hS
    have hsorted : S.Pairwise (· < ·) := posIn_sorted _ _ _
    have hlt_iff := List.pairwise_iff_getElem.mp hsorted
    have hget_lt : ∀ i j (hi : i < S.length) (hj : j < S.length), S[i] < S[j] ↔ i < j := by
      intro i j hi hj
      constructor
      · intro h
        by_contra h'
        rcases Nat.lt_or_ge j i with h'' | h''
        · exact absurd (hlt_iff _ _ hj hi h'') (by omega)
        · have : i = j := by omega
          subst this; omega
      · exact hlt_iff _ _ hi hj
    have hmemS : ∀ z, (InAtom l a z ∧ kp l isSymK z ↔ z ∈ S) := fun z =>
      ⟨fun ⟨h1, h2⟩ => (mem_syms hak).mpr ⟨h2, h1⟩, fun h => ⟨((mem_syms hak).mp h).2,
        ((mem_syms hak).mp h).1⟩⟩
    -- the chain, read position by position
    have hchain : ∀ (T : List ℕ) (c1 c2 : ℕ), Chain (fun s => (th s).1) (fun s => (th s).2) c1 c2 T →
        (T = [] → c1 = c2) ∧ (∀ h : 0 < T.length, (th T[0]).1 = c1) ∧
        (∀ k (h : k + 1 < T.length), (th T[k]).2 = (th T[k + 1]).1) ∧
        (∀ h : 0 < T.length, (th T[T.length - 1]).2 = c2) := by
      intro T
      induction T with
      | nil => intro c1 c2 h; exact ⟨fun _ => h, fun h => absurd h (by simp),
          fun k h => absurd h (by simp), fun h => absurd h (by simp)⟩
      | cons x xs ih =>
        intro c1 c2 ⟨h1, h2⟩
        obtain ⟨i1, i2, i3, i4⟩ := ih _ _ h2
        refine ⟨fun h => absurd h (by simp), fun _ => h1, fun k hk => ?_, fun _ => ?_⟩
        · rcases k with _ | k
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rcases xs with _ | ⟨y, ys⟩
            · simp at hk
            · exact (i2 (by simp)).symm
          · simp only [List.getElem_cons_succ]
            exact i3 k (by simp at hk; omega)
        · rcases xs with _ | ⟨y, ys⟩
          · simpa using i1 rfl
          · have := i4 (by simp)
            simpa using this
    obtain ⟨c1, c2, c3, c4⟩ := hchain S _ _ hch
    have hthS : ∀ s, s ∈ S → ∀ c c', thRel l r th s c c' → c = bd l (th s).1 ∧ c' = bd l (th s).2 :=
      fun s _ c c' h => ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    refine ⟨fun s _ has hss hfirst c _ c' _ hT' => ?_, fun s _ s' _ has has' hss hss' hlt hbetween
      c _ c' _ e _ e' _ hT1 hT2 => ?_, fun s _ has hss hlast c _ c' _ hT' => ?_, fun hno => ?_⟩
    · have hsS := (hmemS s).mp ⟨has, hss⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsS
      have hk0 : k = 0 := by
        by_contra hne
        exact hfirst S[0] ((mem_syms hak).mp (List.getElem_mem (show 0 < S.length by omega))).1.1
          ((hmemS _).mpr (List.getElem_mem _)).1 ((hmemS _).mpr (List.getElem_mem _)).2
          ((hget_lt 0 k (by omega) hk).mpr (by omega))
      subst hk0
      rw [(hthS _ hsS _ _ hT').1, c2 hk, bd_eq (by omega)]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmemS s).mp ⟨has, hss⟩)
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem ((hmemS s').mp ⟨has', hss'⟩)
      have hkk : k' = k + 1 := by
        rw [hget_lt k k' hk hk'] at hlt
        by_contra hne
        apply hbetween S[k + 1]
          ((mem_syms hak).mp (List.getElem_mem (show k + 1 < S.length by omega))).1.1
          ((hmemS _).mpr (List.getElem_mem _)).1 ((hmemS _).mpr (List.getElem_mem _)).2
        rw [hget_lt k (k + 1) hk (by omega), hget_lt (k + 1) k' (by omega) hk']
        omega
      subst hkk
      rw [(hthS _ (List.getElem_mem _) _ _ hT1).2, (hthS _ (List.getElem_mem _) _ _ hT2).1,
        c3 k hk']
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmemS s).mp ⟨has, hss⟩)
      have hkl : k = S.length - 1 := by
        by_contra hne
        exact hlast S[S.length - 1]
          ((mem_syms hak).mp (List.getElem_mem (show S.length - 1 < S.length by omega))).1.1
          ((hmemS _).mpr (List.getElem_mem _)).1 ((hmemS _).mpr (List.getElem_mem _)).2
          ((hget_lt k _ hk (by omega)).mpr (by omega))
      subst hkl
      rw [(hthS _ (List.getElem_mem _) _ _ hT').2, c4 (by omega), bd_eq hi']
    · have hS0 : S = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro z hz
        exact hno z ((mem_syms hak).mp hz).1.1 ((hmemS z).mpr hz).1 ((hmemS z).mpr hz).2
      have := c1 hS0
      simp only [this]

end WithGrammar

end FCD
