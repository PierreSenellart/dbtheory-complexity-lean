import Proof.MemBridge

/-!
# The certificate of membership, semantically

`KSem` is the property, of a structure and seven guessed relations, that the
first-order kernel of the membership proof expresses:

* `N` aligns the digits of every two positions by rank, so that `EqS N` is equality
  of symbols;
* `XP` is a set of positions of a string `s0` of `S`, spelling a word `X`;
* `Lf`, `Rt` are the leftmost and rightmost embeddings of `X` and of every string of
  `Z` into every string of `S`, and the windows show that they are maximal;
* `AX` aligns `X` with every string of `Z` by rank, and shows `X` differs from it;
* `Np` aligns the strings of `Z` by rank, and `F` injects the words of `Z` into the
  positions of a string `s1` of `S`.

On a finite well-formed structure, `KSem` is satisfiable iff the structure
represents a yes-instance (`exists_kSem_iff`).
-/

namespace AMProof

open FirstOrder Language Structure Spec Problem

variable {M : Type} [Spec.L.Structure M]

/-- Two candidates spell the same word, by an alignment. -/
def SameW (N A : M → M → Prop) (C1 C2 : M → Prop) : Prop :=
  (∀ x, C1 x → ∃ y, C2 y ∧ A x y) ∧ (∀ y, C2 y → ∃ x, C1 x ∧ A x y) ∧
    ∀ x y, C1 x → C2 y → A x y → EqS N x y

/-- The certificate that a candidate is an MCS. -/
def MCSC (N Lf Rt : M → M → Prop) (C : M → Prop) (s0 : M) : Prop :=
  (∀ t, IsSStr t → EmbL N Lf C t ∧ EmbR N Rt C t) ∧ MaxC N Lf Rt C s0

/-- The kernel, semantically. -/
def KSem (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop) : Prop :=
  (∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt) ∧
  ∃ s0, IsSStr s0 ∧ (∀ p, XP p → PosOf s0 p) ∧ MCSC N Lf Rt XP s0 ∧
    (∀ z, IsZStr z → MCSC N Lf Rt (PosOf z) s0) ∧
    (∀ z, IsZStr z → RA AX XP (PosOf z) PosLt PosLt ∧ ¬ SameW N AX XP (PosOf z)) ∧
    (∀ z z', IsZStr z → IsZStr z' → RA Np (PosOf z) (PosOf z') PosLt PosLt) ∧
    ∃ s1, IsSStr s1 ∧ (∀ z, IsZStr z → ∃ q, PosOf s1 q ∧ F z q) ∧
      ∀ z z' q, IsZStr z → IsZStr z' → PosOf s1 q → F z q → F z' q →
        SameW N Np (PosOf z) (PosOf z')

variable (hw : WFProps M) [Finite M]
include hw

theorem sameW_iff {N A : M → M → Prop}
    (hN : ∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt)
    {C1 C2 : M → Prop} {l1 l2 : List M} (h1 : IsChain PosLt C1 l1) (h2 : IsChain PosLt C2 l2)
    (hC1 : ∀ p, C1 p → IsPos p) (hC2 : ∀ p, C2 p → IsPos p) (hA : RA A C1 C2 PosLt PosLt) :
    SameW N A C1 C2 ↔ l1.map symAt' = l2.map symAt' := by
  have has := posLt_asymm hw
  have hal := (ra_iff has has h1 h2).mp hA
  constructor
  · rintro ⟨s1, s2, s3⟩
    have hle1 : l1.length ≤ l2.length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy, hAy⟩ := s1 _ (chain_mem h1 l2.length hlt)
      obtain ⟨j, hj, rfl⟩ := mem_chain h2 hy
      have := (hal _ _ hlt hj).mp hAy
      omega
    have hle2 : l2.length ≤ l1.length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx, hAx⟩ := s2 _ (chain_mem h2 l1.length hlt)
      obtain ⟨i, hi, rfl⟩ := mem_chain h1 hx
      have := (hal _ _ hi hlt).mp hAx
      omega
    apply List.ext_getElem (by simp; omega)
    intro i hi hi'
    simp only [List.getElem_map]
    simp only [List.length_map] at hi hi'
    have := s3 _ _ (chain_mem h1 i hi) (chain_mem h2 i hi') ((hal i i hi hi').mpr rfl)
    exact (eqS_pos hw hN (hC1 _ (chain_mem h1 i hi)) (hC2 _ (chain_mem h2 i hi'))).mp this
  · intro he
    have hlen : l1.length = l2.length := by simpa using congrArg List.length he
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x y hx hy hAxy => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain h1 hx
      exact ⟨_, chain_mem h2 i (by omega), (hal i i hi (by omega)).mpr rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_chain h2 hy
      exact ⟨_, chain_mem h1 j (by omega), (hal j j (by omega) hj).mpr rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain h1 hx
      obtain ⟨j, hj, rfl⟩ := mem_chain h2 hy
      have := (hal i j hi hj).mp hAxy
      subst this
      rw [eqS_pos hw hN (hC1 _ hx) (hC2 _ hy)]
      have := congrArg (fun l => l[i]?) he
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.map_some, Option.some.injEq] at this
      exact this

theorem isPos_of_posOf {z p : M} (h : PosOf z p) : IsPos p := ⟨z, h⟩

theorem mcsC_iff {N Lf Rt : M → M → Prop}
    (hN : ∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt)
    {C : M → Prop} {cs : List M} (hcs : IsChain PosLt C cs) (hC : ∀ p, C p → IsPos p) {s0 : M}
    (hs0 : IsSStr s0) (hemb : ∀ t, IsSStr t → EmbL N Lf C t ∧ EmbR N Rt C t) :
    MCSC N Lf Rt C s0 ↔ IsMCS (instM M).S (cs.map symAt') :=
  ⟨fun h => (maxC_iff hw hN hcs hC hs0 hemb).mp h.2,
    fun h => ⟨hemb, (maxC_iff hw hN hcs hC hs0 hemb).mpr h⟩⟩

theorem nonempty_of_isMCS {S : Finset Str} {X : Str} (h : IsMCS S X) : S.Nonempty := by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  subst hS
  have := h.2 (X ++ [0]) (List.sublist_append_left _ _) (fun T hT => by simp at hT)
  have := congrArg List.length this
  simp at this

/-- **Soundness of the certificate.** -/
theorem isYes_of_kSem {N : M → M → Prop} {XP : M → Prop} {Lf Rt AX Np F : M → M → Prop}
    (h : KSem N XP Lf Rt AX Np F) : IsYes (instM M) := by
  classical
  obtain ⟨hN, s0, hs0, hXP, hmX, hmZ, hAX, hNp, s1, hs1, hF1, hF2⟩ := h
  have has := posLt_asymm hw
  -- the chain of `X`
  obtain ⟨xs, hxs⟩ : ∃ xs, IsChain PosLt XP xs :=
    exists_isChain PosLt XP (fun p q r _ _ _ => hw.posLtTrans p q r)
      (fun p q hp hq hne => (hw.posLtTotal s0 p q (hXP p hp) (hXP q hq)).resolve_left hne)
  have hXPpos : ∀ p, XP p → IsPos p := fun p hp => ⟨s0, hXP p hp⟩
  have hzchain : ∀ z : M, IsChain PosLt (PosOf z) (posList z) := posList_chain hw
  have hzpos : ∀ z p : M, PosOf z p → IsPos p := fun z p h => ⟨z, h⟩
  have hXmcs : IsMCS (instM M).S (xs.map symAt') :=
    (mcsC_iff hw hN hxs hXPpos hs0 hmX.1).mp hmX
  have hZmcs : ∀ z, IsZStr z → IsMCS (instM M).S (wordOf z) := fun z hz =>
    (mcsC_iff hw hN (hzchain z) (hzpos z) hs0 (hmZ z hz).1).mp (hmZ z hz)
  refine ⟨fun w hw' => ?_, ?_, xs.map symAt', hXmcs, fun hmem => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_instM_Z.mp hw'
    exact hZmcs z hz
  · -- the bound
    simp only [zBoundConst, one_mul]
    have hlen1 : (posList s1).length ≤ maxLen (instM M).S := by
      have := Finset.le_sup (f := List.length) (mem_instM_S.mpr ⟨s1, hs1, rfl⟩)
      simpa [wordOf, maxLen] using this
    let f : Str → M := fun w =>
      if hz : ∃ z, IsZStr z ∧ wordOf z = w then Classical.choose (hF1 _ (Classical.choose_spec hz).1)
      else s1
    have hf : ∀ w ∈ (instM M).Z, ∃ z, IsZStr z ∧ wordOf z = w ∧ PosOf s1 (f w) ∧ F z (f w) := by
      intro w hw'
      have hz := mem_instM_Z.mp hw'
      refine ⟨Classical.choose hz, (Classical.choose_spec hz).1, (Classical.choose_spec hz).2, ?_⟩
      simp only [f, dif_pos hz]
      exact Classical.choose_spec (hF1 _ (Classical.choose_spec hz).1)
    calc (instM M).Z.card ≤ (posList s1).toFinset.card := by
          refine Finset.card_le_card_of_injOn f (fun w hw' => ?_) (fun w hw' w' hw'' he => ?_)
          · obtain ⟨z, -, -, hq, -⟩ := hf w hw'
            simpa using ((posList_chain hw s1).2 _).mpr hq
          · obtain ⟨z, hz, rfl, hq, hFz⟩ := hf w hw'
            obtain ⟨z', hz', rfl, -, hFz'⟩ := hf w' hw''
            have hsw := hF2 z z' (f (wordOf z)) hz hz' hq hFz (he ▸ hFz')
            exact (sameW_iff hw hN (hzchain z) (hzchain z') (hzpos z) (hzpos z') (hNp z z' hz hz')).mp hsw
      _ ≤ (posList s1).length := List.toFinset_card_le _
      _ ≤ _ := hlen1
  · obtain ⟨z, hz, he⟩ := mem_instM_Z.mp hmem
    obtain ⟨hA, hnot⟩ := hAX z hz
    exact hnot ((sameW_iff hw hN hxs (hzchain z) hXPpos (hzpos z) hA).mpr he.symm)

/-- The graph of an extremal embedding of a candidate into the strings of `S`. -/
def GR (ext : List ℕ → List ℕ → ℕ → ℕ) (cs : List M) (p q : M) : Prop :=
  ∃ t, IsSStr t ∧ ∃ i j, ∃ (hi : i < cs.length) (hj : j < (posList t).length),
    cs[i] = p ∧ (posList t)[j] = q ∧ ext (cs.map symAt') (wordOf t) i = j

theorem gr_iff {ext : List ℕ → List ℕ → ℕ → ℕ} {C : M → Prop} {cs : List M}
    (hcs : IsChain PosLt C cs) {t : M} (ht : IsSStr t) (i j : ℕ) (hi : i < cs.length)
    (hj : j < (posList t).length) :
    GR ext cs cs[i] (posList t)[j] ↔ ext (cs.map symAt') (wordOf t) i = j := by
  have has := posLt_asymm hw
  constructor
  · rintro ⟨t', ht', i', j', hi', hj', e1, e2, e3⟩
    have hii : i' = i := (chain_getElem_inj has hcs.1 hi' hi).mp e1
    have htt : t' = t := hw.posUnique t' t _ (e2 ▸ pos_isPos hw j' hj') (pos_isPos hw j hj)
    subst hii htt
    have hjj : j' = j := (chain_getElem_inj has (posList_chain hw t').1 hj' hj).mp e2
    subst hjj
    exact e3
  · intro h
    exact ⟨t, ht, i, j, hi, hj, rfl, rfl, h⟩

/-- **Completeness of the certificate.** -/
theorem exists_kSem_of_isYes (h : IsYes (instM M)) :
    ∃ (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop),
      KSem N XP Lf Rt AX Np F := by
  classical
  obtain ⟨hprom, hbound, X, hX, hXZ⟩ := h
  have has := posLt_asymm hw
  have hzchain : ∀ z : M, IsChain PosLt (PosOf z) (posList z) := posList_chain hw
  have hzpos : ∀ z p : M, PosOf z p → IsPos p := fun z p h => ⟨z, h⟩
  have hSne := nonempty_of_isMCS hw hX
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨s0, hs0, rfl⟩ := mem_instM_S.mp hw0
  -- the positions of `X` in `s0`
  obtain ⟨g, hg⟩ := sublist_iff_emb.mp (hX.1 _ hw0)
  have hglt : ∀ i < X.length, g i < (posList s0).length := fun i hi => by
    have := emb_lt hg hi; simpa [wordOf] using this
  let xs : List M := List.ofFn fun i : Fin X.length => (posList s0)[g i]'(hglt i i.isLt)
  have hxs : IsChain PosLt (· ∈ xs) xs := by
    refine ⟨List.pairwise_ofFn.mpr fun i j hij => ?_, fun _ => Iff.rfl⟩
    exact (chain_rel_iff has (hzchain s0).1 _ _).mpr (hg.2 i j hij j.isLt)
  have hxsX : xs.map symAt' = X := by
    apply List.ext_getElem (by simp [xs])
    intro i hi hi'
    simp only [xs, List.getElem_map, List.getElem_ofFn]
    have := hg.1 i hi'
    rw [getElem?_wordOf (hglt i hi'), List.getElem?_eq_getElem hi', Option.some.injEq] at this
    exact this
  have hXP : ∀ p, p ∈ xs → PosOf s0 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact pos_isPos hw _ _
  have hXPpos : ∀ p, p ∈ xs → IsPos p := fun p hp => ⟨s0, hXP p hp⟩
  -- the digit alignment
  let N : M → M → Prop := fun b c => ∃ p q i, ∃ (hi : i < (digList p).length)
    (hj : i < (digList q).length), (digList p)[i] = b ∧ (digList q)[i] = c
  have hdig : ∀ p, IsChain DigitLt (DigitOf p) (digList p) := digList_chain hw
  have hdas := digitLt_asymm hw
  have hN : ∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt := by
    intro p q _ _
    refine (ra_iff hdas hdas (hdig p) (hdig q)).mpr fun i j hi hj => ⟨?_, ?_⟩
    · rintro ⟨p', q', k, hk1, hk2, e1, e2⟩
      have hpp : p' = p := hw.digitUnique p' p _ (e1 ▸ ((hdig p').2 _).mp (List.getElem_mem _))
        (((hdig p).2 _).mp (List.getElem_mem _))
      have hqq : q' = q := hw.digitUnique q' q _ (e2 ▸ ((hdig q').2 _).mp (List.getElem_mem _))
        (((hdig q).2 _).mp (List.getElem_mem _))
      subst hpp hqq
      have := (chain_getElem_inj hdas (hdig p').1 hk1 hi).mp e1
      have := (chain_getElem_inj hdas (hdig q').1 hk2 hj).mp e2
      omega
    · rintro rfl
      exact ⟨p, q, i, hi, hj, rfl, rfl⟩
  -- the extremal embeddings
  let Lf : M → M → Prop := fun p q => (p ∈ xs ∧ GR lmost xs p q) ∨
    ∃ z, IsZStr z ∧ PosOf z p ∧ GR lmost (posList z) p q
  let Rt : M → M → Prop := fun p q => (p ∈ xs ∧ GR rmost xs p q) ∨
    ∃ z, IsZStr z ∧ PosOf z p ∧ GR rmost (posList z) p q
  have hnotz : ∀ p z, p ∈ xs → IsZStr z → PosOf z p → False := by
    intro p z hp hz hpz
    have := hw.posUnique z s0 p hpz (hXP p hp)
    subst this
    exact hw.kinds z ⟨hs0, hz⟩
  have hgraphX : ∀ (ext : List ℕ → List ℕ → ℕ → ℕ) (E : M → M → Prop),
      (∀ p q, E p q ↔ (p ∈ xs ∧ GR ext xs p q) ∨ ∃ z, IsZStr z ∧ PosOf z p ∧ GR ext (posList z) p q) →
      ∀ t, IsSStr t → Graph E xs t (ext (xs.map symAt') (wordOf t)) := by
    intro ext E hE t ht i j hi hj
    rw [hE, ← gr_iff hw hxs ht i j hi hj]
    constructor
    · rintro (⟨-, h⟩ | ⟨z, hz, hpz, -⟩)
      · exact h
      · exact (hnotz _ z (List.getElem_mem _) hz hpz).elim
    · exact fun h => Or.inl ⟨List.getElem_mem _, h⟩
  have hgraphZ : ∀ (ext : List ℕ → List ℕ → ℕ → ℕ) (E : M → M → Prop),
      (∀ p q, E p q ↔ (p ∈ xs ∧ GR ext xs p q) ∨ ∃ z, IsZStr z ∧ PosOf z p ∧ GR ext (posList z) p q) →
      ∀ z, IsZStr z → ∀ t, IsSStr t →
        Graph E (posList z) t (ext ((posList z).map symAt') (wordOf t)) := by
    intro ext E hE z hz t ht i j hi hj
    rw [hE, ← gr_iff hw (hzchain z) ht i j hi hj]
    constructor
    · rintro (⟨hmem, -⟩ | ⟨z', hz', hpz', h⟩)
      · exact (hnotz _ z hmem hz (pos_isPos hw i hi)).elim
      · have := hw.posUnique z' z _ hpz' (pos_isPos hw i hi)
        subst this
        exact h
    · exact fun h => Or.inr ⟨z, hz, pos_isPos hw i hi, h⟩
  have hXsub : ∀ t, IsSStr t → List.Sublist (xs.map symAt') (wordOf t) := fun t ht => by
    rw [hxsX]; exact hX.1 _ (mem_instM_S.mpr ⟨t, ht, rfl⟩)
  have hZsub : ∀ z, IsZStr z → ∀ t, IsSStr t → List.Sublist ((posList z).map symAt') (wordOf t) :=
    fun z hz t ht => (hprom _ (mem_instM_Z.mpr ⟨z, hz, rfl⟩)).1 _ (mem_instM_S.mpr ⟨t, ht, rfl⟩)
  have hembX : ∀ t, IsSStr t → EmbL N Lf (· ∈ xs) t ∧ EmbR N Rt (· ∈ xs) t := fun t ht =>
    ⟨(embL_iff hw hN hxs hXPpos).mpr ⟨_, lmost_leftmost (hXsub t ht),
      hgraphX lmost Lf (fun _ _ => Iff.rfl) t ht⟩,
     (embR_iff hw hN hxs hXPpos).mpr ⟨_, rmost_rightmost (hXsub t ht),
      hgraphX rmost Rt (fun _ _ => Iff.rfl) t ht⟩⟩
  have hembZ : ∀ z, IsZStr z → ∀ t, IsSStr t →
      EmbL N Lf (PosOf z) t ∧ EmbR N Rt (PosOf z) t := fun z hz t ht =>
    ⟨(embL_iff hw hN (hzchain z) (hzpos z)).mpr ⟨_, lmost_leftmost (hZsub z hz t ht),
      hgraphZ lmost Lf (fun _ _ => Iff.rfl) z hz t ht⟩,
     (embR_iff hw hN (hzchain z) (hzpos z)).mpr ⟨_, rmost_rightmost (hZsub z hz t ht),
      hgraphZ rmost Rt (fun _ _ => Iff.rfl) z hz t ht⟩⟩
  -- the alignments of words
  let AX : M → M → Prop := fun x y => ∃ i, ∃ hi : i < xs.length, xs[i] = x ∧
    ∃ z, ∃ hj : i < (posList z).length, (posList z)[i] = y
  let Np : M → M → Prop := fun y y' => ∃ z z' i, ∃ (hi : i < (posList z).length)
    (hj : i < (posList z').length), (posList z)[i] = y ∧ (posList z')[i] = y'
  have hAX : ∀ z, IsZStr z → RA AX (· ∈ xs) (PosOf z) PosLt PosLt := by
    intro z hz
    refine (ra_iff has has hxs (hzchain z)).mpr fun i j hi hj => ⟨?_, ?_⟩
    · rintro ⟨i', hi', e1, z', hj', e2⟩
      have := (chain_getElem_inj has hxs.1 hi' hi).mp e1
      subst this
      have hzz : z' = z := hw.posUnique z' z _ (e2 ▸ pos_isPos hw i' hj') (pos_isPos hw j hj)
      subst hzz
      exact (chain_getElem_inj has (hzchain z').1 hj' hj).mp e2
    · rintro rfl
      exact ⟨i, hi, rfl, z, hj, rfl⟩
  have hNp : ∀ z z', IsZStr z → IsZStr z' → RA Np (PosOf z) (PosOf z') PosLt PosLt := by
    intro z z' _ _
    refine (ra_iff has has (hzchain z) (hzchain z')).mpr fun i j hi hj => ⟨?_, ?_⟩
    · rintro ⟨y, y', k, hk1, hk2, e1, e2⟩
      have h1 : y = z := hw.posUnique y z _ (e1 ▸ pos_isPos hw k hk1) (pos_isPos hw i hi)
      have h2 : y' = z' := hw.posUnique y' z' _ (e2 ▸ pos_isPos hw k hk2) (pos_isPos hw j hj)
      subst h1 h2
      have := (chain_getElem_inj has (hzchain y).1 hk1 hi).mp e1
      have := (chain_getElem_inj has (hzchain y').1 hk2 hj).mp e2
      omega
    · rintro rfl
      exact ⟨z, z', i, hi, hj, rfl, rfl⟩
  -- the injection of `Z` into a longest string of `S`
  obtain ⟨w1, hw1, hmax⟩ := Finset.exists_max_image (instM M).S List.length ⟨_, hw0⟩
  obtain ⟨s1, hs1, rfl⟩ := mem_instM_S.mp hw1
  have hlen1 : (instM M).Z.card ≤ (posList s1).length := by
    have : maxLen (instM M).S ≤ (wordOf s1).length := Finset.sup_le fun w hw' => hmax w hw'
    simp only [zBoundConst, one_mul] at hbound
    simpa [wordOf] using hbound.trans this
  let e := (instM M).Z.equivFin
  let F : M → M → Prop := fun z q => ∃ hz : wordOf z ∈ (instM M).Z,
    ∃ hk : (e ⟨wordOf z, hz⟩ : ℕ) < (posList s1).length, (posList s1)[(e ⟨wordOf z, hz⟩ : ℕ)] = q
  refine ⟨N, (· ∈ xs), Lf, Rt, AX, Np, F, hN, s0, hs0, hXP, ?_, fun z hz => ?_, fun z hz => ⟨hAX z hz,
    fun hsw => ?_⟩, hNp, s1, hs1, fun z hz => ?_, fun z z' q hz hz' hq hF hF' => ?_⟩
  · refine (mcsC_iff hw hN hxs hXPpos hs0 hembX).mpr ?_
    rw [hxsX]; exact hX
  · exact (mcsC_iff hw hN (hzchain z) (hzpos z) hs0 (hembZ z hz)).mpr
      (hprom _ (mem_instM_Z.mpr ⟨z, hz, rfl⟩))
  · have := (sameW_iff hw hN hxs (hzchain z) hXPpos (hzpos z) (hAX z hz)).mp hsw
    rw [hxsX] at this
    exact hXZ (mem_instM_Z.mpr ⟨z, hz, this.symm⟩)
  · have hzm : wordOf z ∈ (instM M).Z := mem_instM_Z.mpr ⟨z, hz, rfl⟩
    have hk : (e ⟨wordOf z, hzm⟩ : ℕ) < (posList s1).length :=
      lt_of_lt_of_le (e ⟨wordOf z, hzm⟩).isLt hlen1
    exact ⟨_, pos_isPos hw _ hk, hzm, hk, rfl⟩
  · obtain ⟨hzm, hk, e1⟩ := hF
    obtain ⟨hzm', hk', e2⟩ := hF'
    have hkk := (chain_getElem_inj has (hzchain s1).1 hk hk').mp (e1.trans e2.symm)
    have hee : e ⟨wordOf z, hzm⟩ = e ⟨wordOf z', hzm'⟩ := Fin.ext hkk
    have hww : wordOf z = wordOf z' := congrArg Subtype.val (e.injective hee)
    exact (sameW_iff hw hN (hzchain z) (hzchain z') (hzpos z) (hzpos z') (hNp z z' hz hz')).mpr hww

/-- **The certificate characterizes the yes-instances.** -/
theorem exists_kSem_iff :
    (∃ (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop),
      KSem N XP Lf Rt AX Np F) ↔ IsYes (instM M) :=
  ⟨fun ⟨_, _, _, _, _, _, _, h⟩ => isYes_of_kSem hw h, exists_kSem_of_isYes hw⟩

end AMProof
