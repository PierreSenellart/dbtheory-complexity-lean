import Mathlib

/-!
# Greedy embeddings of a string into a string of positions

The positions are elements of a type with a strict total order `lt`; a string is
read on the positions satisfying `Bk`, each carrying the letter `ltr`. An
embedding of `X` is an increasing list of positions spelling `X`; the leftmost
(greedy) one, `IsLG`, takes at each step the first position carrying the next
letter. It is below every embedding (`IsLG.not_lt`), unique (`IsLG.unique`) and
exists whenever an embedding does (`exists_isLG`). With the leftmost embedding
and the rightmost one (the leftmost for the reversed order), one decides whether
inserting a letter keeps `X` a subsequence (`ins_iff`).
-/

namespace MCSProof

open List

/-- A strict total order. -/
structure SLO {A : Type} (lt : A → A → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a

theorem SLO.flip {A : Type} {lt : A → A → Prop} (h : SLO lt) : SLO (flip lt) :=
  ⟨h.irrefl, fun a b c h1 h2 => h.trans c b a h2 h1, fun a b => by
    rcases h.total a b with h' | h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'⟩

theorem SLO.asymm {A : Type} {lt : A → A → Prop} (h : SLO lt) {a b : A} (h1 : lt a b)
    (h2 : lt b a) : False := h.irrefl a (h.trans a b a h1 h2)

section Greedy

variable {A : Type} (lt : A → A → Prop) (Bk : A → Prop) (ltr : A → Bool)

/-- An embedding of `X`: increasing positions of the string, spelling `X`. -/
def IsEmb (qs : List A) (X : List Bool) : Prop :=
  qs.Pairwise lt ∧ (∀ q ∈ qs, Bk q) ∧ qs.map ltr = X

/-- The leftmost embedding of `X`. -/
def IsLG (fs : List A) (X : List Bool) : Prop :=
  fs.map ltr = X ∧ ∀ i (hi : i < fs.length), Bk fs[i] ∧ (∀ h0 : 0 < i, lt fs[i - 1] fs[i]) ∧
    ∀ r, Bk r → (∀ h0 : 0 < i, lt fs[i - 1] r) → lt r fs[i] → ltr r ≠ ltr fs[i]

variable {lt Bk ltr} (hlt : SLO lt)
include hlt

theorem pairwise_of_succ {fs : List A}
    (h : ∀ i (hi : i < fs.length) (h0 : 0 < i), lt fs[i - 1] fs[i]) : fs.Pairwise lt := by
  rw [pairwise_iff_getElem]
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := h (j + 1) hj (by omega)
    simp only [Nat.add_sub_cancel] at h1
    rcases Nat.lt_or_ge i j with hij' | hij'
    · exact hlt.trans _ _ _ (ih (by omega) hij') h1
    · obtain rfl : i = j := by omega
      exact h1

theorem IsLG.isEmb {fs : List A} {X : List Bool} (h : IsLG lt Bk ltr fs X) :
    IsEmb lt Bk ltr fs X :=
  ⟨pairwise_of_succ hlt fun i hi h0 => (h.2 i hi).2.1 h0,
    fun q hq => by
      obtain ⟨i, hi, rfl⟩ := getElem_of_mem hq
      exact (h.2 i hi).1, h.1⟩

/-- **The leftmost embedding is below every partial embedding.** -/
theorem IsLG.not_lt {fs : List A} {X : List Bool} (h : IsLG lt Bk ltr fs X) {hs : List A}
    (hp : hs.Pairwise lt) (hb : ∀ q ∈ hs, Bk q)
    (hl : ∀ j (hj : j < hs.length), ∃ hj' : j < fs.length, ltr hs[j] = ltr fs[j]) :
    ∀ j (hj : j < hs.length) (hj' : j < fs.length), ¬ lt hs[j] fs[j] := by
  intro j
  induction j with
  | zero =>
    intro hj hj' hlt0
    obtain ⟨_, hl0⟩ := hl 0 hj
    exact (h.2 0 hj').2.2 hs[0] (hb _ (getElem_mem _)) (fun h0 => absurd h0 (lt_irrefl 0))
      hlt0 hl0
  | succ j ih =>
    intro hj hj' hlt0
    obtain ⟨_, hl0⟩ := hl (j + 1) hj
    have hprev := ih (by omega) (by omega)
    have hlt1 : lt hs[j] hs[j + 1] := pairwise_iff_getElem.mp hp j (j + 1) _ _ (by omega)
    have hfr : lt fs[j] hs[j + 1] := by
      rcases hlt.total fs[j] hs[j] with h1 | h1 | h1
      · exact hlt.trans _ _ _ h1 hlt1
      · rw [h1]; exact hlt1
      · exact absurd h1 hprev
    exact (h.2 (j + 1) hj').2.2 hs[j + 1] (hb _ (getElem_mem _))
      (fun _ => by simpa using hfr) hlt0 hl0

/-- **The leftmost embedding is unique.** -/
theorem IsLG.unique {fs fs' : List A} {X : List Bool} (h : IsLG lt Bk ltr fs X)
    (h' : IsLG lt Bk ltr fs' X) : fs = fs' := by
  have hlen : fs.length = fs'.length := by
    have e := congrArg List.length (h.1.trans h'.1.symm)
    simpa using e
  have hlet : ∀ j (hj : j < fs.length) (hj' : j < fs'.length), ltr fs[j] = ltr fs'[j] := by
    intro j hj hj'
    have e1 : (fs.map ltr)[j]'(by simpa using hj) = (fs'.map ltr)[j]'(by simpa using hj') := by
      simp only [h.1, h'.1]
    simpa using e1
  have e := (h'.isEmb hlt)
  have e0 := (h.isEmb hlt)
  refine ext_getElem hlen fun j hj hj' => ?_
  have a1 := h.not_lt hlt e'.1 e'.2.1 (fun j hj => ⟨by omega, (hlet j (by omega) hj).symm⟩) j hj' hj
  have a2 := h'.not_lt hlt e0.1 e0.2.1 (fun j hj => ⟨by omega, hlet j hj (by omega)⟩) j hj hj'
  rcases hlt.total fs[j] fs'[j] with h1 | h1 | h1
  · exact absurd h1 a2
  · exact h1
  · exact absurd h1 a1
where e' := h'.isEmb hlt

theorem exists_min [Finite A] {C : A → Prop} (hC : ∃ a, C a) :
    ∃ m, C m ∧ ∀ r, C r → ¬ lt r m := by
  have : IsTrans A lt := ⟨hlt.trans⟩
  have : Std.Irrefl lt := ⟨hlt.irrefl⟩
  have wf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
  obtain ⟨m, hm, hmin⟩ := wf.has_min {a | C a} hC
  exact ⟨m, hm, fun r hr => hmin r hr⟩

/-- **The leftmost embedding exists** when an embedding does. -/
theorem exists_isLG [Finite A] : ∀ (X : List Bool) (hs : List A), IsEmb lt Bk ltr hs X →
    ∃ fs, IsLG lt Bk ltr fs X := by
  intro X
  induction X using List.reverseRecOn with
  | nil =>
    intro hs _
    exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | append_singleton Y b ih =>
    intro hs ⟨hp, hb, hm⟩
    have hlen : hs.length = Y.length + 1 := by
      have e := congrArg List.length hm
      simpa using e
    obtain ⟨fs', hfs'⟩ := ih hs.dropLast
      ⟨hp.sublist (dropLast_sublist _), fun q hq => hb q (mem_of_mem_dropLast hq),
        by rw [map_dropLast, hm]; simp⟩
    have hlen' : fs'.length = Y.length := by
      have e := congrArg List.length hfs'.1
      simpa using e
    -- the candidates for the last position
    let C : A → Prop := fun r => Bk r ∧ ltr r = b ∧ ∀ h0 : 0 < fs'.length,
      lt fs'[fs'.length - 1] r
    have hlast : hs.length - 1 < hs.length := by omega
    have hC : C hs[hs.length - 1] := by
      refine ⟨hb _ (getElem_mem _), ?_, fun h0 => ?_⟩
      · have e := congrArg (fun l => l[Y.length]?) hm
        simp only [getElem?_map, getElem?_concat_length] at e
        rw [getElem?_eq_getElem (by omega)] at e
        simp only [Option.map_some, Option.some.injEq] at e
        have hidx : hs.length - 1 = Y.length := by omega
        simp only [hidx]
        exact e
      · -- `fs'` is below `hs.dropLast`, whose last element is before the last of `hs`
        have hd := hfs'.not_lt hlt (hp.sublist (dropLast_sublist _))
          (fun q hq => hb q (mem_of_mem_dropLast hq))
          (fun j hj => ⟨by simp at hj; omega, by
            have e1 := congrArg (fun l => l[j]?) (show hs.dropLast.map ltr = Y by
              rw [map_dropLast, hm]; simp)
            have e2 := congrArg (fun l => l[j]?) hfs'.1
            simp only [getElem?_map] at e1 e2
            rw [getElem?_eq_getElem hj] at e1
            rw [getElem?_eq_getElem (by simp at hj; omega)] at e2
            simp only [Option.map_some] at e1 e2
            exact Option.some.inj (e1.trans e2.symm)⟩)
          (fs'.length - 1) (by simp; omega) (by omega)
        have hlt1 : lt hs[fs'.length - 1] hs[hs.length - 1] :=
          pairwise_iff_getElem.mp hp _ _ (by omega) hlast (by omega)
        simp only [getElem_dropLast] at hd
        rcases hlt.total fs'[fs'.length - 1] hs[fs'.length - 1] with h1 | h1 | h1
        · exact hlt.trans _ _ _ h1 hlt1
        · rw [h1]; exact hlt1
        · exact absurd h1 hd
    obtain ⟨m, hmC, hmin⟩ := exists_min hlt ⟨_, hC⟩
    refine ⟨fs' ++ [m], by rw [map_append, hfs'.1, map_singleton, hmC.2.1], fun i hi => ?_⟩
    simp only [length_append, length_singleton] at hi
    rcases Nat.lt_or_ge i fs'.length with hi' | hi'
    · have := hfs'.2 i hi'
      rw [getElem_append_left hi']
      refine ⟨this.1, fun h0 => ?_, fun r hr h1 h2 => ?_⟩
      · rw [getElem_append_left (by omega)]; exact this.2.1 h0
      · exact this.2.2 r hr (fun h0 => by
          have := h1 h0; rwa [getElem_append_left (by omega)] at this) h2
    · obtain rfl : i = fs'.length := by omega
      rw [getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, getElem_singleton]
      refine ⟨hmC.1, fun h0 => ?_, fun r hr h1 h2 hl => ?_⟩
      · rw [getElem_append_left (by omega)]; exact hmC.2.2 h0
      · refine hmin r ⟨hr, by rw [hl, hmC.2.1], fun h0 => ?_⟩ h2
        have := h1 h0
        rwa [getElem_append_left (by omega)] at this

/-! ### Prefixes and suffixes -/

section Ins

variable {pl : List A} {F G : A → A}

theorem lg_not_lt (hf : IsLG lt Bk ltr (pl.map F) (pl.map ltr)) {k : ℕ} {hs : List A}
    (hp : hs.Pairwise lt) (hb : ∀ q ∈ hs, Bk q) (hm : hs.map ltr = (pl.map ltr).take k) :
    ∀ j (hj : j < hs.length) (hj' : j < pl.length), ¬ lt hs[j] (F pl[j]) := by
  intro j hj hj'
  have := hf.not_lt hlt hp hb (fun j hj => ⟨by
      have e := congrArg List.length hm
      simp at e ⊢; omega, by
      have e := congrArg (fun l => l[j]?) hm
      have e2 := congrArg (fun l => l[j]?) hf.1
      have hjk : j < k := by
        have e := congrArg List.length hm
        simp at e; omega
      simp only [getElem?_map, getElem?_take, hjk, if_true] at e e2
      rw [getElem?_eq_getElem hj] at e
      rw [getElem?_eq_getElem (by have e := congrArg List.length hm; simp at e; omega)] at e e2
      simp only [Option.map_some] at e e2
      simp only [getElem_map]
      exact Option.some.inj (e.trans e2.symm)⟩) j hj (by simpa using hj')
  simpa using this

theorem rg_not_lt (hg : IsLG (flip lt) Bk ltr (pl.reverse.map G) (pl.reverse.map ltr)) {k : ℕ}
    {hs : List A} (hp : hs.Pairwise lt) (hb : ∀ q ∈ hs, Bk q)
    (hm : hs.map ltr = (pl.map ltr).drop k) :
    ∀ j (hj : j < hs.length) (hj' : k + j < pl.length), ¬ lt (G pl[k + j]) hs[j] := by
  intro j hj hj'
  have hlen : hs.length = pl.length - k := by
    have e := congrArg List.length hm; simpa using e
  have hrev : hs.reverse.map ltr = (pl.reverse.map ltr).take (pl.length - k) := by
    rw [map_reverse, hm, reverse_drop, map_reverse]
    simp
  have := lg_not_lt hlt.flip hg (hs := hs.reverse) (pairwise_reverse.mpr hp)
    (fun q hq => hb q (mem_reverse.mp hq)) hrev (hs.length - 1 - j) (by simp; omega)
    (by simp; omega)
  simp only [getElem_reverse] at this
  have e1 : hs.length - 1 - (hs.length - 1 - j) = j := by omega
  have e2 : pl.length - 1 - (hs.length - 1 - j) = k + j := by omega
  simp only [e1, e2, flip] at this
  exact this

/-- **Inserting a letter**: `X` with `c` inserted at `i` is a subsequence exactly
when `c` occurs strictly between the end of the leftmost embedding of the first
`i` letters and the start of the rightmost embedding of the others. -/
theorem ins_iff (hf : IsLG lt Bk ltr (pl.map F) (pl.map ltr))
    (hg : IsLG (flip lt) Bk ltr (pl.reverse.map G) (pl.reverse.map ltr)) (i : ℕ)
    (hi : i ≤ pl.length) (c : Bool) :
    (∃ hs, IsEmb lt Bk ltr hs ((pl.map ltr).take i ++ c :: (pl.map ltr).drop i)) ↔
      ∃ r, Bk r ∧ ltr r = c ∧ (∀ h : 0 < i, lt (F (pl[i - 1]'(by omega))) r) ∧
        (∀ h : i < pl.length, lt r (G pl[i])) := by
  have hfE := hf.isEmb hlt
  have hgE := hg.isEmb hlt.flip
  have hGp : (pl.map G).Pairwise lt := by
    have := hgE.1
    rw [map_reverse, pairwise_reverse] at this
    exact this
  have hGb : ∀ q ∈ pl.map G, Bk q := fun q hq =>
    hgE.2.1 q (by rw [map_reverse]; exact mem_reverse.mpr hq)
  have hGl : (pl.map G).map ltr = pl.map ltr := by
    have := hgE.2.2
    rw [map_reverse, map_reverse, ← map_reverse] at this
    simpa using congrArg List.reverse this
  -- comparisons inside the two embeddings
  have hFlt : ∀ j j' (hj : j < pl.length) (hj' : j' < pl.length), j < j' → lt (F pl[j]) (F pl[j']) :=
    fun j j' hj hj' hjj => by
      have := pairwise_iff_getElem.mp hfE.1 j j' (by simpa using hj) (by simpa using hj') hjj
      simpa using this
  have hGlt : ∀ j j' (hj : j < pl.length) (hj' : j' < pl.length), j < j' → lt (G pl[j]) (G pl[j']) :=
    fun j j' hj hj' hjj => by
      have := pairwise_iff_getElem.mp hGp j j' (by simpa using hj) (by simpa using hj') hjj
      simpa using this
  constructor
  · rintro ⟨hs, hp, hb, hm⟩
    have hlen : hs.length = pl.length + 1 := by
      have e := congrArg List.length hm
      simp at e; omega
    have hi' : i < hs.length := by omega
    refine ⟨hs[i], hb _ (getElem_mem _), ?_, fun h0 => ?_, fun h1 => ?_⟩
    · have e := congrArg (fun l => l[i]?) hm
      simp only [getElem?_map] at e
      rw [getElem?_eq_getElem hi', getElem?_append_right (by simp <;> omega)] at e
      simpa [Nat.min_eq_left hi] using e
    · -- the leftmost embedding of the first `i` letters ends before `hs[i]`
      have hm' : (hs.take i).map ltr = (pl.map ltr).take i := by
        rw [map_take, hm, take_append_of_le_length (by simp <;> omega), take_of_length_le]
        simp <;> omega
      have := lg_not_lt hlt hf (hp.sublist (take_sublist _ _))
        (fun q hq => hb q (mem_of_mem_take hq)) hm' (i - 1) (by simp; omega) (by omega)
      simp only [getElem_take] at this
      have h2 : lt hs[i - 1] hs[i] := pairwise_iff_getElem.mp hp _ _ (by omega) hi' (by omega)
      rcases hlt.total (F pl[i - 1]) hs[i - 1] with h3 | h3 | h3
      · exact hlt.trans _ _ _ h3 h2
      · rw [h3]; exact h2
      · exact absurd h3 this
    · -- the rightmost embedding of the other letters starts after `hs[i]`
      have hm' : (hs.drop (i + 1)).map ltr = (pl.map ltr).drop i := by
        rw [map_drop, hm]
        simp [drop_append, Nat.min_eq_left hi]
      have := rg_not_lt hlt hg (hp.sublist (drop_sublist _ _))
        (fun q hq => hb q (mem_of_mem_drop hq)) hm' 0 (by simp; omega) (by omega)
      simp only [Nat.add_zero, getElem_drop] at this
      have h2 : lt hs[i] hs[i + 1] := pairwise_iff_getElem.mp hp _ _ hi' (by omega) (by omega)
      rcases hlt.total hs[i + 1] (G pl[i]) with h3 | h3 | h3
      · exact hlt.trans _ _ _ h2 h3
      · rw [← h3]; exact h2
      · exact absurd h3 this
  · rintro ⟨r, hr, hc, h0, h1⟩
    refine ⟨(pl.map F).take i ++ r :: (pl.map G).drop i, ?_, ?_, ?_⟩
    · rw [pairwise_append, pairwise_cons]
      refine ⟨hfE.1.sublist (take_sublist _ _), ⟨fun b hb => ?_, hGp.sublist (drop_sublist _ _)⟩,
        fun a ha b hb => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := getElem_of_mem hb
        simp only [getElem_drop, getElem_map]
        simp only [length_drop, length_map] at hj
        have hr' := h1 (by omega)
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0; simpa using hr'
        · exact hlt.trans _ _ _ hr' (hGlt _ _ _ _ (by omega))
      · obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
        simp only [getElem_take, getElem_map]
        simp only [length_take, length_map] at hj
        have hlr : lt (F pl[j]) r := by
          have := h0 (by omega)
          rcases Nat.lt_or_ge j (i - 1) with hj1 | hj1
          · exact hlt.trans _ _ _ (hFlt _ _ _ _ hj1) this
          · have : j = i - 1 := by omega
            subst this; exact (by assumption)
        rcases mem_cons.mp hb with rfl | hb
        · exact hlr
        · obtain ⟨j', hj', rfl⟩ := getElem_of_mem hb
          simp only [getElem_drop, getElem_map]
          simp only [length_drop, length_map] at hj'
          have hr' := h1 (by omega)
          refine hlt.trans _ _ _ hlr ?_
          rcases Nat.eq_zero_or_pos j' with hj0 | hj0
          · subst hj0; simpa using hr'
          · exact hlt.trans _ _ _ hr' (hGlt _ _ _ _ (by omega))
    · intro q hq
      rcases mem_append.mp hq with hq | hq
      · exact hfE.2.1 q (mem_of_mem_take hq)
      · rcases mem_cons.mp hq with rfl | hq
        · exact hr
        · exact hGb q (mem_of_mem_drop hq)
    · rw [map_append, map_cons, map_take, map_drop, hfE.2.2, hGl, hc]

end Ins

omit hlt in
/-- **Subsequences of an embedded string are embedded.** -/
theorem IsEmb.sublist {hs : List A} {X Y : List Bool} (h : IsEmb lt Bk ltr hs Y) (hXY : X <+ Y) :
    ∃ hs', IsEmb lt Bk ltr hs' X := by
  obtain ⟨hp, hb, hm⟩ := h
  rw [← hm] at hXY
  obtain ⟨hs', hsub, rfl⟩ := sublist_map_iff.mp hXY
  exact ⟨hs', hp.sublist hsub, fun q hq => hb q (hsub.subset hq), rfl⟩

end Greedy

/-- **A proper supersequence contains a one-letter insertion.** -/
theorem exists_ins {X Y : List Bool} (h : X <+ Y) (hne : X ≠ Y) :
    ∃ i, i ≤ X.length ∧ ∃ c, X.take i ++ c :: X.drop i <+ Y := by
  induction h with
  | slnil => exact absurd rfl hne
  | @cons l₁ l₂ a h' _ => exact ⟨0, Nat.zero_le _, a, by simpa using h'.cons_cons a⟩
  | @cons_cons l₁ l₂ a h' ih =>
    obtain ⟨i, hi, c, hc⟩ := ih (fun e => hne (by rw [e]))
    exact ⟨i + 1, by simp; omega, c, by simpa using hc.cons_cons a⟩

end MCSProof
