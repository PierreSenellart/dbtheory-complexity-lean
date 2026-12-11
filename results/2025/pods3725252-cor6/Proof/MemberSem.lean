import Spec
import Proof.Sorted

/-!
# The witnesses of the membership kernel

A witness is a triple `(P, F, G)`: `P` is the leftmost embedding of a binary
string `X` in the first string of the instance, and `F` (resp. `G`) maps it
along the leftmost (resp. rightmost) embedding of `X` in every string.
`KSemF` is the first-order condition on such a triple, stated over the atoms
`Le`, `Dl`, `One` of the vocabulary, and asks moreover that no single letter can
be inserted in `X` (`MaxC`). On well-formed structures, its solutions are in
bijection with the maximal common subsequences (`ksem_imp`, `mcs_imp`).
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity List

/-! ### The kernel, over arbitrary atoms -/

section Atoms

variable {A : Type} (Le : A → A → Prop) (Dl One : A → Prop)

/-- The strict order. -/
def LtR (x y : A) : Prop := Le x y ∧ x ≠ y

/-- `p` is in the string opened by the delimiter `s`. -/
def IBR (s p : A) : Prop := Dl s ∧ LtR Le s p ∧ ∀ q, LtR Le s q → Le q p → ¬ Dl q

/-- The strict order, or its converse. -/
def LtO (o : Bool) (x y : A) : Prop := if o then LtR Le x y else LtR Le y x

/-- Same letter. -/
def SameR (x y : A) : Prop := (One x ↔ One y)

/-- The letter `c`. -/
def LetterR (c : Bool) (r : A) : Prop := if c then One r else ¬ One r

/-- The first delimiter. -/
def FirstDlR (s : A) : Prop := Dl s ∧ ∀ t, Dl t → Le s t

/-- The greedy relations, in the order `LtO o`. -/
def GreedyF (o : Bool) (P : A → Prop) (F : A → A → Prop) : Prop :=
  (∀ p q, F p q → P p ∧ SameR One q p ∧ ∃ s, IBR Le Dl s q) ∧
  (∀ p s, P p → Dl s → ∃ q, IBR Le Dl s q ∧ F p q) ∧
  (∀ p s q q', IBR Le Dl s q → IBR Le Dl s q' → F p q → F p q' → q = q') ∧
  (∀ p s q, P p → IBR Le Dl s q → F p q →
    (FirstR (LtO Le o) P p → ∀ r, IBR Le Dl s r → LtO Le o r q → ¬ SameR One r p) ∧
    (∀ p' q', PredR (LtO Le o) P p' p → IBR Le Dl s q' → F p' q' →
      LtO Le o q' q ∧ ∀ r, IBR Le Dl s r → LtO Le o q' r → LtO Le o r q → ¬ SameR One r p))

/-- No insertion of the letter `c` is a common subsequence. -/
def MaxC (c : Bool) (P : A → Prop) (F G : A → A → Prop) : Prop :=
  (∀ p, P p → ∃ s, Dl s ∧ ∀ r, IBR Le Dl s r → LetterR One c r → ∀ q, IBR Le Dl s q → G p q →
      LtR Le r q → ∃ p' q', PredR (LtR Le) P p' p ∧ IBR Le Dl s q' ∧ F p' q' ∧ ¬ LtR Le q' r) ∧
  (∃ s, Dl s ∧ ∀ r, IBR Le Dl s r → LetterR One c r →
      ∃ p' q', LastR (LtR Le) P p' ∧ IBR Le Dl s q' ∧ F p' q' ∧ ¬ LtR Le q' r)

/-- **The kernel.** -/
def KSemF (P : A → Prop) (F G : A → A → Prop) : Prop :=
  (∀ p, P p → ∃ s, FirstDlR Le Dl s ∧ IBR Le Dl s p) ∧ (∀ p, P p → F p p) ∧
    GreedyF Le Dl One true P F ∧ GreedyF Le Dl One false P G ∧
    MaxC Le Dl One false P F G ∧ MaxC Le Dl One true P F G

theorem ltO_true : LtO Le true = LtR Le := by
  funext x y; simp [LtO]

theorem ltO_false : LtO Le false = flip (LtR Le) := by
  funext x y; simp [LtO, flip]

end Atoms

/-! ### On the structures of the vocabulary of words -/

section Spec

open Classical

variable {A : Type} [Spec.L.Structure A]

/-- The kernel, on a structure. -/
abbrev KSem (P : A → Prop) (F G : A → A → Prop) : Prop :=
  KSemF (Spec.Le (A := A)) Spec.Delim Spec.One P F G

/-- The letter of a position. -/
noncomputable def ltrS (x : A) : Bool := decide (Spec.One x)

theorem one_iff_ltrS (x : A) : Spec.One x ↔ ltrS x = true := by simp [ltrS]

theorem sameR_iff (x y : A) : SameR Spec.One x y ↔ ltrS x = ltrS y := by
  simp [SameR, ltrS]

theorem letterR_iff (c : Bool) (r : A) : LetterR Spec.One c r ↔ ltrS r = c := by
  cases c <;> simp [LetterR, ltrS]

theorem ltR_eq : LtR (Spec.Le (A := A)) = Spec.Lt := rfl

theorem greedyF_iff (o : Bool) (P : A → Prop) (F : A → A → Prop) :
    GreedyF Spec.Le Spec.Delim Spec.One o P F ↔
      GreedyRel (LtO Spec.Le o) Spec.InBlock Spec.Delim ltrS P F := by
  simp only [GreedyF, GreedyRel, sameR_iff, ne_eq]
  exact Iff.rfl

variable (hwf : Spec.IsWF A)
include hwf

theorem slo : SLO (Spec.Lt : A → A → Prop) := by
  obtain ⟨⟨hrefl, htrans, hanti, htot⟩, -, -⟩ := hwf
  refine ⟨fun a h => h.2 rfl, fun a b c h1 h2 => ⟨htrans a b c h1.1 h2.1, fun e => ?_⟩,
    fun a b => ?_⟩
  · subst e
    exact h1.2 (hanti a b h1.1 h2.1)
  · by_cases hab : a = b
    · exact Or.inr (Or.inl hab)
    · rcases htot a b with h | h
      · exact Or.inl ⟨h, hab⟩
      · exact Or.inr (Or.inr ⟨h, Ne.symm hab⟩)

theorem sloO (o : Bool) : SLO (LtO (Spec.Le (A := A)) o) := by
  cases o
  · rw [ltO_false]; exact (slo hwf).flip
  · rw [ltO_true]; exact slo hwf

theorem block_unique {s s' q : A} (h : Spec.InBlock s q) (h' : Spec.InBlock s' q) : s = s' := by
  rcases (slo hwf).total s s' with hlt | heq | hlt
  · exact absurd h'.1 (h.2.2 s' hlt h'.2.1.1)
  · exact heq
  · exact absurd h.1 (h'.2.2 s hlt h.2.1.1)

theorem firstDl_unique {s s' : A} (h : FirstDlR Spec.Le Spec.Delim s)
    (h' : FirstDlR Spec.Le Spec.Delim s') : s = s' :=
  hwf.1.2.2.1 s s' (h.2 s' h'.1) (h'.2 s h.1)

omit hwf in
theorem subseqOf_iff_emb (X : List Bool) (s : A) :
    Spec.SubseqOf X s ↔ ∃ qs, IsEmb Spec.Lt (Spec.InBlock s) ltrS qs X := by
  constructor
  · rintro ⟨qs, hp, hb, hf⟩
    exact ⟨qs, hp, hb, (Spec.eq_map_of_forall₂ ltrS one_iff_ltrS hf).symm⟩
  · rintro ⟨qs, hp, hb, rfl⟩
    exact ⟨qs, hp, hb, List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun q _ => one_iff_ltrS q)⟩

omit hwf in
theorem isCommon_sublist {X Y : List Bool} (hY : Spec.IsCommon A Y) (h : X <+ Y) :
    Spec.IsCommon A X := by
  intro s hs
  obtain ⟨qs, hqs⟩ := (subseqOf_iff_emb Y s).mp (hY s hs)
  exact (subseqOf_iff_emb X s).mpr (hqs.sublist h)

omit hwf in
/-- **Maximality is the absence of a common one-letter insertion.** -/
theorem isMCSOf_iff (X : List Bool) :
    Spec.IsMCSOf A X ↔ Spec.IsCommon A X ∧
      ∀ i, i ≤ X.length → ∀ c, ∃ s : A, Spec.Delim s ∧
        ¬ Spec.SubseqOf (X.take i ++ c :: X.drop i) s := by
  constructor
  · rintro ⟨hc, hmax⟩
    refine ⟨hc, fun i hi c => ?_⟩
    by_contra h
    push Not at h
    have := hmax _ (by
      have : X = X.take i ++ X.drop i := (take_append_drop i X).symm
      conv_lhs => rw [this]
      exact (Sublist.refl _).append (sublist_cons_self _ _)) h
    have := congrArg List.length this
    simp at this
    omega
  · rintro ⟨hc, hins⟩
    refine ⟨hc, fun Y hXY hY => ?_⟩
    by_contra hne
    obtain ⟨i, hi, c, hsub⟩ := exists_ins hXY (Ne.symm hne)
    obtain ⟨s, hs, hn⟩ := hins i hi c
    exact hn (isCommon_sublist (isCommon_sublist hY hsub) (Sublist.refl _) s hs)

/-! ### The canonical witness of a string -/

omit hwf

/-- The leftmost embedding of `X` in the string of `s`. -/
noncomputable def LG (s : A) (X : List Bool) : List A :=
  if h : ∃ fs, IsLG Spec.Lt (Spec.InBlock s) ltrS fs X then h.choose else []

/-- The rightmost embedding of `X` in the string of `s`. -/
noncomputable def RG (s : A) (X : List Bool) : List A :=
  if h : ∃ gr, IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS gr X.reverse then h.choose.reverse else []

/-- The canonical `P`. -/
def WP (s₀ : A) (X : List Bool) (p : A) : Prop := p ∈ LG s₀ X

/-- The canonical `F`. -/
def WF (s₀ : A) (X : List Bool) (p q : A) : Prop :=
  ∃ s, Spec.InBlock s q ∧ (p, q) ∈ (LG s₀ X).zip (LG s X)

/-- The canonical `G`. -/
def WG (s₀ : A) (X : List Bool) (p q : A) : Prop :=
  ∃ s, Spec.InBlock s q ∧ (p, q) ∈ (LG s₀ X).zip (RG s X)

/-- The sorted enumeration of a set. -/
noncomputable def sortedL (P : A → Prop) : List A :=
  if h : ∃ l : List A, l.Pairwise Spec.Lt ∧ ∀ x, x ∈ l ↔ P x then h.choose else []

include hwf

theorem sortedL_spec [Finite A] (P : A → Prop) :
    (sortedL P).Pairwise Spec.Lt ∧ ∀ x, x ∈ sortedL P ↔ P x := by
  have h := exists_sorted_list (slo hwf) P
  unfold sortedL
  rw [dif_pos h]
  exact h.choose_spec

theorem LG_spec {s : A} {fs : List A} {X : List Bool}
    (h : IsLG Spec.Lt (Spec.InBlock s) ltrS fs X) : LG s X = fs := by
  unfold LG
  rw [dif_pos ⟨fs, h⟩]
  have h' := Exists.choose_spec (p := fun fs => IsLG Spec.Lt (Spec.InBlock s) ltrS fs X) ⟨fs, h⟩
  exact h'.unique (slo hwf) h

theorem RG_spec {s : A} {gr : List A} {X : List Bool}
    (h : IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS gr X.reverse) : RG s X = gr.reverse := by
  unfold RG
  rw [dif_pos ⟨gr, h⟩]
  congr 1
  have h' := Exists.choose_spec
    (p := fun gr => IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS gr X.reverse) ⟨gr, h⟩
  exact h'.unique (slo hwf).flip h

omit hwf in
theorem mem_zip_map {l : List A} {f : A → A} {p q : A} :
    (p, q) ∈ l.zip (l.map f) ↔ p ∈ l ∧ q = f p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [map_cons, zip_cons_cons, mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact Or.inl ⟨rfl, h2⟩
      · exact Or.inr ⟨h1, h2⟩

omit hwf in
theorem map_getD_idxOf {l ys : List A} (hnd : l.Nodup) (hlen : ys.length = l.length) :
    l.map (fun p => ys.getD (l.idxOf p) p) = ys := by
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp only [getElem_map]
  rw [hnd.idxOf_getElem]
  simp [h2]

/-! ### From a witness to a maximal common subsequence -/

/-- **A witness is the canonical witness of a maximal common subsequence.** -/
theorem ksem_imp [Finite A] {s₀ : A} (hs₀ : FirstDlR Spec.Le Spec.Delim s₀) {P : A → Prop}
    {F G : A → A → Prop} (h : KSem P F G) :
    Spec.IsMCSOf A ((sortedL P).map ltrS) ∧ P = WP s₀ ((sortedL P).map ltrS) ∧
      F = WF s₀ ((sortedL P).map ltrS) ∧ G = WG s₀ ((sortedL P).map ltrS) := by
  obtain ⟨hK1, hK2, hGF, hGG, hM0, hM1⟩ := h
  obtain ⟨hpl, hmem⟩ := sortedL_spec hwf P
  set pl := sortedL P with hpl_def
  set X := pl.map ltrS with hX
  have hlt := slo hwf
  have hIB : ∀ s q : A, Spec.InBlock s q → Spec.Delim s := fun _ _ h => h.1
  have hF := (greedyRel_iff (sloO hwf true) (by rw [ltO_true]; exact hpl) hmem hIB).mp
    ((greedyF_iff true P F).mp hGF)
  rw [ltO_true] at hF
  have hplr : pl.reverse.Pairwise (LtO Spec.Le false) := by
    rw [ltO_false, pairwise_reverse]; exact hpl
  have hmemr : ∀ x, x ∈ pl.reverse ↔ P x := fun x => mem_reverse.trans (hmem x)
  have hG := (greedyRel_iff (sloO hwf false) hplr hmemr hIB).mp
    ((greedyF_iff false P G).mp hGG)
  rw [ltO_false] at hG
  -- the leftmost and rightmost embeddings in each string
  have hLGs : ∀ s, Spec.Delim s → ∀ f : A → A, IsLG Spec.Lt (Spec.InBlock s) ltrS (pl.map f) X →
      LG s X = pl.map f := fun s _ f hf => LG_spec hwf hf
  have hRGs : ∀ s, Spec.Delim s → ∀ g : A → A,
      IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS (pl.reverse.map g) (pl.reverse.map ltrS) →
      RG s X = pl.map g := fun s _ g hg => by
    rw [RG_spec hwf (X := X) (by rw [hX, ← map_reverse]; exact hg), map_reverse, List.reverse_reverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- maximal common subsequence
    rw [isMCSOf_iff]
    refine ⟨fun s hs => ?_, fun i hi c => ?_⟩
    · obtain ⟨f, hf, -⟩ := hF.2 s hs
      exact (subseqOf_iff_emb _ s).mpr ⟨_, hf.isEmb hlt⟩
    · have hMc : MaxC Spec.Le Spec.Delim Spec.One c P F G := by cases c <;> assumption
      have hi' : i ≤ pl.length := by simpa [hX] using hi
      rcases Nat.lt_or_ge i pl.length with hip | hip
      · have hp : P pl[i] := (hmem _).mp (getElem_mem _)
        obtain ⟨s, hs, hno⟩ := hMc.1 pl[i] hp
        refine ⟨s, hs, fun hsub => ?_⟩
        obtain ⟨f, hf, hagf⟩ := hF.2 s hs
        obtain ⟨g, hg, hagg⟩ := hG.2 s hs
        obtain ⟨r, hr, hrc, hbelow, habove⟩ :=
          (ins_iff hlt hf hg i hi' c).mp ((subseqOf_iff_emb _ s).mp hsub)
        have hgb : Spec.InBlock s (g pl[i]) := by
          have := (hg.2 (pl.length - 1 - i) (by simp; omega)).1
          simpa [getElem_reverse, show pl.length - 1 - (pl.length - 1 - i) = i by omega] using this
        obtain ⟨p', q', hpred, hq', hF', hnlt⟩ := hno r hr ((letterR_iff c r).mpr hrc) (g pl[i]) hgb
          ((hagg _ _ hgb).mpr ⟨hp, rfl⟩) (habove hip)
        obtain ⟨hi0, rfl⟩ := eq_of_predR hlt hpl hmem hip hpred
        obtain ⟨-, rfl⟩ := (hagf _ _ hq').mp hF'
        exact hnlt (hbelow hi0)
      · obtain rfl : i = pl.length := le_antisymm hi' hip
        obtain ⟨s, hs, hno⟩ := hMc.2
        refine ⟨s, hs, fun hsub => ?_⟩
        obtain ⟨f, hf, hagf⟩ := hF.2 s hs
        obtain ⟨g, hg, hagg⟩ := hG.2 s hs
        obtain ⟨r, hr, hrc, hbelow, -⟩ :=
          (ins_iff hlt hf hg pl.length le_rfl c).mp ((subseqOf_iff_emb _ s).mp hsub)
        obtain ⟨p', q', hlast, hq', hF', hnlt⟩ := hno r hr ((letterR_iff c r).mpr hrc)
        obtain ⟨hl0, rfl⟩ := eq_of_lastR hlt hpl hmem hlast
        obtain ⟨-, rfl⟩ := (hagf _ _ hq').mp hF'
        exact hnlt (hbelow hl0)
  · -- the set
    obtain ⟨f₀, hf₀, hag₀⟩ := hF.2 s₀ hs₀.1
    have hfix : pl.map f₀ = pl := by
      conv_rhs => rw [← map_id pl]
      refine map_congr_left fun p hp => ?_
      have hpP := (hmem p).mp hp
      obtain ⟨s, hs, hb⟩ := hK1 p hpP
      rw [firstDl_unique hwf hs hs₀] at hb
      exact (((hag₀ p p hb).mp (hK2 p hpP)).2).symm
    have hLG₀ : LG s₀ X = pl := by rw [hLGs s₀ hs₀.1 f₀ hf₀, hfix]
    funext p
    exact propext (by rw [WP, hLG₀]; exact (hmem p).symm)
  · -- the leftmost embeddings
    obtain ⟨f₀, hf₀, hag₀⟩ := hF.2 s₀ hs₀.1
    have hfix : pl.map f₀ = pl := by
      conv_rhs => rw [← map_id pl]
      refine map_congr_left fun p hp => ?_
      have hpP := (hmem p).mp hp
      obtain ⟨s, hs, hb⟩ := hK1 p hpP
      rw [firstDl_unique hwf hs hs₀] at hb
      exact (((hag₀ p p hb).mp (hK2 p hpP)).2).symm
    have hLG₀ : LG s₀ X = pl := by rw [hLGs s₀ hs₀.1 f₀ hf₀, hfix]
    funext p q
    refine propext ⟨fun hpq => ?_, fun ⟨s, hq, hz⟩ => ?_⟩
    · obtain ⟨-, -, s, hq⟩ := hF.1 p q hpq
      obtain ⟨f, hf, hag⟩ := hF.2 s hq.1
      refine ⟨s, hq, ?_⟩
      rw [hLG₀, hLGs s hq.1 f hf, mem_zip_map]
      exact ⟨(hmem p).mpr ((hag p q hq).mp hpq).1, ((hag p q hq).mp hpq).2⟩
    · obtain ⟨f, hf, hag⟩ := hF.2 s hq.1
      rw [hLG₀, hLGs s hq.1 f hf, mem_zip_map] at hz
      exact (hag p q hq).mpr ⟨(hmem p).mp hz.1, hz.2⟩
  · -- the rightmost embeddings
    obtain ⟨f₀, hf₀, hag₀⟩ := hF.2 s₀ hs₀.1
    have hfix : pl.map f₀ = pl := by
      conv_rhs => rw [← map_id pl]
      refine map_congr_left fun p hp => ?_
      have hpP := (hmem p).mp hp
      obtain ⟨s, hs, hb⟩ := hK1 p hpP
      rw [firstDl_unique hwf hs hs₀] at hb
      exact (((hag₀ p p hb).mp (hK2 p hpP)).2).symm
    have hLG₀ : LG s₀ X = pl := by rw [hLGs s₀ hs₀.1 f₀ hf₀, hfix]
    funext p q
    refine propext ⟨fun hpq => ?_, fun ⟨s, hq, hz⟩ => ?_⟩
    · obtain ⟨-, -, s, hq⟩ := hG.1 p q hpq
      obtain ⟨g, hg, hag⟩ := hG.2 s hq.1
      refine ⟨s, hq, ?_⟩
      rw [hLG₀, hRGs s hq.1 g hg, mem_zip_map]
      exact ⟨(hmem p).mpr ((hag p q hq).mp hpq).1, ((hag p q hq).mp hpq).2⟩
    · obtain ⟨g, hg, hag⟩ := hG.2 s hq.1
      rw [hLG₀, hRGs s hq.1 g hg, mem_zip_map] at hz
      exact (hag p q hq).mpr ⟨(hmem p).mp hz.1, hz.2⟩

/-! ### From a maximal common subsequence to a witness -/

/-- **The canonical witness of a maximal common subsequence is a witness**, and
it spells the subsequence. -/
theorem mcs_imp [Finite A] {s₀ : A} (hs₀ : FirstDlR Spec.Le Spec.Delim s₀) {X : List Bool}
    (hX : Spec.IsMCSOf A X) :
    KSem (WP s₀ X) (WF s₀ X) (WG s₀ X) ∧ (sortedL (WP s₀ X)).map ltrS = X := by
  obtain ⟨hcom, hins⟩ := (isMCSOf_iff X).mp hX
  have hlt := slo hwf
  have hLGx : ∀ s : A, Spec.Delim s → IsLG Spec.Lt (Spec.InBlock s) ltrS (LG s X) X := by
    intro s hs
    obtain ⟨hs', hemb⟩ := (subseqOf_iff_emb X s).mp (hcom s hs)
    obtain ⟨fs, hfs⟩ := exists_isLG hlt X hs' hemb
    rw [LG_spec hwf hfs]; exact hfs
  have hRGx : ∀ s : A, Spec.Delim s →
      IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS (RG s X).reverse X.reverse := by
    intro s hs
    obtain ⟨hs', hp, hb, hm⟩ := (subseqOf_iff_emb X s).mp (hcom s hs)
    obtain ⟨gr, hgr⟩ := exists_isLG hlt.flip X.reverse hs'.reverse
      ⟨pairwise_reverse.mpr hp, fun q hq => hb q (mem_reverse.mp hq), by rw [map_reverse, hm]⟩
    rw [RG_spec hwf hgr, List.reverse_reverse]; exact hgr
  set pl := LG s₀ X with hpl_def
  have hpl0 := hLGx s₀ hs₀.1
  have hplE := hpl0.isEmb hlt
  have hplX : pl.map ltrS = X := hpl0.1
  have hpl : pl.Pairwise Spec.Lt := hplE.1
  have hmem : ∀ x, x ∈ pl ↔ WP s₀ X x := fun x => Iff.rfl
  have hnd := nodup_of_pairwise hlt hpl
  have hsorted : sortedL (WP s₀ X) = pl :=
    sorted_unique hlt (sortedL_spec hwf _).1 hpl (fun x => (sortedL_spec hwf _).2 x)
  refine ⟨?_, by rw [hsorted, hplX]⟩
  -- the embeddings, as functions on `pl`
  let f : A → A → A := fun s p => (LG s X).getD (pl.idxOf p) p
  let g : A → A → A := fun s p => (RG s X).getD (pl.idxOf p) p
  have hlenX : pl.length = X.length := by rw [← hplX, length_map]
  have hlenX' : (LG s₀ X).length = X.length := hlenX
  have hmapf : ∀ s : A, Spec.Delim s → pl.map (f s) = LG s X := fun s hs => map_getD_idxOf hnd (by
    have := congrArg List.length (hLGx s hs).1
    rw [length_map] at this; omega)
  have hmapg : ∀ s : A, Spec.Delim s → pl.map (g s) = RG s X := fun s hs => map_getD_idxOf hnd (by
    have := congrArg List.length (hRGx s hs).1
    rw [length_map, length_reverse, length_reverse] at this; omega)
  have hletf : ∀ s : A, Spec.Delim s → ∀ p ∈ pl, ltrS (f s p) = ltrS p := by
    intro s hs
    have := (hLGx s hs).1
    rw [← hmapf s hs, List.map_map, ← hplX] at this
    exact map_inj_left.mp this
  have hletg : ∀ s : A, Spec.Delim s → ∀ p ∈ pl, ltrS (g s p) = ltrS p := by
    intro s hs
    have := (hRGx s hs).1
    rw [map_reverse, ← hmapg s hs, List.map_map, ← hplX] at this
    exact map_inj_left.mp (List.reverse_inj.mp this)
  have hLGf : ∀ s : A, Spec.Delim s →
      IsLG Spec.Lt (Spec.InBlock s) ltrS (pl.map (f s)) (pl.map ltrS) := fun s hs => by
    rw [hmapf s hs, hplX]; exact hLGx s hs
  have hRGf : ∀ s : A, Spec.Delim s →
      IsLG (flip Spec.Lt) (Spec.InBlock s) ltrS (pl.reverse.map (g s)) (pl.reverse.map ltrS) :=
    fun s hs => by
      rw [map_reverse, map_reverse, hmapg s hs, hplX]; exact hRGx s hs
  have hagF : ∀ s : A, Spec.Delim s → ∀ p q, Spec.InBlock s q →
      (WF s₀ X p q ↔ WP s₀ X p ∧ q = f s p) := by
    intro s hs p q hq
    constructor
    · rintro ⟨s', hq', hz⟩
      obtain rfl := block_unique hwf hq' hq
      rw [← hmapf s' hs, mem_zip_map] at hz; exact hz
    · rintro ⟨hp, rfl⟩
      exact ⟨s, hq, by rw [← hmapf s hs, mem_zip_map]; exact ⟨hp, rfl⟩⟩
  have hagG : ∀ s : A, Spec.Delim s → ∀ p q, Spec.InBlock s q →
      (WG s₀ X p q ↔ WP s₀ X p ∧ q = g s p) := by
    intro s hs p q hq
    constructor
    · rintro ⟨s', hq', hz⟩
      obtain rfl := block_unique hwf hq' hq
      rw [← hmapg s' hs, mem_zip_map] at hz; exact hz
    · rintro ⟨hp, rfl⟩
      exact ⟨s, hq, by rw [← hmapg s hs, mem_zip_map]; exact ⟨hp, rfl⟩⟩
  have hF0 : ∀ p q, WF s₀ X p q → WP s₀ X p ∧ ltrS q = ltrS p ∧ ∃ s, Spec.InBlock s q := by
    rintro p q ⟨s, hq, hz⟩
    rw [← hmapf s hq.1, mem_zip_map] at hz
    exact ⟨hz.1, by rw [hz.2]; exact hletf s hq.1 p hz.1, s, hq⟩
  have hG0 : ∀ p q, WG s₀ X p q → WP s₀ X p ∧ ltrS q = ltrS p ∧ ∃ s, Spec.InBlock s q := by
    rintro p q ⟨s, hq, hz⟩
    rw [← hmapg s hq.1, mem_zip_map] at hz
    exact ⟨hz.1, by rw [hz.2]; exact hletg s hq.1 p hz.1, s, hq⟩
  have hIB : ∀ s q : A, Spec.InBlock s q → Spec.Delim s := fun _ _ h => h.1
  have hGF : GreedyF Spec.Le Spec.Delim Spec.One true (WP s₀ X) (WF s₀ X) := by
    rw [greedyF_iff, ltO_true]
    exact (greedyRel_iff hlt hpl hmem hIB).mpr ⟨hF0, fun s hs => ⟨f s, hLGf s hs, hagF s hs⟩⟩
  have hGG : GreedyF Spec.Le Spec.Delim Spec.One false (WP s₀ X) (WG s₀ X) := by
    rw [greedyF_iff, ltO_false]
    exact (greedyRel_iff hlt.flip (pairwise_reverse.mpr hpl)
      (fun x => mem_reverse.trans (hmem x)) hIB).mpr
      ⟨hG0, fun s hs => ⟨g s, hRGf s hs, hagG s hs⟩⟩
  have hK1 : ∀ p, WP s₀ X p → ∃ s, FirstDlR Spec.Le Spec.Delim s ∧ IBR Spec.Le Spec.Delim s p :=
    fun p hp => ⟨s₀, hs₀, hplE.2.1 p hp⟩
  have hK2 : ∀ p, WP s₀ X p → WF s₀ X p p := by
    intro p hp
    refine ⟨s₀, hplE.2.1 p hp, ?_⟩
    have : pl.zip pl = pl.zip (pl.map id) := by rw [List.map_id]
    rw [← hpl_def, this, mem_zip_map]
    exact ⟨hp, rfl⟩
  have hMax : ∀ c, MaxC Spec.Le Spec.Delim Spec.One c (WP s₀ X) (WF s₀ X) (WG s₀ X) := by
    intro c
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := getElem_of_mem hp
      obtain ⟨s, hs, hno⟩ := hins i (by omega) c
      refine ⟨s, hs, fun r hr hlet q hq hGq hrq => ?_⟩
      have hqg := ((hagG s hs _ _ hq).mp hGq).2
      by_contra hne
      apply hno
      rw [← hplX]
      refine (subseqOf_iff_emb _ s).mpr ((ins_iff hlt (hLGf s hs) (hRGf s hs) i hi.le c).mpr
        ⟨r, hr, (letterR_iff c r).mp hlet, fun h0 => ?_, fun _ => by rw [← hqg]; exact hrq⟩)
      by_contra hnlt
      have hb : Spec.InBlock s (f s pl[i - 1]) := by
        have := ((hLGf s hs).2 (i - 1) (by simp; omega)).1
        simpa using this
      exact hne ⟨pl[i - 1], f s pl[i - 1], predR_getElem hlt hpl hmem i hi h0, hb,
        (hagF s hs _ _ hb).mpr ⟨getElem_mem _, rfl⟩, hnlt⟩
    · obtain ⟨s, hs, hno⟩ := hins pl.length (by omega) c
      refine ⟨s, hs, fun r hr hlet => ?_⟩
      by_contra hne
      apply hno
      rw [← hplX]
      refine (subseqOf_iff_emb _ s).mpr ((ins_iff hlt (hLGf s hs) (hRGf s hs) pl.length le_rfl
        c).mpr ⟨r, hr, (letterR_iff c r).mp hlet, fun h0 => ?_, fun h => absurd h (lt_irrefl _)⟩)
      by_contra hnlt
      have hb : Spec.InBlock s (f s pl[pl.length - 1]) := by
        have := ((hLGf s hs).2 (pl.length - 1) (by simp; omega)).1
        simpa using this
      exact hne ⟨pl[pl.length - 1], f s pl[pl.length - 1], lastR_getElem hlt hpl hmem h0, hb,
        (hagF s hs _ _ hb).mpr ⟨getElem_mem _, rfl⟩, hnlt⟩
  exact ⟨hK1, hK2, hGF, hGG, hMax false, hMax true⟩

end Spec

end MCSProof
