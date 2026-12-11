import Proof.Basic

/-!
# Membership in NP: the certificate, semantically

On a presented structure ordered as `Fin n`, the certificate consists of the chosen nodes
`Y` (in the source tree) and `Y'` (in the target tree), the match `M` (a pattern node is
related to the nodes of its image), the equality `E` of subtrees, the relation `SI` of
siblings with the same index, the path `C` from the roots to `Y`, `Y'`, and the relation
`W` aligning the images of two occurrences of an interval variable. `KS` lists the
first-order conditions on them.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

/-! ### Sorted lists -/

section Sorted

variable {α : Type} [LinearOrder α]

theorem idxOf_lt_iff {l : List α} (hl : l.Pairwise (· < ·)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    a < b ↔ l.idxOf a < l.idxOf b := by
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  have ga : l[l.idxOf a] = a := List.getElem_idxOf hia
  have gb : l[l.idxOf b] = b := List.getElem_idxOf hib
  have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun i j hi hj h => List.pairwise_iff_getElem.mp hl i j hi hj h
  constructor
  · intro h
    rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h' | h' | h'
    · exact h'
    · have : a = b := by rw [← ga, ← gb]; simp only [h']
      exact absurd h (this ▸ lt_irrefl _)
    · have := key _ _ hib hia h'
      rw [ga, gb] at this
      exact absurd h (not_lt.mpr this.le)
  · intro h
    have := key _ _ hia hib h
    rwa [ga, gb] at this

theorem first_iff {l : List α} (hl : l.Pairwise (· < ·)) {a : α} (ha : a ∈ l) :
    (∀ d ∈ l, ¬ d < a) ↔ l.idxOf a = 0 := by
  constructor
  · intro h
    by_contra hne
    have h0 : 0 < l.length := List.length_pos_of_mem ha
    have hm : l[0] ∈ l := List.getElem_mem h0
    apply h _ hm
    rw [idxOf_lt_iff hl hm ha, List.Nodup.idxOf_getElem hl.nodup]
    omega
  · intro h d hd hlt
    rw [idxOf_lt_iff hl hd ha, h] at hlt
    omega

theorem pred_iff {l : List α} (hl : l.Pairwise (· < ·)) {a a' : α} (ha : a ∈ l) (ha' : a' ∈ l) :
    (a' < a ∧ ∀ e ∈ l, ¬ (a' < e ∧ e < a)) ↔ l.idxOf a' + 1 = l.idxOf a := by
  have hia := List.idxOf_lt_length_of_mem ha
  constructor
  · rintro ⟨h1, h2⟩
    rw [idxOf_lt_iff hl ha' ha] at h1
    by_contra hne
    have hk : l.idxOf a' + 1 < l.length := by omega
    have hm : l[l.idxOf a' + 1] ∈ l := List.getElem_mem hk
    apply h2 _ hm
    rw [idxOf_lt_iff hl ha' hm, idxOf_lt_iff hl hm ha, List.Nodup.idxOf_getElem hl.nodup]
    omega
  · intro h
    refine ⟨(idxOf_lt_iff hl ha' ha).mpr (by omega), fun e he ⟨h1, h2⟩ => ?_⟩
    rw [idxOf_lt_iff hl ha' he] at h1
    rw [idxOf_lt_iff hl he ha] at h2
    omega

/-- Two sorted lists related by a relation that preserves "being first" and immediate
predecessors relate elements of the same index. -/
theorem aligned_idx {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (R : α → α → Prop) (hR : ∀ a b, R a b → a ∈ l₁ ∧ b ∈ l₂)
    (hF : ∀ a b, R a b → ((∀ d ∈ l₁, ¬ d < a) ↔ (∀ d ∈ l₂, ¬ d < b)))
    (hP : ∀ a b, R a b → (∃ d ∈ l₁, d < a) → ∃ a' b', (a' ∈ l₁ ∧ a' < a ∧
      ∀ e ∈ l₁, ¬ (a' < e ∧ e < a)) ∧ (b' ∈ l₂ ∧ b' < b ∧ ∀ e ∈ l₂, ¬ (b' < e ∧ e < b)) ∧ R a' b') :
    ∀ a b, R a b → l₁.idxOf a = l₂.idxOf b := by
  suffices h : ∀ k a b, R a b → l₁.idxOf a = k → l₂.idxOf b = k from
    fun a b hab => (h _ a b hab rfl).symm
  intro k
  induction k with
  | zero =>
    intro a b hab hk
    obtain ⟨ha, hb⟩ := hR a b hab
    exact (first_iff h₂ hb).mp ((hF a b hab).mp ((first_iff h₁ ha).mpr hk))
  | succ k ih =>
    intro a b hab hk
    obtain ⟨ha, hb⟩ := hR a b hab
    have hnf : ∃ d ∈ l₁, d < a := by
      by_contra hc
      push Not at hc
      rw [(first_iff h₁ ha).mp (fun d hd => not_lt.mpr (hc d hd))] at hk
      omega
    obtain ⟨a', b', ⟨ha', h1, h2⟩, ⟨hb', h3, h4⟩, hr⟩ := hP a b hab hnf
    have e1 := (pred_iff h₁ ha ha').mp ⟨h1, h2⟩
    have e2 := (pred_iff h₂ hb hb').mp ⟨h3, h4⟩
    have := ih a' b' hr (by omega)
    omega

theorem aligned_forall₂ {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (R Q : α → α → Prop) (hidx : ∀ a b, R a b → a ∈ l₁ ∧ b ∈ l₂ ∧ l₁.idxOf a = l₂.idxOf b)
    (hT₁ : ∀ a ∈ l₁, ∃ b, R a b ∧ Q a b) (hT₂ : ∀ b ∈ l₂, ∃ a, R a b) :
    List.Forall₂ Q l₁ l₂ := by
  have hlen : l₁.length = l₂.length := by
    apply le_antisymm
    · by_contra hc
      push Not at hc
      have hm : l₁[l₂.length] ∈ l₁ := List.getElem_mem hc
      obtain ⟨b, hr, -⟩ := hT₁ _ hm
      obtain ⟨-, hb, he⟩ := hidx _ _ hr
      rw [List.Nodup.idxOf_getElem h₁.nodup] at he
      have := List.idxOf_lt_length_of_mem hb
      omega
    · by_contra hc
      push Not at hc
      have hm : l₂[l₁.length] ∈ l₂ := List.getElem_mem hc
      obtain ⟨a, hr⟩ := hT₂ _ hm
      obtain ⟨ha, -, he⟩ := hidx _ _ hr
      rw [List.Nodup.idxOf_getElem h₂.nodup] at he
      have := List.idxOf_lt_length_of_mem ha
      omega
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun i hi₁ hi₂ => ?_⟩
  simp only [List.get_eq_getElem]
  obtain ⟨b, hr, hq⟩ := hT₁ _ (List.getElem_mem hi₁)
  obtain ⟨-, hb, he⟩ := hidx _ _ hr
  rw [List.Nodup.idxOf_getElem h₁.nodup] at he
  have : l₂[i] = b := by
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    simp only [← he] at this
    exact this
  rw [this]; exact hq

theorem filter_split {l : List α} (hl : l.Pairwise (· < ·)) (P : α → Bool)
    (h : ∀ c ∈ l, ∀ d ∈ l, P c = true → P d = false → c < d) :
    l = l.filter P ++ l.filter (fun x => !P x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have ih' := ih hl.2 (fun c hc d hd => h c (by simp [hc]) d (by simp [hd]))
    by_cases hp : P a = true
    · simp only [List.filter_cons, hp, if_true, Bool.not_true, Bool.false_eq_true, if_false,
        List.cons_append]
      exact congrArg _ ih'
    · have hnil : l.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc hpc
        have h1 := h c (by simp [hc]) a (by simp) hpc (by simpa using hp)
        exact absurd (hl.1 c hc) (not_lt.mpr h1.le)
      simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, hnil, List.nil_append]
      simp only [Bool.not_false, if_true]
      rw [List.filter_eq_self.mpr]
      intro c hc
      have : P c = false := by
        by_contra hc'
        have : c ∈ l.filter P := List.mem_filter.mpr ⟨hc, by simpa using hc'⟩
        rw [hnil] at this
        simp at this
      simp [this]

end Sorted

/-! ### The certificate conditions -/

section KS

variable (S : FinPresentation L)

/-- Sorts and label kinds as propositions. -/
abbrev Bd (x : Fin S.card) : Prop := R1 S tpBody x = true
abbrev Hd (x : Fin S.card) : Prop := R1 S tpHead x = true
abbrev Sr (x : Fin S.card) : Prop := R1 S tpSrc x = true
abbrev Tg (x : Fin S.card) : Prop := R1 S tpTgt x = true
abbrev Ps (x : Fin S.card) : Prop := R1 S tpPos x = true
abbrev kS (x : Fin S.card) : Prop := R1 S tpSym x = true
abbrev kN (x : Fin S.card) : Prop := R1 S tpNvar x = true
abbrev kT (x : Fin S.card) : Prop := R1 S tpTvar x = true
abbrev kI (x : Fin S.card) : Prop := R1 S tpIvar x = true
abbrev Bit (x p : Fin S.card) : Prop := R2 S tpBit x p = true

/-- Two nodes carry the same number. -/
def NumEq (x y : Fin S.card) : Prop := ∀ p, Ps S p → (Bit S x p ↔ Bit S y p)

/-- The conditions on the certificate. -/
structure KS (Y Y' : Fin S.card → Prop) (M E SI C : Fin S.card → Fin S.card → Prop)
    (W : Fin S.card → Fin S.card → Fin S.card → Fin S.card → Prop) : Prop where
  yex : ∃ y, Y y
  ysrc : ∀ y, Y y → Sr S y
  yuniq : ∀ y y', Y y → Y y' → y = y'
  yex' : ∃ y, Y' y
  ytgt : ∀ y, Y' y → Tg S y
  yuniq' : ∀ y y', Y' y → Y' y' → y = y'
  mtyp : ∀ u x, M u x → (Bd S u ∧ Sr S x) ∨ (Hd S u ∧ Tg S x)
  mrootB : ∀ u x, Bd S u → (∀ z, ¬ Ch S z u) → (M u x ↔ Y x)
  mrootH : ∀ u x, Hd S u → (∀ z, ¬ Ch S z u) → (M u x ↔ Y' x)
  ivrootB : ∀ u y, Bd S u → (∀ z, ¬ Ch S z u) → kI S u → Y y → ∃ z, Ch S z y
  ivrootH : ∀ u y, Hd S u → (∀ z, ¬ Ch S z u) → kI S u → Y' y → ∃ z, Ch S z y
  mpar : ∀ u c, M u c → (∃ z, Ch S z u) → ∃ pu pc, Ch S pu u ∧ Ch S pc c ∧ M pu pc
  msing : ∀ u c c', M u c → M u c' → ¬ kI S u → c = c'
  mcover : ∀ u x c, M u x → (kS S u ∨ kN S u) → Ch S x c → ∃ u', Ch S u u' ∧ M u' c
  mne : ∀ u x u', M u x → (kS S u ∨ kN S u) → Ch S u u' → ¬ kI S u' → ∃ c, Ch S x c ∧ M u' c
  mmono : ∀ u₁ u₂ c₁ c₂, M u₁ c₁ → M u₂ c₂ → u₁ < u₂ → (∃ z, Ch S z u₁ ∧ Ch S z u₂) → c₁ < c₂
  msym : ∀ u x, M u x → kS S u → NumEq S u x
  leaves : ∀ u z, (kT S u ∨ kI S u) → ¬ Ch S u z
  cnv : ∀ u₁ u₂ x₁ x₂, kN S u₁ → kN S u₂ → NumEq S u₁ u₂ → M u₁ x₁ → M u₂ x₂ → NumEq S x₁ x₂
  ctv : ∀ u₁ u₂ x₁ x₂, kT S u₁ → kT S u₂ → NumEq S u₁ u₂ → M u₁ x₁ → M u₂ x₂ → E x₁ x₂
  civ₁ : ∀ u₁ u₂ c₁, kI S u₁ → kI S u₂ → NumEq S u₁ u₂ → M u₁ c₁ → ∃ c₂, W u₁ u₂ c₁ c₂
  civ₂ : ∀ u₁ u₂ c₂, kI S u₁ → kI S u₂ → NumEq S u₁ u₂ → M u₂ c₂ → ∃ c₁, W u₁ u₂ c₁ c₂
  wdef : ∀ u₁ u₂ c₁ c₂, W u₁ u₂ c₁ c₂ → M u₁ c₁ ∧ M u₂ c₂ ∧ E c₁ c₂ ∧
    ((∀ d, M u₁ d → ¬ d < c₁) ↔ (∀ d, M u₂ d → ¬ d < c₂)) ∧
    ((∃ d, M u₁ d ∧ d < c₁) → ∃ d₁ d₂,
      (M u₁ d₁ ∧ d₁ < c₁ ∧ ∀ e, M u₁ e → ¬ (d₁ < e ∧ e < c₁)) ∧
      (M u₂ d₂ ∧ d₂ < c₂ ∧ ∀ e, M u₂ e → ¬ (d₂ < e ∧ e < c₂)) ∧ W u₁ u₂ d₁ d₂)
  sidef : ∀ c c', SI c c' → (∃ p, Ch S p c) ∧ (∃ p, Ch S p c') ∧
    ((∀ p d, Ch S p c → Ch S p d → ¬ d < c) ↔ (∀ p d, Ch S p c' → Ch S p d → ¬ d < c')) ∧
    ((∃ p d, Ch S p c ∧ Ch S p d ∧ d < c) → ∃ d d',
      (∃ p, Ch S p c ∧ Ch S p d ∧ d < c ∧ ∀ e, Ch S p e → ¬ (d < e ∧ e < c)) ∧
      (∃ p, Ch S p c' ∧ Ch S p d' ∧ d' < c' ∧ ∀ e, Ch S p e → ¬ (d' < e ∧ e < c')) ∧ SI d d')
  edef : ∀ x z, E x z → NumEq S x z ∧ (∀ c, Ch S x c → ∃ c', Ch S z c' ∧ SI c c' ∧ E c c') ∧
    (∀ c', Ch S z c' → ∃ c, Ch S x c ∧ SI c c')
  croot : ∀ x x', Sr S x → (∀ z, ¬ Ch S z x) → Tg S x' → (∀ z, ¬ Ch S z x') → C x x'
  cY : ∀ x x', C x x' → Y x → Y' x'
  cstep : ∀ x x', C x x' → ¬ Y x → NumEq S x x' ∧ (∀ d, Ch S x d → ∃ d', Ch S x' d' ∧ SI d d') ∧
    (∀ d', Ch S x' d' → ∃ d, Ch S x d ∧ SI d d') ∧ ∃ c c', Ch S x c ∧ Ch S x' c' ∧ SI c c' ∧
      C c c' ∧ ∀ d d', Ch S x d → Ch S x' d' → SI d d' → d ≠ c → E d d'
  hvars : ∀ u, Hd S u → (kN S u ∨ kT S u ∨ kI S u) → ∃ u', Bd S u' ∧ (kN S u ↔ kN S u') ∧
    (kT S u ↔ kT S u') ∧ (kI S u ↔ kI S u') ∧ NumEq S u u'

end KS

/-! ### Common facts on well-formed presentations -/

section Common

variable {S : FinPresentation L} (hw : WF S)
include hw

theorem numEq_iff (x y : Fin S.card) : NumEq S x y ↔ numOf S x = numOf S y := by
  rw [numOf_eq_iff]
  unfold NumEq
  constructor
  · intro h p hp; exact Bool.eq_iff_iff.mpr (h p hp)
  · intro h p hp; exact Bool.eq_iff_iff.mp (h p hp)

theorem par_exists_of_not_root {s : Srt} {r : Fin S.card} (hr : IsRootOf S s r) (x : Fin S.card)
    (hx : srtOf S x = s) (hne : x ≠ r) : ∃ p, Ch S p x := by
  by_contra h
  push Not at h
  exact hne (hr.2.2 x hx h)

/-- Every node of sort `s` is below the root of sort `s`. -/
theorem desc_root {s : Srt} {r : Fin S.card} (hr : IsRootOf S s r) :
    ∀ x, srtOf S x = s → Desc S r x := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => a < b)
    Finite.to_wellFoundedLT with
  | _ x ih =>
    intro hx
    by_cases hxr : x = r
    · rw [hxr]
    · obtain ⟨p, hp⟩ := par_exists_of_not_root hw hr x hx hxr
      have hps : srtOf S p = s := (hw.ch_srt _ _ hp).1.trans hx
      exact Relation.ReflTransGen.tail (ih p (hw.ch_lt _ _ hp) hps) hp

theorem mem_subtrees {β : Type} (lab : Fin S.card → β) :
    ∀ (x : Fin S.card) (s : OTree β), s ∈ (tau S lab x).subtrees ↔ ∃ y, Desc S x y ∧ s = tau S lab y := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    intro s
    rw [tau_eq hw, OTree.subtrees]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (h | ⟨c, hc, hs⟩)
      · exact ⟨x, Relation.ReflTransGen.refl, by rw [h, tau_eq hw]⟩
      · obtain ⟨d, hdk, rfl⟩ := List.mem_map.mp hc
        have hd := (mem_kids S).mp hdk
        obtain ⟨y, hy, rfl⟩ := (ih d (hw.ch_lt _ _ hd) s).mp hs
        exact ⟨y, Relation.ReflTransGen.head hd hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨d, hd, hdy⟩
      · left; rw [tau_eq hw]
      · right
        refine ⟨tau S lab d, List.mem_map.mpr ⟨d, (mem_kids S).mpr hd, rfl⟩, ?_⟩
        exact (ih d (hw.ch_lt _ _ hd) _).mpr ⟨y, hdy, rfl⟩

theorem mem_labels {β : Type} (lab : Fin S.card → β) :
    ∀ (x : Fin S.card) (a : β), a ∈ (tau S lab x).labels ↔ ∃ y, Desc S x y ∧ a = lab y := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    intro a
    rw [tau_eq hw, OTree.labels]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (h | ⟨c, hc, hs⟩)
      · exact ⟨x, Relation.ReflTransGen.refl, h⟩
      · obtain ⟨d, hdk, rfl⟩ := List.mem_map.mp hc
        have hd := (mem_kids S).mp hdk
        obtain ⟨y, hy, rfl⟩ := (ih d (hw.ch_lt _ _ hd) a).mp hs
        exact ⟨y, Relation.ReflTransGen.head hd hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨d, hd, hdy⟩
      · left; rfl
      · right
        refine ⟨tau S lab d, List.mem_map.mpr ⟨d, (mem_kids S).mpr hd, rfl⟩, ?_⟩
        exact (ih d (hw.ch_lt _ _ hd) _).mpr ⟨y, hdy, rfl⟩

end Common

end PF
