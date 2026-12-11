import Proof.WF

/-!
# Reading the interpreted structure: generic facts about sorted enumerations
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec

/-- Two lists sorted by an asymmetric relation, with the same members, are equal. -/
theorem sorted_eq {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a → False) :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise r → L₂.Pairwise r → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).mp (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := by
        have := (h a).mp (by simp)
        simp only [List.mem_cons] at this
        exact this.resolve_left hne
      have hb : b ∈ t₁ := by
        have := (h b).mpr (by simp)
        simp only [List.mem_cons] at this
        exact this.resolve_left (Ne.symm hne)
      exact hr _ _ (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    congr 1
    refine sorted_eq hr h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have := (h x).mp (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | h'
      · exact (hr _ _ (h₁.1 _ hx) (h₁.1 _ hx)).elim
      · exact h'
    · have := (h x).mpr (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | h'
      · exact (hr _ _ (h₂.1 _ hx) (h₂.1 _ hx)).elim
      · exact h'

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-- The strict order of the interpreted structure. -/
def Lt (x y : B A) : Prop := TRWLe x y ∧ x ≠ y

theorem relOf_iff {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → B A) :
    relOf (B A) R x = true ↔ RelMap R x := by
  simp [relOf]

section Enum

variable (hG : Global A) {l : List (B A)} (hl : Spec.Enumerates l)
include hG hl

theorem lt_asymm (a b : B A) (h : Lt a b) (h' : Lt b a) : False :=
  h.2 (wf_le_antisymm hG a b h.1 h'.1)

theorem lt_trans' {a b c : B A} (h : Lt a b) (h' : Lt b c) : Lt a c :=
  ⟨wf_le_trans hG a b c h.1 h'.1, fun e => by
    subst e; exact h.2 (wf_le_antisymm hG a b h.1 h'.1)⟩

theorem pairwise_lt : l.Pairwise Lt := by
  have h := hl.2.2.and hl.1
  exact h.imp fun ⟨h1, h2⟩ => ⟨h1, h2⟩

theorem mem_l (x : B A) : x ∈ l := hl.2.1 x

/-- Filtering the enumeration gives the sorted list of the selected elements. -/
theorem filter_eq (p : B A → Bool) {L : List (B A)} (hL : L.Pairwise Lt)
    (hmem : ∀ x, x ∈ L ↔ p x = true) : l.filter p = L := by
  refine sorted_eq (lt_asymm hG hl) ((pairwise_lt hG hl).filter p) hL fun x => ?_
  rw [List.mem_filter, hmem]
  exact ⟨fun h => h.2, fun h => ⟨mem_l hG hl x, h⟩⟩

theorem filter_nil (p : B A → Bool) (hp : ∀ x, p x = false) : l.filter p = [] :=
  filter_eq hG hl p List.Pairwise.nil fun x => by simp [hp x]

theorem filter_single (p : B A → Bool) (a : B A) (hp : ∀ x, p x = true ↔ x = a) :
    l.filter p = [a] :=
  filter_eq hG hl p (List.pairwise_singleton _ _) fun x => by simp [hp x]

theorem filter_pair (p : B A → Bool) (a b : B A) (hab : Lt a b)
    (hp : ∀ x, p x = true ↔ x = a ∨ x = b) : l.filter p = [a, b] :=
  filter_eq hG hl p (by simp [hab]) fun x => by simp [hp x]

/-- The length of a filter of the enumeration is a cardinality. -/
theorem length_filter [Fintype (B A)] (p : B A → Bool) :
    (l.filter p).length = (Finset.univ.filter fun x => p x = true).card := by
  rw [← List.toFinset_card_of_nodup (hl.1.filter p)]
  congr 1
  ext x
  simp [mem_l hG hl x]

/-- The number of elements after `n`. -/
noncomputable def cntAfter (l : List (B A)) (n : B A) : ℕ :=
  (l.filter fun m => decide (Lt n m)).length

theorem cntAfter_lt {n c : B A} (h : Lt n c) : cntAfter l c < cntAfter l n := by
  unfold cntAfter
  have hsub : (l.filter fun m => decide (Lt c m)).Sublist (l.filter fun m => decide (Lt n m)) :=
    List.monotone_filter_right l fun m hm => by
      simp only [decide_eq_true_eq] at hm ⊢
      exact lt_trans' hG hl h hm
  rcases Nat.lt_or_ge (l.filter fun m => decide (Lt c m)).length
    (l.filter fun m => decide (Lt n m)).length with h' | h'
  · exact h'
  · have heq := hsub.eq_of_length (le_antisymm hsub.length_le h')
    have : c ∈ l.filter fun m => decide (Lt n m) := by simp [mem_l hG hl c, h]
    rw [← heq] at this
    simp only [List.mem_filter, decide_eq_true_eq] at this
    exact (this.2.2 rfl).elim

theorem cntAfter_lt_length (n : B A) : cntAfter l n < l.length := by
  unfold cntAfter
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨n, mem_l hG hl n, by simp [Lt]⟩

/-- The index of an element in a strictly sorted list counts the elements below it. -/
theorem idxOf_eq_count {L : List (B A)} (hL : L.Pairwise Lt) {x : B A} (hx : x ∈ L) :
    L.idxOf x = (L.filter fun y => decide (Lt y x)).length := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hax : a = x
    · subst hax
      rw [List.idxOf_cons_self]
      rw [List.filter_cons_of_neg (by simp [Lt])]
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      intro y hy
      simpa using fun h => lt_asymm hG hl _ _ h (hL.1 y hy)
    · have hx' : x ∈ L := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hax)
      rw [List.idxOf_cons_ne _ (by simpa using hax)]
      rw [List.filter_cons_of_pos (by simpa using hL.1 x hx')]
      simp [ih hL.2 hx']

end Enum

end Red

end
