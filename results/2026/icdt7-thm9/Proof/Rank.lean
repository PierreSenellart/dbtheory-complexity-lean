import Proof.Out

/-!
# Ranks and binary values in the output structure
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Rank

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

omit [Language.binWeights.Structure A] in
theorem isBot_eq {a b : A} (ha : IsBot a) (hb : IsBot b) : a = b :=
  le_antisymm (ha b) (hb a)

/-- The rank of an output position. -/
noncomputable def rk (x : interp.MapRel A) : ℕ := bitRank Spec.PSLe Spec.PSPosn x

/-- The positions strictly below an output point. -/
def below (x : interp.MapRel A) : Set (interp.MapRel A) :=
  {q | Spec.PSPosn q ∧ Spec.PSLe q x ∧ q ≠ x}

theorem rk_eq (x : interp.MapRel A) : rk x = (below x).ncard := rfl

variable {a₀ : A} (h₀ : IsBot a₀)

/-- The unit position. -/
def uPt : interp.MapRel A := mk .u a₀ h₀

@[simp] theorem tag_uPt : tag (uPt h₀) = .u := rfl
@[simp] theorem pt_uPt : pt (uPt h₀) = a₀ := rfl

open Classical in
/-- The high positions: copies of the input positions. -/
noncomputable def hiOf (a : A) : interp.MapRel A :=
  if h : BWPosn a then mk .hi a h else uPt h₀

theorem hiOf_pos {a : A} (h : BWPosn a) : hiOf h₀ a = mk .hi a h := by
  classical
  simp [hiOf, h]

theorem hiOf_injOn : Set.InjOn (hiOf h₀) {a | BWPosn a} := by
  intro a ha b hb h
  rw [hiOf_pos h₀ ha, hiOf_pos h₀ hb] at h
  exact (mk_inj.mp h).2

/-- The minimum of a block of extra positions. -/
def ePt (t : Tg) (ht : ∀ a : A, DomP t a) : interp.MapRel A := mk t a₀ (ht a₀)

omit h₀ in
@[simp] theorem tag_ePt (t : Tg) (ht : ∀ a : A, DomP t a) : tag (ePt (a₀ := a₀) t ht) = t := rfl
omit h₀ in
@[simp] theorem pt_ePt (t : Tg) (ht : ∀ a : A, DomP t a) : pt (ePt (a₀ := a₀) t ht) = a₀ := rfl

theorem eq_uPt_of_tag {x : interp.MapRel A} (hx : tag x = .u) : x = uPt h₀ := by
  refine out_ext_iff.mpr ⟨hx, ?_⟩
  have := dom_pt x
  rw [hx] at this
  exact isBot_eq this h₀

theorem tag_cases (t : Tg) : t.IsCol ∨ t = .u ∨ t = .hi ∨ t = .e1 ∨ t = .e2 ∨ t = .e3 ∨
    t = .e4 := by
  cases t <;> simp [Tg.IsCol, Tg.idx]

theorem rk_uPt [Finite A] : rk (uPt h₀) = 0 := by
  rw [rk_eq, Set.ncard_eq_zero (Set.toFinite _)]
  ext q
  simp only [below, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq hle hne
  rw [posn_iff] at hq
  rw [le_iff] at hle
  simp only [tag_uPt, LeP] at hle
  rcases hle with h | ⟨h, -⟩
  · exact hq (by simp only [Tg.IsCol, Tg.idx] at h ⊢; omega)
  · exact hne (eq_uPt_of_tag h₀ h)

variable [Finite A]

theorem rk_hiOf {a : A} (ha : BWPosn a) :
    rk (hiOf h₀ a) = bitRank BWLe BWPosn a + 1 := by
  have hset : below (hiOf h₀ a) =
      insert (uPt h₀) (hiOf h₀ '' {q | BWPosn q ∧ BWLe q a ∧ q ≠ a}) := by
    ext q
    simp only [below, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    rw [hiOf_pos h₀ ha, posn_iff, le_iff]
    simp only [tag_mk, pt_mk]
    constructor
    · rintro ⟨hq, hle, hne⟩
      rcases tag_cases (tag q) with h | h | h | h | h | h | h
      · exact absurd h hq
      · exact Or.inl (eq_uPt_of_tag h₀ h)
      · right
        have hd := dom_pt q
        rw [h] at hd
        refine ⟨pt q, ⟨hd, ?_, ?_⟩, ?_⟩
        · rcases hle with h' | ⟨-, h'⟩
          · rw [h] at h'; exact absurd h' (lt_irrefl _)
          · rwa [if_pos h] at h'
        · intro he; exact hne (out_ext_iff.mpr ⟨h, he⟩)
        · rw [hiOf_pos h₀ hd]; exact out_ext_iff.mpr ⟨h.symm, rfl⟩
      all_goals
        rcases hle with h' | ⟨h', -⟩ <;> simp [h, Tg.idx] at h'
    · rintro (rfl | ⟨b, ⟨hb, hle, hne⟩, rfl⟩)
      · refine ⟨by simp [Tg.IsCol, Tg.idx], Or.inl (by simp [Tg.idx]), ?_⟩
        intro h; have := congrArg tag h; simp at this
      · rw [hiOf_pos h₀ hb]
        simp only [tag_mk, pt_mk]
        refine ⟨by simp [Tg.IsCol, Tg.idx], Or.inr ⟨rfl, by simpa using hle⟩, ?_⟩
        intro h; exact hne (mk_inj.mp h).2
  have hnot : uPt h₀ ∉ hiOf h₀ '' {q | BWPosn q ∧ BWLe q a ∧ q ≠ a} := by
    rintro ⟨b, ⟨hb, -⟩, h⟩
    rw [hiOf_pos h₀ hb] at h
    have := congrArg tag h
    exact absurd this (by simp)
  have hinj : Set.InjOn (hiOf h₀) {q | BWPosn q ∧ BWLe q a ∧ q ≠ a} :=
    Set.InjOn.mono (fun q hq => (show BWPosn q ∧ BWLe q a ∧ q ≠ a from hq).1) (hiOf_injOn h₀)
  rw [rk_eq, hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hinj.ncard_image]
  rfl

include h₀ in
theorem rk_step (t t' : Tg) (ht : ∀ a : A, DomP t a) (ht' : ∀ a : A, DomP t' a)
    (htc : ¬ t.IsCol) (htn : t ≠ .hi) (hlt : t.idx < t'.idx) :
    rk (ePt (a₀ := a₀) t ht) + Nat.card A ≤ rk (ePt (a₀ := a₀) t' ht') := by
  have hinj : Function.Injective fun a : A => mk t a (ht a) :=
    fun a b h => (mk_inj.mp h).2
  have hdisj : Disjoint (below (ePt (a₀ := a₀) t ht)) (Set.range fun a : A => mk t a (ht a)) := by
    rw [Set.disjoint_left]
    rintro q ⟨-, hle, hne⟩ ⟨a, rfl⟩
    rw [le_iff] at hle
    simp only [tag_ePt, pt_ePt, tag_mk, pt_mk, LeP] at hle
    rcases hle with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · have hb : a₀ ≤ a := h₀ a
      have : a = a₀ := by
        simp only [htn, if_false] at h; exact le_antisymm h hb
      exact hne (out_ext_iff.mpr ⟨rfl, this⟩)
  have hsub : below (ePt (a₀ := a₀) t ht) ∪ (Set.range fun a : A => mk t a (ht a)) ⊆
      below (ePt (a₀ := a₀) t' ht') := by
    rintro q (⟨hq, hle, -⟩ | ⟨a, rfl⟩)
    · rw [le_iff] at hle
      simp only [tag_ePt, pt_ePt, LeP] at hle
      have hlt' : (tag q).idx < t'.idx := by
        rcases hle with h | ⟨h, -⟩
        · omega
        · rw [h]; exact hlt
      refine ⟨hq, ?_, ?_⟩
      · rw [le_iff]; exact Or.inl hlt'
      · intro h; rw [h] at hlt'; simp at hlt'
    · refine ⟨by rw [posn_iff]; exact htc, ?_, ?_⟩
      · rw [le_iff]; exact Or.inl hlt
      · intro h; have := congrArg tag h; simp only [tag_mk, tag_ePt] at this
        rw [this] at hlt; exact lt_irrefl _ hlt
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hinj] at this
  rw [rk_eq, rk_eq]
  exact this

end Rank

end ThmNine
