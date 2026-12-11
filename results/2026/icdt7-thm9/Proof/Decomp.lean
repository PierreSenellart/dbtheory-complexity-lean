import Proof.Entries

/-!
# Sets of output columns, decomposed
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Decomp

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  {a₀ : A} (h₀ : IsBot a₀)

open Classical in
/-- The item columns. -/
noncomputable def itmOf (a : A) : interp.MapRel A :=
  if h : BWItem a then mk .itm a h else uPt h₀

theorem itmOf_pos {a : A} (h : BWItem a) : itmOf h₀ a = mk .itm a h := by
  classical
  simp [itmOf, h]

/-- The first padding columns. -/
def p1Of (a : A) : interp.MapRel A := mk .pad1 a trivial
/-- The second padding columns. -/
def p2Of (a : A) : interp.MapRel A := mk .pad2 a trivial

/-- The set of columns given by a set of items, two sets of padding columns, and whether the
target column is taken. -/
def gS (S Z1 Z2 : A → Prop) (b : Bool) (x : interp.MapRel A) : Prop :=
  match tag x with
  | .itm => S (pt x)
  | .pad1 => Z1 (pt x)
  | .pad2 => Z2 (pt x)
  | .tgt => b = true
  | _ => False

theorem gS_eq (S Z1 Z2 : A → Prop) (b : Bool) (hS : ∀ a, S a → BWItem a) :
    {x | gS S Z1 Z2 b x} = itmOf h₀ '' {a | S a} ∪ (p1Of '' {a | Z1 a} ∪
      (p2Of '' {a | Z2 a} ∪ {x | b = true ∧ x = tgtPt h₀})) := by
  ext x
  rw [← eta x]
  generalize tag x = t, pt x = a, dom_pt x = hd
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  cases t <;> simp only [gS, tag_mk, pt_mk]
  · constructor
    · intro h; exact Or.inl ⟨a, h, itmOf_pos h₀ hd⟩
    · rintro (⟨a', h', he⟩ | ⟨a', -, he⟩ | ⟨a', -, he⟩ | ⟨-, he⟩)
      · rw [itmOf_pos h₀ (hS a' h')] at he; rw [← (mk_inj.mp he).2]; exact h'
      all_goals simp [p1Of, p2Of, tgtPt, mk_inj] at he
  · constructor
    · intro h; exact Or.inr (Or.inl ⟨a, h, rfl⟩)
    · rintro (⟨a', h', he⟩ | ⟨a', h', he⟩ | ⟨a', -, he⟩ | ⟨-, he⟩)
      · rw [itmOf_pos h₀ (hS a' h')] at he; simp [mk_inj] at he
      · rw [← (mk_inj.mp he).2]; exact h'
      all_goals simp [p1Of, p2Of, tgtPt, mk_inj] at he
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨a, h, rfl⟩))
    · rintro (⟨a', h', he⟩ | ⟨a', -, he⟩ | ⟨a', h', he⟩ | ⟨-, he⟩)
      · rw [itmOf_pos h₀ (hS a' h')] at he; simp [mk_inj] at he
      · simp [p1Of, mk_inj] at he
      · rw [← (mk_inj.mp he).2]; exact h'
      · simp [tgtPt, mk_inj] at he
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, mk_inj.mpr ⟨rfl, isBot_eq hd h₀⟩⟩))
    · rintro (⟨a', h', he⟩ | ⟨a', -, he⟩ | ⟨a', -, he⟩ | ⟨hb, -⟩)
      · rw [itmOf_pos h₀ (hS a' h')] at he; simp [mk_inj] at he
      · simp [p1Of, mk_inj] at he
      · simp [p2Of, mk_inj] at he
      · exact hb
  all_goals
    refine iff_of_false (fun h => h) ?_
    rintro (⟨a', h', he⟩ | ⟨a', -, he⟩ | ⟨a', -, he⟩ | ⟨-, he⟩)
    · rw [itmOf_pos h₀ (hS a' h')] at he; simp [mk_inj] at he
    all_goals simp [p1Of, p2Of, tgtPt, mk_inj] at he

theorem finsum_gS (S Z1 Z2 : A → Prop) (b : Bool) (hS : ∀ a, S a → BWItem a)
    (f : interp.MapRel A → ℚ) :
    (∑ᶠ x ∈ {x | gS S Z1 Z2 b x}, f x) =
      (∑ᶠ a ∈ {a | S a}, f (itmOf h₀ a)) + ((∑ᶠ a ∈ {a | Z1 a}, f (p1Of a)) +
        ((∑ᶠ a ∈ {a | Z2 a}, f (p2Of a)) + if b then f (tgtPt h₀) else 0)) := by
  have tI : ∀ x ∈ itmOf h₀ '' {a | S a}, tag x = .itm := by
    rintro x ⟨a, ha, rfl⟩; rw [itmOf_pos h₀ (hS a ha)]; rfl
  have t1 : ∀ x ∈ p1Of '' {a | Z1 a}, tag x = .pad1 := by rintro x ⟨a, -, rfl⟩; rfl
  have t2 : ∀ x ∈ p2Of '' {a | Z2 a}, tag x = .pad2 := by rintro x ⟨a, -, rfl⟩; rfl
  have tT : ∀ x ∈ {x | b = true ∧ x = tgtPt h₀}, tag x = .tgt := by
    rintro x ⟨-, rfl⟩; rfl
  have d3 : Disjoint (p2Of '' {a | Z2 a}) {x | b = true ∧ x = tgtPt h₀} :=
    Set.disjoint_left.mpr fun x h1 h2 => by have := (t2 x h1).symm.trans (tT x h2); simp at this
  have d2 : Disjoint (p1Of '' {a | Z1 a}) (p2Of '' {a | Z2 a} ∪ {x | b = true ∧ x = tgtPt h₀}) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h2 with h2 | h2
      · have := (t1 x h1).symm.trans (t2 x h2); simp at this
      · have := (t1 x h1).symm.trans (tT x h2); simp at this
  have d1 : Disjoint (itmOf h₀ '' {a | S a}) (p1Of '' {a | Z1 a} ∪
      (p2Of '' {a | Z2 a} ∪ {x | b = true ∧ x = tgtPt h₀})) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h2 with h2 | h2 | h2
      · have := (tI x h1).symm.trans (t1 x h2); simp at this
      · have := (tI x h1).symm.trans (t2 x h2); simp at this
      · have := (tI x h1).symm.trans (tT x h2); simp at this
  have injI : Set.InjOn (itmOf h₀) {a | S a} := by
    intro a ha a' ha' h
    rw [itmOf_pos h₀ (hS a ha), itmOf_pos h₀ (hS a' ha')] at h
    exact (mk_inj.mp h).2
  have inj1 : Set.InjOn (p1Of (A := A)) {a | Z1 a} := fun a _ a' _ h => (mk_inj.mp h).2
  have inj2 : Set.InjOn (p2Of (A := A)) {a | Z2 a} := fun a _ a' _ h => (mk_inj.mp h).2
  rw [gS_eq h₀ S Z1 Z2 b hS, finsum_mem_union d1 (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union d2 (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union d3 (Set.toFinite _) (Set.toFinite _),
    finsum_mem_image injI, finsum_mem_image inj1, finsum_mem_image inj2]
  cases b
  · simp
  · have : {x | true = true ∧ x = tgtPt h₀} = {tgtPt h₀} := by ext x; simp
    rw [this, finsum_mem_singleton]; rfl

end Decomp

end ThmNine
