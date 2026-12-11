import Proof.HBack

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

/-! ### Order on occurrences -/

theorem olt_irrefl (x : A) (n : Bool) : ¬ OLt x n x n := by
  rintro (h | ⟨-, rfl, h⟩)
  · exact lt_irrefl x h
  · simp at h

theorem olt_trans {x y z : A} {n m k : Bool} (h1 : OLt x n y m) (h2 : OLt y m z k) :
    OLt x n z k := by
  rcases h1 with h1 | ⟨rfl, rfl, rfl⟩ <;> rcases h2 with h2 | ⟨rfl, h, rfl⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · simp at h

theorem olt_total {x y : A} {n m : Bool} (h : ¬ (x = y ∧ n = m)) : OLt x n y m ∨ OLt y m x n := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact Or.inl (Or.inl hxy)
  · cases n <;> cases m <;> simp_all [OLt]
  · exact Or.inr (Or.inl hxy)

section Exist

variable [Finite A]

theorem ocNext_exists {c x : A} {n : Bool} (h : IsOcc c x n) : ∃ u, OcNext c x n u := by
  by_cases hg : ∃ p : A × Bool, IsOcc c p.1 p.2 ∧ OLt x n p.1 p.2
  · have : IsTrans (A × Bool) (fun p q => OLt p.1 p.2 q.1 q.2) := ⟨fun _ _ _ => olt_trans⟩
    have : Std.Irrefl (fun p q : A × Bool => OLt p.1 p.2 q.1 q.2) := ⟨fun p => olt_irrefl _ _⟩
    have wf : WellFounded (fun p q : A × Bool => OLt p.1 p.2 q.1 q.2) :=
      Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨⟨y, m⟩, ⟨hy, hxy⟩, hmin⟩ := wf.has_min {p | IsOcc c p.1 p.2 ∧ OLt x n p.1 p.2} hg
    exact ⟨.oc c y m, Or.inl ⟨y, m, rfl, h, hy, hxy, fun w k hw h1 h2 => hmin (w, k) ⟨hw, h1⟩ h2⟩⟩
  · exact ⟨.cl c, Or.inr ⟨rfl, h, fun x' n' h1 h2 => hg ⟨(x', n'), h1, h2⟩⟩⟩

theorem ocFirst_exists {c x : A} {n : Bool} (h : IsOcc c x n) : ∃ y m, OcFirst c y m := by
  have : IsTrans (A × Bool) (fun p q => OLt p.1 p.2 q.1 q.2) := ⟨fun _ _ _ => olt_trans⟩
  have : Std.Irrefl (fun p q : A × Bool => OLt p.1 p.2 q.1 q.2) := ⟨fun p => olt_irrefl _ _⟩
  have wf : WellFounded (fun p q : A × Bool => OLt p.1 p.2 q.1 q.2) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨⟨y, m⟩, hy, hmin⟩ := wf.has_min {p | IsOcc c p.1 p.2} ⟨(x, n), h⟩
  exact ⟨y, m, hy, fun x' n' h1 h2 => hmin (x', n') h1 h2⟩

theorem clNext_exists {c : A} (h : IsCl c) : ∃ u, ClNext c u := by
  by_cases hg : ∃ d : A, IsCl d ∧ c < d
  · obtain ⟨d, ⟨hd, hcd⟩, hmin⟩ := (wellFounded_lt (α := A)).has_min {d | IsCl d ∧ c < d} hg
    exact ⟨.cl d, Or.inl ⟨d, rfl, h, hd, hcd, fun w hw hcw => not_lt.mp (hmin w ⟨hw, hcw⟩)⟩⟩
  · exact ⟨.e, Or.inr ⟨rfl, h, fun d hd => not_lt.mp fun hlt => hg ⟨d, hd, hlt⟩⟩⟩

theorem qfirst_exists (hwf : QsatWf A) (h : ∃ x : A, IsQVar x) : ∃ x : A, QFirst x := by
  have : IsTrans A (fun a b => QPrec a b) := ⟨fun a b c => hwf.trans a b c⟩
  have : Std.Irrefl (fun a b : A => QPrec a b) := ⟨hwf.irrefl⟩
  have wf : WellFounded (fun a b : A => QPrec a b) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨x, hx, hmin⟩ := wf.has_min {x | IsQVar x} h
  exact ⟨x, hx, fun y hy hyx => hmin y hy hyx⟩

end Exist

/-! ### Uniqueness of the chain facts -/

theorem ocNext_unique {c x : A} {n : Bool} {u u' : Cst A} (h : OcNext c x n u)
    (h' : OcNext c x n u') : u = u' := by
  rcases h with ⟨y, m, rfl, hs⟩ | ⟨rfl, hmax⟩ <;> rcases h' with ⟨y', m', rfl, hs'⟩ | ⟨rfl, hmax'⟩
  · by_contra hne
    have hne' : ¬ (y = y' ∧ m = m') := by rintro ⟨rfl, rfl⟩; exact hne rfl
    rcases olt_total hne' with hlt | hlt
    · exact hs'.2.2.2 y m hs.2.1 hs.2.2.1 hlt
    · exact hs.2.2.2 y' m' hs'.2.1 hs'.2.2.1 hlt
  · exact absurd hs.2.2.1 (hmax'.2 y m hs.2.1)
  · exact absurd hs'.2.2.1 (hmax.2 y' m' hs'.2.1)
  · rfl

theorem ocFirst_unique {c x y : A} {n m : Bool} (h : OcFirst c x n) (h' : OcFirst c y m) :
    x = y ∧ n = m := by
  by_contra hne
  rcases olt_total hne with hlt | hlt
  · exact h'.2 x n h.1 hlt
  · exact h.2 y m h'.1 hlt

theorem clNext_unique {c : A} {u u' : Cst A} (h : ClNext c u) (h' : ClNext c u') : u = u' := by
  rcases h with ⟨d, rfl, hs⟩ | ⟨rfl, hmax⟩ <;> rcases h' with ⟨d', rfl, hs'⟩ | ⟨rfl, hmax'⟩
  · rw [le_antisymm (hs.2.2.2 d' hs'.2.1 hs'.2.2.1) (hs'.2.2.2 d hs.2.1 hs.2.2.1)]
  · exact absurd (hmax'.2 d hs.2.1) (not_le.mpr hs.2.2.1)
  · exact absurd (hmax.2 d' hs'.2.1) (not_le.mpr hs'.2.2.1)
  · rfl

theorem qfirst_unique (hwf : QsatWf A) {x y : A} (h : QFirst x) (h' : QFirst y) : x = y := by
  by_contra hne
  rcases hwf.total x y h.1 h'.1 hne with hh | hh
  · exact h'.2 x h.1 hh
  · exact h.2 y h'.1 hh

/-- A fact of the database is determined by its predicate and its first argument. -/
theorem hdb_key (hwf : QsatWf A) {g g' : GFact (Cst A)} (h : HDb g) (h' : HDb g')
    (hp : g.pred = g'.pred) (hk : g.args.head? = g'.args.head?) : g = g' := by
  cases h <;> cases h' <;> simp_all
  · exact qfirst_unique hwf (by assumption) (by assumption)
  · exact clStart_unique (by assumption) (by assumption)
  · exact qsucc_unique hwf (by assumption) (by assumption)
  · exact clStart_unique (by assumption) (by assumption)
  · exact clNext_unique (by assumption) (by assumption)
  · rename_i h1 h2; exact ocFirst_unique h1 h2
  · exact ocNext_unique (by assumption) (by assumption)

end Hard
