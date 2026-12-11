import Proof.Sys

/-!
# Restricting an abstract CQ to its occurring variables

A monomial of the system has variables in the big type `RK × A`; the concrete CQ only has the
variables that occur. `restrict S` is `S` over the subtype of occurring variables, and
`cntO D S` counts the assignments of the big type that satisfy `S` and are set to `♂` outside
the occurring variables (so that `cnt D (restrict S) = cntO D S`).
-/

namespace Proof

open Problem

variable {V : Type}

/-- `v` occurs in an atom of `S`. -/
def Occ (S : Set (AAtom V)) (v : V) : Prop := ∃ α ∈ S, ATerm.var v ∈ α.args

/-- `S` over the subtype of its occurring variables. -/
def restrict (S : Set (AAtom V)) : Set (AAtom {v // Occ S v}) :=
  {β | β.map Subtype.val ∈ S}

/-- The count of `S`, over all of `V`, the non-occurring variables being sent to `♂`. -/
noncomputable def cntO (D : Str) (S : Set (AAtom V)) : ℕ :=
  Nat.card {f : V → D.Dom // (∀ α ∈ S, α.HoldsF D f) ∧ ∀ v, ¬ Occ S v → f v = D.mars}

/-- Lifting a term of an atom of `S` to the occurring variables. -/
def liftTerm (S : Set (AAtom V)) (α : AAtom V) (hα : α ∈ S) :
    {t // t ∈ α.args} → ATerm {v // Occ S v}
  | ⟨.var v, ht⟩ => .var ⟨v, α, hα, ht⟩
  | ⟨.mars, _⟩ => .mars
  | ⟨.venus, _⟩ => .venus

/-- Lifting an atom of `S` to the occurring variables. -/
def liftAtom (S : Set (AAtom V)) (α : AAtom V) (hα : α ∈ S) : AAtom {v // Occ S v} :=
  ⟨α.rel, α.args.attach.map (liftTerm S α hα)⟩

theorem liftAtom_map (S : Set (AAtom V)) (α : AAtom V) (hα : α ∈ S) :
    (liftAtom S α hα).map Subtype.val = α := by
  obtain ⟨r, args⟩ := α
  simp only [liftAtom, AAtom.map, List.map_map, AAtom.mk.injEq, true_and]
  conv_rhs => rw [← List.attach_map_subtype_val args]
  refine List.map_congr_left fun ⟨t, ht⟩ _ => ?_
  cases t <;> rfl

theorem liftAtom_mem (S : Set (AAtom V)) (α : AAtom V) (hα : α ∈ S) :
    liftAtom S α hα ∈ restrict S := by
  change (liftAtom S α hα).map Subtype.val ∈ S
  rw [liftAtom_map]; exact hα

theorem occ_restrict (S : Set (AAtom V)) (w : {v // Occ S v}) :
    ∃ β ∈ restrict S, ATerm.var w ∈ β.args := by
  obtain ⟨v, α, hα, hv⟩ := w
  refine ⟨liftAtom S α hα, liftAtom_mem S α hα, ?_⟩
  simp only [liftAtom, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨_, hv, rfl⟩

/-- `cnt` of the restriction is `cntO`. -/
theorem cnt_restrict (D : Str) (S : Set (AAtom V)) : cnt D (restrict S) = cntO D S := by
  classical
  unfold cnt cntO
  have key : ∀ f : V → D.Dom, (∀ β ∈ restrict S, β.HoldsF D (f ∘ Subtype.val)) ↔
      ∀ α ∈ S, α.HoldsF D f := by
    intro f
    constructor
    · intro h α hα
      have := h _ (liftAtom_mem S α hα)
      rwa [← AAtom.holdsF_map, liftAtom_map] at this
    · intro h β hβ
      rw [← AAtom.holdsF_map]
      exact h _ hβ
  refine Nat.card_congr
    { toFun := fun f => ⟨fun v => if h : Occ S v then f.1 ⟨v, h⟩ else D.mars, ?_, ?_⟩
      invFun := fun g => ⟨g.1 ∘ Subtype.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine (key _).mp ?_
    have : ((fun v => if h : Occ S v then f.1 ⟨v, h⟩ else D.mars) ∘ Subtype.val) = f.1 := by
      funext w; simp [w.2]
    rw [this]; exact f.2
  · intro v hv; simp [hv]
  · exact (key _).mpr g.2.1
  · intro f; ext w; simp [w.2]
  · intro g
    ext v
    by_cases h : Occ S v
    · simp [h]
    · simp [h, g.2.2 v h]

/-- `cntO` through a semantic description of the atoms and of the occurring variables. -/
theorem cntO_eq (D : Str) (S : Set (AAtom V)) (P : (V → D.Dom) → Prop) (O : V → Prop)
    (hP : ∀ f, (∀ α ∈ S, α.HoldsF D f) ↔ P f) (hO : ∀ v, Occ S v ↔ O v) :
    cntO D S = Nat.card {f : V → D.Dom // P f ∧ ∀ v, ¬ O v → f v = D.mars} := by
  unfold cntO
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by
    rw [hP f]; simp only [hO])

end Proof
