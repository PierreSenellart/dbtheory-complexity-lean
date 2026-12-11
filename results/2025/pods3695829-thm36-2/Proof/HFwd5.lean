import Proof.HFwd4

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

noncomputable def Kd (D : A → Prop) : ℕ := Set.ncard {y : A | Univ y ∧ ¬ D y}
noncomputable def Ud (D : A → Prop) (x : A) : ℕ := Set.ncard {y : A | Univ y ∧ ¬ D y ∧ QPrec y x}

noncomputable def cntD (D : A → Prop) (g : GFact (Cst A)) : ℕ :=
  if g.pred = 10 ∨ g.pred = 11 then 0
  else if g.pred = 12 ∨ g.pred = 13 then
    (match headVar g.args with | some x => if D x then 0 else 2 ^ Ud D x | none => 0)
  else if g.pred = 14 ∨ g.pred = 15 then
    (match headVar g.args with
      | some x => if D x then 0 else 2 ^ (Ud D x + if Univ x then 1 else 0) | none => 0)
  else 2 ^ Kd D

def Prefix (D : A → Prop) : Prop :=
  (∀ w, D w → IsQVar w) ∧ ∀ w y, D w → IsQVar y → QPrec y w → D y

section Card

variable [Finite A]

theorem Ud_least {D : A → Prop} {x : A} (hx : QLeast D x) : Ud D x = 0 := by
  unfold Ud
  rw [Set.ncard_eq_zero]
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hu, hd, hyx⟩
  exact hx.2.2 y hu.1 hd hyx

theorem Ud_step (hwf : QsatWf A) {D : A → Prop} {x : A} (hx : QLeast D x) {w : A}
    (hw : IsQVar w) (hwD : ¬ qAdd D x w) :
    Ud D w = Ud (qAdd D x) w + if Univ x then 1 else 0 := by
  have hxw : QPrec x w := by
    have hne : w ≠ x := fun h => hwD (Or.inl h)
    rcases hwf.total x w hx.1 hw (Ne.symm hne) with h | h
    · exact h
    · exact absurd h (hx.2.2 w hw (fun h => hwD (Or.inr h)))
  unfold Ud
  split_ifs with hu
  · have : {y : A | Univ y ∧ ¬ D y ∧ QPrec y w} =
        insert x {y : A | Univ y ∧ ¬ qAdd D x y ∧ QPrec y w} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, qAdd, not_or]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨h1, ⟨hyx, h2⟩, h3⟩
      · rintro (rfl | ⟨h1, ⟨-, h2⟩, h3⟩)
        · exact ⟨hu, hx.2.1, hxw⟩
        · exact ⟨h1, h2, h3⟩
    rw [this, Set.ncard_insert_of_notMem (by simp [qAdd]) (Set.toFinite _)]
  · congr 1
    ext y
    simp only [Set.mem_setOf_eq, qAdd, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, ⟨fun hyx => hu (hyx ▸ h1), h2⟩, h3⟩
    · rintro ⟨h1, ⟨-, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem Kd_step {D : A → Prop} {x : A} (hx : QLeast D x) :
    Kd D = Kd (qAdd D x) + if Univ x then 1 else 0 := by
  unfold Kd
  split_ifs with hu
  · have : {y : A | Univ y ∧ ¬ D y} = insert x {y : A | Univ y ∧ ¬ qAdd D x y} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, qAdd, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨h1, hyx, h2⟩
      · rintro (rfl | ⟨h1, -, h2⟩)
        · exact ⟨hu, hx.2.1⟩
        · exact ⟨h1, h2⟩
    rw [this, Set.ncard_insert_of_notMem (by simp [qAdd]) (Set.toFinite _)]
  · congr 1
    ext y
    simp only [Set.mem_setOf_eq, qAdd, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hyx => hu (hyx ▸ h1), h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem Kd_full {D : A → Prop} (hD : ∀ x, IsQVar x → D x) : Kd D = 0 := by
  unfold Kd
  rw [Set.ncard_eq_zero]
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hu => hD y hu.1

end Card

theorem prefix_step (hwf : QsatWf A) {D : A → Prop} {x : A} (hP : Prefix D) (hx : QLeast D x) :
    Prefix (qAdd D x) := by
  refine ⟨fun w hw => ?_, fun w y hw hy hyw => ?_⟩
  · rcases hw with rfl | hw
    · exact hx.1
    · exact hP.1 w hw
  · rcases hw with rfl | hw
    · by_contra hyD
      exact hx.2.2 y hy (fun h => hyD (Or.inr h)) hyw
    · exact Or.inr (hP.2 w y hw hy hyw)

theorem not_prec_of_least (hwf : QsatWf A) {D : A → Prop} (hP : Prefix D) {x w : A}
    (hx : QLeast D x) (hw : IsQVar w) (hwD : ¬ D w) (hne : w ≠ x) : QPrec x w := by
  rcases hwf.total x w hx.1 hw (Ne.symm hne) with h | h
  · exact h
  · exact absurd h (hx.2.2 w hw hwD)

end Hard
