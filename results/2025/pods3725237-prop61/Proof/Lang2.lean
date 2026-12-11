import Proof.GadgetFChain
import Proof.GadgetG
import Proof.GadgetI
import Proof.InterpHolds

/-! # The right-hand languages, gadget by gadget -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B))) {y0 : B} {rest : List B}
  (hes : es = y0 :: rest)

/-- The increment errors. -/
def LIset (es : List B) (u : List (Fin 8)) : Prop :=
  ∃ S c1 c2, isStart S = true ∧ u = S :: (cellWord es c1 ++ LD :: cellWord es c2) ∧ IncErr c1 c2

/-- The bottom-row errors. -/
def LFset (es : List B) (u : List (Fin 8)) : Prop :=
  ∃ mid c, NoH mid ∧ u = LDol :: LH :: (mid ++ LD :: cellWord es c) ∧ (FBadA c ∨ FBadB c)

/-- The words of `G_y`. -/
def LGset (es : List B) (y : B) (u : List (Fin 8)) : Prop :=
  u = [LDol] ∨ ∃ S c1 v c2, isStart S = true ∧ u = S :: (cellWord es c1 ++ v ++ cellWord es c2) ∧
    ShapeV v ∧ (c1 y).1 = (c2 y).1

/-- The words of `G₀`. -/
def LVset (es : List B) (u : List (Fin 8)) : Prop :=
  u = [LBang] ∨ ∃ S c1 v c2 t1 t2, isStart S = true ∧
    u = S :: (cellWord es c1 ++ v ++ cellWord es c2) ∧ ShapeV v ∧ OneMark c1 t1 ∧ OneMark c2 t2 ∧
    ¬ WTVert t1 t2

/-- The errors shared by all right-hand languages. -/
def Eset (es : List B) (u : List (Fin 8)) : Prop := u = [LDol, LBang] ∨ LIset es u ∨ LFset es u

include hs hlin hes

theorem mem_L0 (u : List (Fin 8)) :
    u ∈ (semNFA .L0 (m0 B)).accepts ↔ Eset es u ∨ LVset es u := by
  rw [mem_accepts_union _ _ _ _ _ (start_L0 (m0 B)), lang_Z (by decide), lang_I (by decide) _ hs hlin hes,
    lang_F (by decide) _ hs hlin hes, lang_V _ hs hlin hes]
  simp only [Eset, LIset, LFset, LVset, or_assoc]

theorem mem_Ly (y : B) (u : List (Fin 8)) :
    u ∈ (semNFA .Ly y).accepts ↔ Eset es u ∨ LGset es y u := by
  rw [mem_accepts_union _ _ _ _ _ (start_Ly y), lang_Z (by decide), lang_I (by decide) _ hs hlin hes,
    lang_F (by decide) _ hs hlin hes, lang_G _ hs hlin hes]
  simp only [Eset, LIset, LFset, LGset, or_assoc]

theorem mem_M (u : List (Fin 8)) :
    (∀ j, u ∈ rhsLang B j) ↔ Eset es u ∨ (LVset es u ∧ ∀ y, LGset es y u) := by
  constructor
  · intro h
    by_cases hE : Eset es u
    · exact Or.inl hE
    · right
      refine ⟨((mem_L0 hs hlin hes u).mp (h none)).resolve_left hE, fun y => ?_⟩
      exact ((mem_Ly hs hlin hes y u).mp (h (some y))).resolve_left hE
  · rintro (hE | ⟨hV, hG⟩) j
    · cases j with
      | none => exact (mem_L0 hs hlin hes u).mpr (Or.inl hE)
      | some y => exact (mem_Ly hs hlin hes y u).mpr (Or.inl hE)
    · cases j with
      | none => exact (mem_L0 hs hlin hes u).mpr (Or.inr hV)
      | some y => exact (mem_Ly hs hlin hes y u).mpr (Or.inr (hG y))

end Proof
