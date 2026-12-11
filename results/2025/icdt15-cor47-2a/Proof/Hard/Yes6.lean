import Proof.Hard.Yes5

/-!
# Hardness, part 17: from rectangles back to the constraints, and helpers for `Hom → SProd`
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem cdT_iff {P : Prop} : @decide P (Classical.propDecidable P) = true ↔ P :=
  ⟨fun h => by by_contra hn; rw [cdF hn] at h; exact absurd h (by decide), cdT⟩

theorem cdF_iff {P : Prop} : @decide P (Classical.propDecidable P) = false ↔ ¬P :=
  ⟨fun h hp => by rw [cdT hp] at h; exact absurd h (by decide), cdF⟩

/-! ### From a rectangle to the premise of a constraint -/

section Back

variable {p p' : A} {x y x' y' : A → Prop}

theorem caseCond_T_like {σ : SK} (hσ : σ.np = 0) {cs : Fin 3} {d : A}
    (h : caseCond σ cs d p p') : cs = 0 := by
  cases σ <;> simp_all [caseCond, SK.np]

theorem back_S (hx : Pos WTDig x) (hy : Pos WTDig y) (hr : Rect .S p p' x y x' y') :
    (∀ d, ¬x d) ∧ ∀ d, ¬y d := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨cs, -, hv⟩ := hr d (hx d hd)
    exact cdF_iff.mp hv.2.1 hd
  · obtain ⟨cs, -, hv⟩ := hr d (hy d hd)
    exact cdF_iff.mp hv.2.2.1 hd

theorem back_EL (hx : Pos WTDig x) (hr : Rect .EL p p' x y x' y') : ∀ d, ¬x d := by
  intro d hd
  obtain ⟨cs, -, hv⟩ := hr d (hx d hd)
  exact cdF_iff.mp hv.2.1 hd

theorem back_ER (hr : Rect .ER p p' x y x' y') : ∀ d, WTDig d → x d := by
  intro d hd
  obtain ⟨cs, -, hv⟩ := hr d hd
  exact cdT_iff.mp hv.2.1

theorem back_TR (hr : Rect .TR p p' x y x' y') :
    (∀ d, WTDig d → x d) ∧ ∀ d, WTDig d → y d := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨cs, -, hv⟩ := hr d hd
    exact cdT_iff.mp hv.2.1
  · obtain ⟨cs, -, hv⟩ := hr d hd
    exact cdT_iff.mp hv.2.2.1

theorem back_F (hx : Pos WTDig x) (hy : Pos WTDig y) (hz : SymF p) (hr : Rect .F p p' x y x' y') :
    (∀ d, x d ↔ Seg p d) ∧ ∀ d, ¬y d := by
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · by_cases hd : WTDig d
    · obtain ⟨cs, hcs, hv⟩ := hr d hd
      obtain ⟨-, -, -, hv⟩ := hv
      rcases hcs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · rcases hv with ⟨-, hv⟩ | ⟨h, -⟩
        · exact ⟨fun _ => hs, fun _ => cdT_iff.mp hv⟩
        · exact absurd h (by decide)
      · rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
        · exact absurd h (by decide)
        · exact ⟨fun h => absurd h (cdF_iff.mp hv), fun h => absurd h hs⟩
    · exact ⟨fun h => absurd (hx d h) hd, fun h => absurd (hz.2 d h) hd⟩
  · obtain ⟨cs, -, hv⟩ := hr d (hy d hd)
    exact cdF_iff.mp hv.2.2.1 hd

theorem back_R1 (hy : Pos WTDig y) (hd' : SymR1 p) (hr : Rect .R1 p p' x y x' y') :
    x p ∧ ∀ d, ¬y d := by
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨cs, hcs, hv⟩ := hr p hd'.1
    obtain ⟨-, -, -, hv⟩ := hv
    rcases hcs with ⟨rfl, -⟩ | ⟨-, h⟩
    · rcases hv with ⟨-, hv⟩ | h
      · exact cdT_iff.mp hv
      · exact absurd h (by decide)
    · exact absurd rfl h
  · obtain ⟨cs, -, hv⟩ := hr d (hy d hd)
    exact cdF_iff.mp hv.2.2.1 hd

theorem back_R2 (hx : Pos WTDig x) (hy : Pos WTDig y) (hs : SymR2 p p')
    (hr : Rect .R2 p p' x y x' y') : x p' ∧ ¬x p ∧ ∀ d, ¬y d := by
  have hne : p ≠ p' := fun e => (e ▸ hs.2.2.2).2 (e ▸ hs.2.2.2).1
  refine ⟨?_, fun hxp => ?_, fun d hd => ?_⟩
  · obtain ⟨cs, hcs, hv⟩ := hr p' hs.2.2.1
    obtain ⟨-, -, -, hv⟩ := hv
    rcases hcs with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · rcases hv with ⟨-, hv⟩ | ⟨h, -⟩ | h
      · exact cdT_iff.mp hv
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · exact absurd h.symm hne
    · exact absurd rfl h
  · obtain ⟨cs, hcs, hv⟩ := hr p (hx p hxp)
    obtain ⟨-, -, -, hv⟩ := hv
    rcases hcs with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩
    · exact hne h
    · rcases hv with ⟨h, -⟩ | ⟨-, hv⟩ | h
      · exact absurd h (by decide)
      · exact cdF_iff.mp hv hxp
      · exact absurd h (by decide)
    · exact h rfl
  · obtain ⟨cs, -, hv⟩ := hr d (hy d hd)
    exact cdF_iff.mp hv.2.2.1 hd

theorem back_H (hx : Pos WTDig x) (hx' : Pos WTDig x') (hy : Pos WTDig y) (hy' : Pos WTDig y')
    (hj : WTDig p) (hr : Rect .H p p' x y x' y') :
    Carry WTLe WTDig p x x' ∧ ∀ d, y d ↔ y' d := by
  have bits : ∀ d, WTDig d → (y d ↔ y' d) ∧ (Lt' WTLe d p → (x d ↔ x' d)) ∧
      (d = p → ¬x d ∧ x' d) ∧ (Lt' WTLe p d → x d ∧ ¬x' d) := by
    intro d hd
    obtain ⟨cs, hcs, hyy, hv⟩ := hr d hd
    have hyy' : y d ↔ y' d := by
      by_cases h1 : y d
      · rw [cdT h1] at hyy; exact ⟨fun _ => cdT_iff.mp hyy.symm, fun _ => h1⟩
      · rw [cdF h1] at hyy; exact ⟨fun h => absurd h h1, fun h => absurd (cdF_iff.mp hyy.symm) (not_not.mpr h)⟩
    refine ⟨hyy', ?_, ?_, ?_⟩
    · intro hlt
      rcases hcs with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rcases hv with ⟨-, hv⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · by_cases h1 : x d
          · rw [cdT h1] at hv; exact ⟨fun _ => cdT_iff.mp hv.symm, fun _ => h1⟩
          · rw [cdF h1] at hv
            exact ⟨fun h => absurd h h1, fun h => absurd (cdF_iff.mp hv.symm) (not_not.mpr h)⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · subst h; exact absurd hlt (fun h => h.2 h.1)
      · exact absurd hlt (fun h' => h.2 h'.1)
    · intro hdp
      subst hdp
      rcases hcs with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
      · exact absurd h (fun h => h.2 h.1)
      · rcases hv with ⟨h, -⟩ | ⟨-, h1, h2⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact ⟨cdF_iff.mp h1, cdT_iff.mp h2⟩
        · exact absurd h (by decide)
      · exact absurd h (fun h => h.2 h.1)
    · intro hlt
      rcases hcs with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
      · exact absurd hlt (fun h' => h.2 h'.1)
      · subst h; exact absurd hlt (fun h => h.2 h.1)
      · rcases hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, h2⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact ⟨cdT_iff.mp h1, cdF_iff.mp h2⟩
  refine ⟨⟨hj, ((bits p hj).2.2.1 rfl).1, ((bits p hj).2.2.1 rfl).2, fun d hd => ?_,
    fun d hd hdd => (bits d hdd).2.2.2 hd⟩, fun d => ?_⟩
  · by_cases hdd : WTDig d
    · exact (bits d hdd).2.1 hd
    · exact ⟨fun h => absurd (hx d h) hdd, fun h => absurd (hx' d h) hdd⟩
  · by_cases hdd : WTDig d
    · exact (bits d hdd).1
    · exact ⟨fun h => absurd (hy d h) hdd, fun h => absurd (hy' d h) hdd⟩

theorem bool_iff {P Q : Prop}
    (h : @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q)) : P ↔ Q := by
  by_cases h1 : P
  · rw [cdT h1] at h; exact ⟨fun _ => cdT_iff.mp h.symm, fun _ => h1⟩
  · rw [cdF h1] at h
    exact ⟨fun h' => absurd h' h1, fun h' => absurd (cdF_iff.mp h.symm) (not_not.mpr h')⟩

/-- A carry read digit by digit. -/
theorem carry_of_cp {j : A} {a b : A → Prop} (hj : WTDig j) (ha : Pos WTDig a) (hb : Pos WTDig b)
    (h : ∀ d, WTDig d → ∃ cs : Fin 3,
      ((cs = 0 ∧ Lt' WTLe d j) ∨ (cs = 1 ∧ d = j) ∨ (cs = 2 ∧ Lt' WTLe j d)) ∧
      ((cs = 0 ∧ @decide (a d) (Classical.propDecidable _) = @decide (b d) (Classical.propDecidable _)) ∨
        (cs = 1 ∧ @decide (a d) (Classical.propDecidable _) = false ∧
          @decide (b d) (Classical.propDecidable _) = true) ∨
        (cs = 2 ∧ @decide (a d) (Classical.propDecidable _) = true ∧
          @decide (b d) (Classical.propDecidable _) = false))) :
    Carry WTLe WTDig j a b := by
  have irr : ∀ z : A, ¬Lt' WTLe z z := fun z h => h.2 h.1
  have asy : ∀ z w : A, Lt' WTLe z w → ¬Lt' WTLe w z := fun z w h h' => h.2 h'.1
  refine ⟨hj, ?_, ?_, fun d hd => ?_, fun d hd hdd => ?_⟩
  · obtain ⟨cs, hcs, hv⟩ := h j hj
    rcases hcs with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
    · exact absurd h1 (irr j)
    · rcases hv with ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨h2, -⟩
      · exact absurd h2 (by decide)
      · exact cdF_iff.mp h2
      · exact absurd h2 (by decide)
    · exact absurd h1 (irr j)
  · obtain ⟨cs, hcs, hv⟩ := h j hj
    rcases hcs with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
    · exact absurd h1 (irr j)
    · rcases hv with ⟨h2, -⟩ | ⟨-, -, h2⟩ | ⟨h2, -⟩
      · exact absurd h2 (by decide)
      · exact cdT_iff.mp h2
      · exact absurd h2 (by decide)
    · exact absurd h1 (irr j)
  · by_cases hdd : WTDig d
    · obtain ⟨cs, hcs, hv⟩ := h d hdd
      rcases hcs with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      · rcases hv with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · exact bool_iff h2
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
      · subst h1; exact absurd hd (irr _)
      · exact absurd hd (asy _ _ h1)
    · exact ⟨fun h' => absurd (ha d h') hdd, fun h' => absurd (hb d h') hdd⟩
  · obtain ⟨cs, hcs, hv⟩ := h d hdd
    rcases hcs with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩
    · exact absurd hd (asy _ _ h1)
    · subst h1; exact absurd hd (irr _)
    · rcases hv with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2, h3⟩
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact ⟨cdT_iff.mp h2, cdF_iff.mp h3⟩

theorem back_V {p p' : A} {x y x' y' : A → Prop} (hx : Pos WTDig x) (hx' : Pos WTDig x')
    (hy : Pos WTDig y) (hy' : Pos WTDig y') (hj : WTDig p) (hr : Rect .V p p' x y x' y') :
    (∀ d, x d ↔ x' d) ∧ Carry WTLe WTDig p y y' := by
  refine ⟨fun d => ?_, carry_of_cp hj hy hy' fun d hd => ?_⟩
  · by_cases hdd : WTDig d
    · obtain ⟨cs, -, h1, -⟩ := hr d hdd
      exact bool_iff h1
    · exact ⟨fun h => absurd (hx d h) hdd, fun h => absurd (hx' d h) hdd⟩
  · obtain ⟨cs, hcs, -, hv⟩ := hr d hd
    exact ⟨cs, hcs, hv⟩

theorem back_W {p p' : A} {x y x' y' : A → Prop} (hx' : Pos WTDig x')
    (hy : Pos WTDig y) (hy' : Pos WTDig y') (hj : WTDig p) (hr : Rect .W p p' x y x' y') :
    (∀ d, WTDig d → x d) ∧ (∀ d, ¬x' d) ∧ Carry WTLe WTDig p y y' := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, carry_of_cp hj hy hy' fun d hd => ?_⟩
  · obtain ⟨cs, -, h1, -⟩ := hr d hd
    exact cdT_iff.mp h1
  · obtain ⟨cs, -, -, h1, -⟩ := hr d (hx' d hd)
    exact cdF_iff.mp h1 hd
  · obtain ⟨cs, hcs, -, -, hv⟩ := hr d hd
    exact ⟨cs, hcs, hv⟩

end Back

end HYes
