import Proof.Hard.Yes4

/-!
# Hardness, part 16: the rectangles of the constraints, and `SProd → Hom`
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem cdF {P : Prop} (h : ¬P) : @decide P (Classical.propDecidable P) = false := by
  generalize Classical.propDecidable P = inst
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

theorem cdT {P : Prop} (h : P) : @decide P (Classical.propDecidable P) = true := by
  generalize Classical.propDecidable P = inst
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

theorem cdE {P Q : Prop} (h : P ↔ Q) :
    @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) := by
  by_cases hp : P
  · rw [cdT hp, cdT (h.mp hp)]
  · rw [cdF hp, cdF (fun hq => hp (h.mpr hq))]

section Rects

variable {p p' : A} {x y x' y' : A → Prop}

/-- The empty address. -/
abbrev E0 : A → Prop := fun _ => False

theorem rect_T : Rect .T p p' x y E0 E0 := fun _ _ => ⟨0, rfl, rfl, cdF id, cdF id⟩

theorem rect_S (hx : ∀ d, ¬x d) (hy : ∀ d, ¬y d) : Rect .S p p' x y E0 E0 :=
  fun d _ => ⟨0, rfl, rfl, cdF (hx d), cdF (hy d), cdF id, cdF id⟩

theorem rect_EL (hx : ∀ d, ¬x d) : Rect .EL p p' x y E0 E0 :=
  fun d _ => ⟨0, rfl, rfl, cdF (hx d), cdF id, cdF id⟩

theorem rect_ER (hx : ∀ d, WTDig d → x d) : Rect .ER p p' x y E0 E0 :=
  fun d hd => ⟨0, rfl, rfl, cdT (hx d hd), cdF id, cdF id⟩

theorem rect_TR (hx : ∀ d, WTDig d → x d) (hy : ∀ d, WTDig d → y d) : Rect .TR p p' x y E0 E0 :=
  fun d hd => ⟨0, rfl, rfl, cdT (hx d hd), cdT (hy d hd), cdF id, cdF id⟩

theorem rect_F {z : A} (hseg : ∀ d, x d ↔ Seg z d) (hy : ∀ d, ¬y d) : Rect .F z p' x y E0 E0 := by
  intro d _
  by_cases h : Seg z d
  · exact ⟨0, Or.inl ⟨rfl, h⟩, cdF id, cdF id, cdF (hy d), Or.inl ⟨rfl, cdT ((hseg d).mpr h)⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, h⟩, cdF id, cdF id, cdF (hy d),
      Or.inr ⟨rfl, cdF (fun h' => h ((hseg d).mp h'))⟩⟩

theorem rect_R1 {d' : A} (hx : x d') (hy : ∀ d, ¬y d) : Rect .R1 d' p' x y E0 E0 := by
  intro d _
  by_cases h : d = d'
  · subst h; exact ⟨0, Or.inl ⟨rfl, rfl⟩, cdF id, cdF id, cdF (hy d), Or.inl ⟨rfl, cdT hx⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, h⟩, cdF id, cdF id, cdF (hy d), Or.inr rfl⟩

theorem rect_R2 {d1 d2 : A} (hne : d1 ≠ d2) (hx2 : x d2) (hx1 : ¬x d1) (hy : ∀ d, ¬y d) :
    Rect .R2 d1 d2 x y E0 E0 := by
  intro d _
  by_cases h2 : d = d2
  · subst h2
    exact ⟨0, Or.inl ⟨rfl, rfl⟩, cdF id, cdF id, cdF (hy d), Or.inl ⟨rfl, cdT hx2⟩⟩
  by_cases h1 : d = d1
  · subst h1
    exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), cdF id, cdF id, cdF (hy d),
      Or.inr (Or.inl ⟨rfl, cdF hx1⟩)⟩
  · exact ⟨2, Or.inr (Or.inr ⟨rfl, h1, h2⟩), cdF id, cdF id, cdF (hy d), Or.inr (Or.inr rfl)⟩

theorem trich (hlin : Lin A) (d j : A) :
    Lt' WTLe d j ∨ d = j ∨ Lt' WTLe j d := by
  by_cases h : d = j
  · exact Or.inr (Or.inl h)
  · rcases lt'_or hlin h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem rect_H (hlin : Lin A) {j : A} (hc : Carry WTLe WTDig j x x') (hy : ∀ d, y d ↔ y' d) :
    Rect .H j p' x y x' y' := by
  intro d hd
  rcases trich hlin d j with h | rfl | h
  · exact ⟨0, Or.inl ⟨rfl, h⟩, cdE (hy d), Or.inl ⟨rfl, cdE (hc.2.2.2.1 d h)⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), cdE (hy d),
      Or.inr (Or.inl ⟨rfl, cdF hc.2.1, cdT hc.2.2.1⟩)⟩
  · have := hc.2.2.2.2 d h hd
    exact ⟨2, Or.inr (Or.inr ⟨rfl, h⟩), cdE (hy d),
      Or.inr (Or.inr ⟨rfl, cdT this.1, cdF this.2⟩)⟩

theorem rect_V (hlin : Lin A) {j : A} (hx : ∀ d, x d ↔ x' d) (hc : Carry WTLe WTDig j y y') :
    Rect .V j p' x y x' y' := by
  intro d hd
  rcases trich hlin d j with h | rfl | h
  · exact ⟨0, Or.inl ⟨rfl, h⟩, cdE (hx d), Or.inl ⟨rfl, cdE (hc.2.2.2.1 d h)⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), cdE (hx d),
      Or.inr (Or.inl ⟨rfl, cdF hc.2.1, cdT hc.2.2.1⟩)⟩
  · have := hc.2.2.2.2 d h hd
    exact ⟨2, Or.inr (Or.inr ⟨rfl, h⟩), cdE (hx d),
      Or.inr (Or.inr ⟨rfl, cdT this.1, cdF this.2⟩)⟩

theorem rect_W (hlin : Lin A) {j : A} (hx : ∀ d, WTDig d → x d) (hx' : ∀ d, ¬x' d)
    (hc : Carry WTLe WTDig j y y') : Rect .W j p' x y x' y' := by
  intro d hd
  rcases trich hlin d j with h | rfl | h
  · exact ⟨0, Or.inl ⟨rfl, h⟩, cdT (hx d hd), cdF (hx' d),
      Or.inl ⟨rfl, cdE (hc.2.2.2.1 d h)⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), cdT (hx d hd), cdF (hx' d),
      Or.inr (Or.inl ⟨rfl, cdF hc.2.1, cdT hc.2.2.1⟩)⟩
  · have := hc.2.2.2.2 d h hd
    exact ⟨2, Or.inr (Or.inr ⟨rfl, h⟩), cdT (hx d hd), cdF (hx' d),
      Or.inr (Or.inr ⟨rfl, cdT this.1, cdF this.2⟩)⟩

end Rects

theorem hom_of_sprod (hP : SProd (A := Out A)) : Hom A := by
  obtain ⟨h, hPF, -⟩ := hP
  have ex := fun {σ : SK} {p p' : A} (hsym : symCond σ p p') {x1 y1 x2 y2 : A → Prop}
    (hr : Rect σ p p' x1 y1 x2 y2) => extract h hPF hsym hr
  have hlin : Lin A := (ex (σ := .T) (p := m0 A) (p' := m0 A) trivial
    (rect_T (x := E0) (y := E0))).1
  refine ⟨hlin, fun x y => decodeJ (h (cellRel x y)), fun x y hx hy => ?_⟩
  refine ⟨(ex (σ := .T) (p := m0 A) (p' := m0 A) trivial (rect_T (x := x) (y := y))).2.1,
    fun hxe hye => ?_, fun hxe => ?_, fun hxf => ?_, fun hxf hyf => ?_,
    fun z hz hseg hye => ?_, fun d hd hxd hye => ?_, fun d d' hd hxd' hxd hye => ?_,
    fun j x' hc hx' => ?_, fun j y' hc hy' => ?_, fun j y' hxf hc hy' => ?_⟩
  · simpa [jrel] using (ex (σ := .S) (p := m0 A) (p' := m0 A) trivial (rect_S hxe hye)).2.2.2
  · simpa [jrel] using (ex (σ := .EL) (p := m0 A) (p' := m0 A) trivial
      (rect_EL (y := y) hxe)).2.2.2
  · simpa [jrel] using (ex (σ := .ER) (p := m0 A) (p' := m0 A) trivial
      (rect_ER (y := y) hxf)).2.2.2
  · simpa [jrel] using (ex (σ := .TR) (p := m0 A) (p' := m0 A) trivial
      (rect_TR hxf hyf)).2.2.2
  · simpa [jrel] using (ex (σ := .F) (p' := m0 A) hz (rect_F hseg hye)).2.2.2
  · simpa [jrel] using (ex (σ := .R1) (p' := m0 A) hd (rect_R1 hxd hye)).2.2.2
  · have hne : d ≠ d' := fun e => (e ▸ hd.2.2.2).2 (e ▸ hd.2.2.2).1
    simpa [jrel] using (ex (σ := .R2) hd (rect_R2 hne hxd' hxd hye)).2.2.2
  · simpa [jrel] using (ex (σ := .H) (p' := m0 A) hc.1
      (rect_H (y := y) (y' := y) hlin hc (fun _ => Iff.rfl))).2.2.2
  · simpa [jrel] using (ex (σ := .V) (p' := m0 A) hc.1
      (rect_V (x := x) (x' := x) hlin (fun _ => Iff.rfl) hc)).2.2.2
  · simpa [jrel] using (ex (σ := .W) (p' := m0 A) hc.1
      (rect_W (x' := E0) hlin hxf (fun _ h => h) hc)).2.2.2

end HYes
