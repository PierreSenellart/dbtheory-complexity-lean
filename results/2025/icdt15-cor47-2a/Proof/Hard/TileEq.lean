import Proof.Hard.Tile

/-!
# Hardness, part 3: wide tilings are the solutions of the rectangle constraints
-/

namespace Tile

open Classical DescriptiveComplexity FirstOrder Language Structure Grid

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [Fintype A]

theorem posn_inr (x : A) : ¬(wideTileData A).Posn (Sum.inr x) := fun h => h

theorem tiling_to_hom [Nonempty A] (hwf : (wideTileData A).WellFormed)
    (hT : ∃ τ, (wideTileData A).IsTiling τ) : Hom A := by
  have hlin := (wellFormed_iff (A := A)).mp hwf
  obtain ⟨τ, hT⟩ := hT
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  let tileOf : WPoint A → A := fun p => Sum.elim (fun _ => a0) id p
  have hinr : ∀ x y, Pos WTDig x → Pos WTDig y →
      τ (Sum.inl x) (Sum.inl y) = Sum.inr (tileOf (τ (Sum.inl x) (Sum.inl y))) ∧
        WTTile (tileOf (τ (Sum.inl x) (Sum.inl y))) := by
    intro x y hx hy
    have h := hT.1 (Sum.inl x) (Sum.inl y) hx hy
    revert h
    cases τ (Sum.inl x) (Sum.inl y) with
    | inl s => intro h; exact h.elim
    | inr t => intro h; exact ⟨rfl, h⟩
  let t : (A → Prop) → (A → Prop) → A := fun x y => tileOf (τ (Sum.inl x) (Sum.inl y))
  let a : (A → Prop) → (A → Prop) → Bool := fun x y => decide (∃ x1 y1, Pos WTDig x1 ∧
    Pos WTDig y1 ∧ rank x1 y1 ≤ rank x y ∧ WTAcc (t x1 y1))
  have mark : ∀ (R : A → Prop) x y, Pos WTDig x → Pos WTDig y →
      (wpMark R (τ (Sum.inl x) (Sum.inl y)) ↔ R (t x y)) := by
    intro R x y hx hy
    rw [(hinr x y hx hy).1]; rfl
  have attr : ∀ (R : A → A → Prop) x y x' y', Pos WTDig x → Pos WTDig y → Pos WTDig x' →
      Pos WTDig y' → (wpAttr R (τ (Sum.inl x) (Sum.inl y)) (τ (Sum.inl x') (Sum.inl y')) ↔
        R (t x y) (t x' y')) := by
    intro R x y x' y' hx hy hx' hy'
    rw [(hinr x y hx hy).1, (hinr x' y' hx' hy').1]; rfl
  have first : ∀ x y, Pos WTDig x → Pos WTDig y →
      ((wideTileData A).First (Sum.inl x) (τ (Sum.inl x) (Sum.inl y)) ↔
        ∃ z, WMFileSeg WTLe WTHasFirst x z ∧ WTFirst z (t x y)) := by
    intro x y hx hy
    rw [(hinr x y hx hy).1]; rfl
  -- the flag
  have flag : ∀ x y x' y', Pos WTDig x → Pos WTDig y → Pos WTDig x' → Pos WTDig y' →
      rank x' y' = rank x y + 1 → a x' y' = true → a x y = true ∨ WTAcc (t x' y') := by
    intro x y x' y' hx hy hx' hy' hr ha
    obtain ⟨x1, y1, hx1, hy1, hle, hacc⟩ := of_decide_eq_true ha
    by_cases hle' : rank x1 y1 ≤ rank x y
    · exact Or.inl (decide_eq_true ⟨x1, y1, hx1, hy1, hle', hacc⟩)
    · obtain ⟨e1, e2⟩ := rank_inj hlin hx1 hy1 hx' hy' (by omega)
      subst e1 e2
      exact Or.inr hacc
  refine ⟨hlin, fun x y => (t x y, a x y), fun x y hx hy => ?_⟩
  have hmin : ∀ s : A → Prop, Pos WTDig s → (∀ d, ¬s d) →
      MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) :=
    fun s hs he => (minPos_inl hlin).mpr ⟨hs, he⟩
  refine ⟨(hinr x y hx hy).2, fun hxe hye => ⟨?_, fun ha => ?_⟩, fun hxe => ?_, fun hxf => ?_,
    fun hxf hyf => ?_, fun z hz hseg hye => ?_, fun d hd hxd hye => ?_,
    fun d d' hd hxd' hxd hye => ?_, fun j x' hc hx' => ⟨?_, ?_⟩, fun j y' hc hy' => ?_,
    fun j y' hxf hc hy' => ?_⟩
  · exact (mark _ x y hx hy).mp ((hT.2.1 (Sum.inl x) (Sum.inl y) hx (hmin y hy hye)).1 (hmin x hx hxe))
  · obtain ⟨x1, y1, hx1, hy1, hle, hacc⟩ := of_decide_eq_true ha
    have hx0 : x = fun _ => False := funext fun d => propext ⟨fun h => hxe d h, False.elim⟩
    have hy0 : y = fun _ => False := funext fun d => propext ⟨fun h => hye d h, False.elim⟩
    have hr0 : rank x y = 0 := by
      rw [hx0, hy0]; unfold rank; rw [val_empty hlin]; simp
    obtain ⟨h1, h2⟩ := rank_eq_zero hlin hx1 hy1 (by omega)
    have e1 : x1 = x := by
      rw [hx0]; exact funext fun d => propext ⟨fun h => h1 d h, False.elim⟩
    have e2 : y1 = y := by
      rw [hy0]; exact funext fun d => propext ⟨fun h => h2 d h, False.elim⟩
    subst e1 e2
    exact hacc
  · exact (mark _ x y hx hy).mp (hT.2.2.1 (Sum.inl x) (Sum.inl y) hy (hmin x hx hxe))
  · exact (mark _ x y hx hy).mp (hT.2.2.2.1 (Sum.inl x) (Sum.inl y) hy ((maxPos_inl hlin).mpr ⟨hx, hxf⟩))
  · obtain ⟨p, q, hp, hq, hacc⟩ := hT.2.2.2.2.2.2
    rcases p with x1 | p
    · rcases q with y1 | q
      · refine decide_eq_true ⟨x1, y1, hp, hq, ?_, (mark _ x1 y1 hp hq).mp hacc⟩
        have e1 : x = WTDig := funext fun d => propext ⟨hx d, hxf d⟩
        have e2 : y = WTDig := funext fun d => propext ⟨hy d, hyf d⟩
        rw [e1, e2]
        exact rank_le_full hlin x1 y1
      · exact hq.elim
    · exact hp.elim
  · have hxz : x z := (hseg z).mpr ⟨hlin.1 z, hz.1⟩
    have hnm : ¬MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl x) :=
      fun h => ((minPos_inl hlin).mp h).2 z hxz
    rcases (hT.2.1 (Sum.inl x) (Sum.inl y) hx (hmin y hy hye)).2 hnm with h | ⟨hno, -⟩
    · obtain ⟨z', hz'seg, hz'⟩ := (first x y hx hy).mp h
      have := seg_unique hlin hz.1 ⟨_, hz'⟩ hseg hz'seg
      subst this
      exact hz'
    · obtain ⟨t'', ht''⟩ := hz.1
      exact absurd ⟨z, hseg, ht''⟩ (hno (Sum.inr t''))
  · have hnm : ¬MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl x) :=
      fun h => ((minPos_inl hlin).mp h).2 d hxd
    rcases (hT.2.1 (Sum.inl x) (Sum.inl y) hx (hmin y hy hye)).2 hnm with h | ⟨-, hb⟩
    · obtain ⟨z', hz'seg, hz'⟩ := (first x y hx hy).mp h
      exact absurd (Or.inl ⟨d, hd, hxd⟩) (not_pattern_of_seg hlin hz'seg)
    · exact (mark _ x y hx hy).mp hb
  · have hnm : ¬MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl x) :=
      fun h => ((minPos_inl hlin).mp h).2 d' hxd'
    rcases (hT.2.1 (Sum.inl x) (Sum.inl y) hx (hmin y hy hye)).2 hnm with h | ⟨-, hb⟩
    · obtain ⟨z', hz'seg, hz'⟩ := (first x y hx hy).mp h
      exact absurd (Or.inr ⟨d, d', hd, hxd', hxd⟩) (not_pattern_of_seg hlin hz'seg)
    · exact (mark _ x y hx hy).mp hb
  · have hs := (succPos_inl hlin).mpr ⟨hx, hx', j, hc⟩
    exact (attr _ x y x' y hx hy hx' hy).mp (hT.2.2.2.2.1 (Sum.inl x) (Sum.inl x') (Sum.inl y) hs hy)
  · exact flag x y x' y hx hy hx' hy (rank_carry_x hlin y hc)
  · have hs := (succPos_inl hlin).mpr ⟨hy, hy', j, hc⟩
    exact (attr _ x y x y' hx hy hx hy').mp (hT.2.2.2.2.2.1 (Sum.inl x) (Sum.inl y) (Sum.inl y') hx hs)
  · exact flag x y _ y' hx hy (fun _ h => h.elim) hy' (rank_carry_y hlin hx hxf hc)

theorem hom_to_tiling (h : Hom A) :
    (wideTileData A).WellFormed ∧ ∃ τ, (wideTileData A).IsTiling τ := by
  obtain ⟨hlin, τ', hc⟩ := h
  refine ⟨(wellFormed_iff (A := A)).mpr hlin, ?_⟩
  let τ : WPoint A → WPoint A → WPoint A := fun p q =>
    match p, q with
    | Sum.inl x, Sum.inl y => Sum.inr (τ' x y).1
    | _, _ => Sum.inl fun _ => False
  have hτ : ∀ x y, τ (Sum.inl x) (Sum.inl y) = Sum.inr (τ' x y).1 := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) hx hy
    · rw [hτ]; exact (hc x y hx hy).1
    all_goals first | exact hy.elim | exact hx.elim
  · rintro (x | x) (y | y) hx hy
    · obtain ⟨hy', hye⟩ := (minPos_inl hlin).mp hy
      refine ⟨fun hm => ?_, fun hnm => ?_⟩
      · obtain ⟨-, hxe⟩ := (minPos_inl hlin).mp hm
        rw [hτ]; exact ((hc x y hx hy').2.1 hxe hye).1
      · have hne : ∃ d, x d := by
          by_contra hn
          push Not at hn
          exact hnm ((minPos_inl hlin).mpr ⟨hx, hn⟩)
        rw [hτ]
        rcases seg_dichotomy hlin hx hne with ⟨z, hz, hseg⟩ | hpat
        · have hsym : SymF z := ⟨hz, fun d hd => hx d ((hseg d).mpr hd)⟩
          exact Or.inl ⟨z, hseg, (hc x y hx hy').2.2.2.2.2.1 z hsym hseg hye⟩
        · refine Or.inr ⟨?_, ?_⟩
          · rintro (u | u) hu
            · exact hu
            · obtain ⟨z, hzseg, hzf⟩ := hu
              exact not_pattern_of_seg hlin hzseg hpat
          · rcases hpat with ⟨d, hd, hxd⟩ | ⟨d, d', hd, hxd', hxd⟩
            · exact (hc x y hx hy').2.2.2.2.2.2.1 d hd hxd hye
            · exact (hc x y hx hy').2.2.2.2.2.2.2.1 d d' hd hxd' hxd hye
    all_goals first | exact (not_minPos_inr hlin _ hy).elim | exact hx.elim
  · rintro (x | x) (y | y) hy hx
    · obtain ⟨hx', hxe⟩ := (minPos_inl hlin).mp hx
      rw [hτ]; exact (hc x y hx' hy).2.2.1 hxe
    all_goals first | exact hy.elim | exact hx.1.elim
  · rintro (x | x) (y | y) hy hx
    · obtain ⟨hx', hxf⟩ := (maxPos_inl hlin).mp hx
      rw [hτ]; exact (hc x y hx' hy).2.2.2.1 hxf
    all_goals first | exact hy.elim | exact hx.1.elim
  · rintro (x | x) (x' | x') (y | y) hs hy
    · obtain ⟨hx, hx', j, hcr⟩ := (succPos_inl hlin).mp hs
      rw [hτ, hτ]; exact ((hc x y hx hy).2.2.2.2.2.2.2.2.1 j x' hcr hx').1
    all_goals first | exact hy.elim | exact hs.1.elim | exact hs.2.1.elim
  · rintro (x | x) (y | y) (y' | y') hx hs
    · obtain ⟨hy, hy', j, hcr⟩ := (succPos_inl hlin).mp hs
      rw [hτ, hτ]; exact (hc x y hx hy).2.2.2.2.2.2.2.2.2.1 j y' hcr hy'
    all_goals first | exact hx.elim | exact hs.1.elim | exact hs.2.1.elim
  · obtain ⟨x, y, hx, hy, hacc⟩ := exists_acc hlin hc
    exact ⟨Sum.inl x, Sum.inl y, hx, hy, by rw [hτ]; exact hacc⟩

theorem wideTiling_iff [Nonempty A] : WideTiling A ↔ Hom A := by
  show (wideTileData A).WellFormed ∧ (wideTileData A).Tileable ↔ Hom A
  constructor
  · rintro ⟨hwf, hT⟩
    exact tiling_to_hom hwf hT
  · intro h
    exact hom_to_tiling h

end Tile
