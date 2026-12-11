import Proof.R1Fwd

/-!
# Reduction 1: a homomorphism of the product gives a tiling
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity
open Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M1" => interp1.Map A

/-- The cell with a given column and row. -/
noncomputable def cellOf2 (S U : A → Prop) : M1 → Bool := fun c =>
  decide (∃ d, (c = toM1 (k1 .cx d) ∧ S d) ∨ (c = toM1 (k1 .cy d) ∧ U d))

theorem k1_inj {t t' : T1} {a b : A} (h : k1 t a = k1 t' b) : t = t' ∧ a = b :=
  ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) 0⟩

theorem cellOf2_x (S U : A → Prop) (d : A) : cellOf2 S U (toM1 (k1 .cx d)) = decide (S d) := by
  unfold cellOf2
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨d', ⟨he, hs⟩ | ⟨he, -⟩⟩
    · rw [(k1_inj he).2]; exact hs
    · cases (k1_inj he).1
  · intro hs; exact ⟨d, Or.inl ⟨rfl, hs⟩⟩

theorem cellOf2_y (S U : A → Prop) (d : A) : cellOf2 S U (toM1 (k1 .cy d)) = decide (U d) := by
  unfold cellOf2
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨d', ⟨he, -⟩ | ⟨he, hs⟩⟩
    · cases (k1_inj he).1
    · rw [(k1_inj he).2]; exact hs
  · intro hs; exact ⟨d, Or.inr ⟨rfl, hs⟩⟩

/-- A nonempty position that is not a file segment contains an undescribed digit,
or a described element above a described element it misses. -/
theorem not_seg (hlin : IsLinOrd (WTLe (A := A))) {S : A → Prop} (hne : ∃ x, S x)
    (hno : ¬ ∃ x0, WMFileSeg WTLe WTHasFirst S x0) :
    (∃ d, S d ∧ ¬ HasF d) ∨ (∃ a b, HasF a ∧ HasF b ∧ LtW a b ∧ S b ∧ ¬ S a) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨x0, hx0, hmax⟩ := exists_greatest hlin hne
  apply hno
  refine ⟨x0, fun y => ⟨fun hy => ⟨hmax y hy, h1 y hy⟩, fun ⟨hle, hy⟩ => ?_⟩⟩
  by_cases hyx : y = x0
  · rw [hyx]; exact hx0
  · by_contra hny
    exact hny (h2 y x0 hy (h1 x0 hx0) ⟨hle, fun h => hyx (hlin.2.2.1 _ _ hle h)⟩ hx0)

theorem tile_of_flags {v : O1 A} (hv : Valid1 v) {f g : Bool} (hf : v.1.flags = some (f, g)) :
    WTTile (v.2 0) := by
  obtain ⟨t, w⟩ := v
  obtain ⟨-, he⟩ := hv
  cases t <;> simp_all [T1.flags, Extra1]

/-- **A homomorphism of the product gives a tiling.** -/
theorem wideTiling_of_php (hp : PHP (interp1.Map A)) : WideTiling A := by
  obtain ⟨h, hP1, hP2⟩ := hp
  let val : (A → Prop) → (A → Prop) → O1 A := fun S U => ofM1 (h (cellOf2 S U))
  have uFact : ∀ (r : O1 A), Valid1 r → r.1.isSym1 = true → ∀ S U : A → Prop,
      (∀ d, WTDig d → USem r.1 r.2 True d (decide (S d)) ∧ USem r.1 r.2 False d (decide (U d))) →
      IsLinOrd (WTLe (A := A)) ∧ Valid1 (val S U) ∧
        ∃ f g, (val S U).1.flags = some (f, g) ∧ F1Sem r.1 r.2 ((val S U).2 0) f g := by
    intro r hv h1 S U hc
    have := hP1 (toM1 r) ((pSym1_iff r).mpr ⟨hv, h1⟩) (cellOf2 S U) (by
      rw [forall_crd]; intro d hd
      exact ⟨(pU_x r d hd _).mpr ⟨hv, by rw [cellOf2_x]; exact (hc d hd).1⟩,
             (pU_y r d hd _).mpr ⟨hv, by rw [cellOf2_y]; exact (hc d hd).2⟩⟩)
    rw [toM1_ofM1 (h (cellOf2 S U)), pF1_iff] at this
    exact ⟨this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have bFact : ∀ (r : O1 A), Valid1 r → r.1.isSym2 = true → ∀ S U S' U' : A → Prop,
      (∀ d, WTDig d → BSem r.1 r.2 True d (decide (S d)) (decide (S' d)) ∧
        BSem r.1 r.2 False d (decide (U d)) (decide (U' d))) →
      ∃ f g f' g', (val S U).1.flags = some (f, g) ∧ (val S' U').1.flags = some (f', g') ∧
        F2Sem r.1 ((val S U).2 0) f g ((val S' U').2 0) f' g' := by
    intro r hv h2 S U S' U' hc
    have := hP2 (toM1 r) ((pSym2_iff r).mpr ⟨hv, h2⟩) (cellOf2 S U) (cellOf2 S' U') (by
      rw [forall_crd]; intro d hd
      exact ⟨(pB_x r d hd _ _).mpr ⟨hv, by rw [cellOf2_x, cellOf2_x]; exact (hc d hd).1⟩,
             (pB_y r d hd _ _).mpr ⟨hv, by rw [cellOf2_y, cellOf2_y]; exact (hc d hd).2⟩⟩)
    rw [toM1_ofM1 (h (cellOf2 S U)), toM1_ofM1 (h (cellOf2 S' U')), pF2_iff] at this
    exact this.2.2.2.2.2
  -- the order is linear, and every cell carries a value
  have hT := fun S U => uFact (k0 .sT) (valid_k0 rfl trivial) rfl S U (fun _ _ => ⟨trivial, trivial⟩)
  have hlin : IsLinOrd (WTLe (A := A)) := (hT (fun _ => False) (fun _ => False)).1
  let ff : (A → Prop) → (A → Prop) → Bool := fun S U => ((val S U).1.flags.getD (false, false)).1
  let gg : (A → Prop) → (A → Prop) → Bool := fun S U => ((val S U).1.flags.getD (false, false)).2
  have hfl : ∀ S U f g, (val S U).1.flags = some (f, g) → f = ff S U ∧ g = gg S U := by
    intro S U f g he
    simp [ff, gg, he]
  let tl : (A → Prop) → (A → Prop) → A := fun S U => (val S U).2 0
  have htile : ∀ S U, WTTile (tl S U) := by
    intro S U
    obtain ⟨-, hv, f, g, he, -⟩ := hT S U
    exact tile_of_flags hv he
  -- facts, with the flags named
  have uF' : ∀ (r : O1 A), Valid1 r → r.1.isSym1 = true → ∀ S U : A → Prop,
      (∀ d, WTDig d → USem r.1 r.2 True d (decide (S d)) ∧ USem r.1 r.2 False d (decide (U d))) →
      F1Sem r.1 r.2 (tl S U) (ff S U) (gg S U) := by
    intro r hv h1 S U hc
    obtain ⟨-, -, f, g, he, hF⟩ := uFact r hv h1 S U hc
    obtain ⟨rfl, rfl⟩ := hfl S U f g he
    exact hF
  have bF' : ∀ (r : O1 A), Valid1 r → r.1.isSym2 = true → ∀ S U S' U' : A → Prop,
      (∀ d, WTDig d → BSem r.1 r.2 True d (decide (S d)) (decide (S' d)) ∧
        BSem r.1 r.2 False d (decide (U d)) (decide (U' d))) →
      F2Sem r.1 (tl S U) (ff S U) (gg S U) (tl S' U') (ff S' U') (gg S' U') := by
    intro r hv h2 S U S' U' hc
    obtain ⟨f, g, f', g', he, he', hF⟩ := bFact r hv h2 S U S' U' hc
    obtain ⟨rfl, rfl⟩ := hfl S U f g he
    obtain ⟨rfl, rfl⟩ := hfl S' U' f' g' he'
    exact hF
  have hD : IsP (WTDig (A := A)) := fun _ h => h
  let τ : WPoint A → WPoint A → WPoint A := fun x y =>
    match x, y with
    | Sum.inl S, Sum.inl U => Sum.inr (tl S U)
    | _, _ => Sum.inr (bot1 A)
  have hτ : ∀ S U, τ (Sum.inl S) (Sum.inl U) = Sum.inr (tl S U) := fun _ _ => rfl
  have hE : ∀ (P : A → Prop), MinPos wtpLe wtpPosn (Sum.inl P : WPoint A) → IsP P → ∀ d, ¬ P d :=
    fun P hm hP => (minPos_iff hlin hP).mp hm
  -- an increment between positions, as bits
  have hincr : ∀ S S' : A → Prop, IsP S → IsP S' →
      SuccPos wtpLe wtpPosn (Sum.inl S : WPoint A) (Sum.inl S') →
      ∃ k, WTDig k ∧ ∀ d, WTDig d → IncrB k d (decide (S d)) (decide (S' d)) := by
    intro S S' hS hS' hsucc
    obtain ⟨u, hu1, hu2, hu3⟩ := (succ_iff hlin hS hS').mp hsucc
    exact ⟨u.1, u.2, incrB_of_wmIncr ⟨hu1, hu2, hu3⟩ hlin⟩
  have hposn : ∀ p : WPoint A, wtpPosn p → ∃ S, IsP S ∧ p = Sum.inl S :=
    fun p hp => (wtpPosn_iff hlin p).mp hp
  refine ⟨⟨isLinOrd_wtpLe' hlin, ⟨Sum.inl fun _ => False, fun _ h => h.elim⟩⟩, τ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tiles
    intro x y hx hy
    obtain ⟨S, hS, rfl⟩ := hposn x hx
    obtain ⟨U, hU, rfl⟩ := hposn y hy
    exact htile S U
  · -- the bottom row
    intro x y hx hmin
    obtain ⟨S, hS, rfl⟩ := hposn x hx
    obtain ⟨U, hU, rfl⟩ := hposn y hmin.1
    have hU0 := hE U hmin hU
    refine ⟨fun hminS => ?_, fun hnmin => ?_⟩
    · have hS0 := hE S hminS hS
      exact uF' (k0 .sC) (valid_k0 rfl trivial) rfl S U fun d _ =>
        ⟨by simp [USem, k0, hS0 d], by simp [USem, k0, hU0 d]⟩
    · have hne : ∃ x, S x := by
        by_contra hc
        push Not at hc
        exact hnmin ((minPos_iff hlin hS).mpr hc)
      show TileData.FirstTile _ (Sum.inl S) (Sum.inr (tl S U))
      by_cases hseg : ∃ x0, WMFileSeg WTLe WTHasFirst S x0
      · obtain ⟨x0, hfs⟩ := hseg
        obtain ⟨x1, hx1, hmax⟩ := exists_greatest hlin hne
        have hx1h : HasF x1 := ((hfs x1).mp hx1).2
        have hfs1 : WMFileSeg WTLe WTHasFirst S x1 := by
          intro y
          constructor
          · intro hy; exact ⟨hmax y hy, ((hfs y).mp hy).2⟩
          · rintro ⟨hle, hy⟩
            exact (hfs y).mpr ⟨hlin.2.1 _ _ _ hle ((hfs x1).mp hx1).1, hy⟩
        have hF := uF' (k1 .sF x1) (valid_k1 rfl x1 hx1h) rfl S U fun d _ => by
          refine ⟨Or.inl ⟨trivial, ?_⟩, Or.inr ⟨id, by simp [hU0 d]⟩⟩
          simp only [k1, Matrix.cons_val_zero, decide_eq_true_eq]
          exact hfs1 d
        have hseg1 : SegD x1 := fun y hy => hS y ((hfs1 y).mpr hy)
        exact Or.inl ⟨x1, hfs1, hF hseg1⟩
      · refine Or.inr ⟨fun u hu => ?_, ?_⟩
        · rcases u with u | y
          · exact hu
          · obtain ⟨x, hfs, -⟩ := hu
            exact hseg ⟨x, hfs⟩
        · rcases not_seg hlin hne hseg with ⟨d0, hd0, hnh⟩ | ⟨a, b, ha, hb, hab, hSb, hnSa⟩
          · exact uF' (k1 .sG1 d0) (valid_k1 rfl d0 ⟨hS d0 hd0, hnh⟩) rfl S U fun d _ =>
              ⟨Or.inl ⟨trivial, fun he => by simp [k1] at he; subst he; simp [hd0]⟩,
                Or.inr ⟨id, by simp [hU0 d]⟩⟩
          · have hv : Valid1 ((T1.sG2, ![a, b]) : O1 A) :=
              ⟨fun j hj => absurd hj (by fin_cases j <;> simp [T1.sig]), ha, hb, hab, hS b hSb⟩
            exact uF' (T1.sG2, ![a, b]) hv rfl S U fun d _ =>
              ⟨Or.inl ⟨trivial, fun he => by simp at he; subst he; simp [hSb],
                fun he => by simp at he; subst he; simp [hnSa]⟩, Or.inr ⟨id, by simp [hU0 d]⟩⟩
  · -- the left edge
    intro x y hy hmin
    obtain ⟨S, hS, rfl⟩ := hposn x hmin.1
    obtain ⟨U, hU, rfl⟩ := hposn y hy
    have hS0 := hE S hmin hS
    exact uF' (k0 .sL) (valid_k0 rfl trivial) rfl S U fun d _ =>
      ⟨Or.inr (by simp [hS0 d]), Or.inl id⟩
  · -- the right edge
    intro x y hy hmax
    obtain ⟨S, hS, rfl⟩ := hposn x hmax.1
    obtain ⟨U, hU, rfl⟩ := hposn y hy
    have hS1 := (maxPos_iff hlin hS).mp hmax
    exact uF' (k0 .sR) (valid_k0 rfl trivial) rfl S U fun d hd =>
      ⟨Or.inr (by simp [(hS1 d).mpr hd]), Or.inl id⟩
  · -- horizontal neighbours
    intro x x' y hsucc hy
    obtain ⟨S, hS, rfl⟩ := hposn x hsucc.1
    obtain ⟨S', hS', rfl⟩ := hposn x' hsucc.2.1
    obtain ⟨U, hU, rfl⟩ := hposn y hy
    obtain ⟨k, hk, hb⟩ := hincr S S' hS hS' hsucc
    exact bF' (k1 .sH k) (valid_k1 rfl k hk) rfl S U S' U fun d hd =>
      ⟨Or.inl ⟨trivial, hb d hd⟩, Or.inr ⟨id, rfl⟩⟩
  · -- vertical neighbours
    intro x y y' hx hsucc
    obtain ⟨S, hS, rfl⟩ := hposn x hx
    obtain ⟨U, hU, rfl⟩ := hposn y hsucc.1
    obtain ⟨U', hU', rfl⟩ := hposn y' hsucc.2.1
    obtain ⟨k, hk, hb⟩ := hincr U U' hU hU' hsucc
    exact (bF' (k1 .sV k) (valid_k1 rfl k hk) rfl S U S U' fun d hd =>
      ⟨Or.inl ⟨trivial, rfl⟩, Or.inr ⟨id, hb d hd⟩⟩).1
  · -- an accepting tile
    have hTR := uF' (k0 .sTR) (valid_k0 rfl trivial) rfl WTDig WTDig fun d hd =>
      ⟨by simp [hd, k0, USem], by simp [hd, k0, USem]⟩
    have claimA : ∀ S, IsP S → gg S WTDig = true → ∃ S', IsP S' ∧ ff S' WTDig = true := by
      refine pos_induction hlin _ ?_ ?_
      · intro hg
        have := uF' (k0 .sTL) (valid_k0 rfl trivial) rfl (fun _ => False) WTDig fun d hd =>
          ⟨Or.inl ⟨trivial, by simp⟩, Or.inr ⟨id, by simp [hd]⟩⟩
        exact ⟨fun _ => False, fun _ h => h.elim, by simp only [F1Sem] at this; rw [← this]; exact hg⟩
      · intro S S' hS hS' hsucc ih hg
        obtain ⟨k, hk, hb⟩ := hincr S S' hS hS' hsucc
        have := (bF' (k1 .sHT k) (valid_k1 rfl k hk) rfl S WTDig S' WTDig fun d hd =>
          ⟨Or.inl ⟨trivial, hb d hd⟩, Or.inr ⟨id, by simp [hd], by simp [hd]⟩⟩).2
        rcases this.mp hg with h | h
        · exact ih h
        · exact ⟨S', hS', h⟩
    have claimB : ∀ S, IsP S → ∀ U, IsP U → ff S U = true → ∃ U', IsP U' ∧ WTAcc (tl S U') := by
      intro S hS
      refine pos_induction hlin _ ?_ ?_
      · intro hf
        have := uF' (k0 .sBot) (valid_k0 rfl trivial) rfl S (fun _ => False) fun d _ =>
          ⟨Or.inl trivial, Or.inr (by simp)⟩
        exact ⟨fun _ => False, fun _ h => h.elim, this.mp hf⟩
      · intro U U' hU hU' hsucc ih hf
        obtain ⟨k, hk, hb⟩ := hincr U U' hU hU' hsucc
        have := (bF' (k1 .sV k) (valid_k1 rfl k hk) rfl S U S U' fun d hd =>
          ⟨Or.inl ⟨trivial, rfl⟩, Or.inr ⟨id, hb d hd⟩⟩).2
        rcases this.mp hf with h | h
        · exact ih h
        · exact ⟨U', hU', h⟩
    obtain ⟨S', hS', hf⟩ := claimA WTDig hD hTR
    obtain ⟨U', hU', hacc⟩ := claimB S' hS' WTDig hD hf
    exact ⟨Sum.inl S', Sum.inl U', hS', hU', hacc⟩

end Gen
