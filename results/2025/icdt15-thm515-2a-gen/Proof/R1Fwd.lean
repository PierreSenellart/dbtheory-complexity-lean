import Proof.R1Base

/-!
# Reduction 1: a tiling gives a homomorphism of the product
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity
open Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M1" => interp1.Map A

/-- The column of a cell. -/
def colOf (s : M1 → Bool) : A → Prop := fun d => WTDig d ∧ s (toM1 (k1 .cx d)) = true
/-- The row of a cell. -/
def rowOf (s : M1 → Bool) : A → Prop := fun d => WTDig d ∧ s (toM1 (k1 .cy d)) = true

theorem isP_colOf (s : M1 → Bool) : IsP (colOf s) := fun _ h => h.1
theorem isP_rowOf (s : M1 → Bool) : IsP (rowOf s) := fun _ h => h.1

/-- The value tag of two flags. -/
def flagTag : Bool → Bool → T1
  | false, false => .v00
  | false, true => .v01
  | true, false => .v10
  | true, true => .v11

theorem flagTag_flags (f g : Bool) : (flagTag f g).flags = some (f, g) := by
  cases f <;> cases g <;> rfl

theorem flagTag_sig (f g : Bool) : (flagTag f g).sig = 1 := by
  cases f <;> cases g <;> rfl

theorem valid_flag (f g : Bool) {t : A} (ht : WTTile t) : Valid1 (k1 (flagTag f g) t) :=
  valid_k1 (flagTag_sig f g) t (by cases f <;> cases g <;> exact ht)

theorem wmIncr_of_incrB {S T : A → Prop} {k : A} (hk : WTDig k)
    (h : ∀ d, WTDig d → IncrB k d (decide (S d)) (decide (T d))) :
    WMIncr LeD (phi S) (phi T) := by
  refine ⟨⟨k, hk⟩, ?_, fun v hv => ?_, fun v => ?_⟩
  · have := (h k hk).1 rfl; simp only [phi]; simpa using this.1
  · have := (h v.1 v.2).2.1 hv; simp only [phi]; simpa using this.1
  · simp only [phi]
    by_cases hvk : v.1 = k
    · have := (h v.1 v.2).1 hvk
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at this
      exact iff_of_true this.2 (Or.inl (Subtype.ext hvk))
    · by_cases hlt : LtW k v.1
      · have := (h v.1 v.2).2.1 hlt
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
        refine iff_of_false this.2 ?_
        rintro (h' | ⟨-, h'⟩)
        · exact hvk (congrArg Subtype.val h')
        · exact h' hlt
      · have := (h v.1 v.2).2.2 ⟨hvk, hlt⟩
        simp only [decide_eq_decide] at this
        rw [← this]
        constructor
        · intro hs; exact Or.inr ⟨hs, hlt⟩
        · rintro (h' | ⟨hs, -⟩)
          · exact absurd (congrArg Subtype.val h') hvk
          · exact hs

theorem incrB_of_wmIncr {S T : A → Prop} {u : Dg A} (hi : ¬ phi S u ∧
    (∀ v, WMLt LeD u v → phi S v) ∧ ∀ v, phi T v ↔ (v = u ∨ (phi S v ∧ ¬ WMLt LeD u v)))
    (hlin : IsLinOrd (WTLe (A := A))) :
    ∀ d (hd : WTDig d), IncrB u.1 d (decide (S d)) (decide (T d)) := by
  obtain ⟨hnu, habove, hT⟩ := hi
  intro d hd
  have hT' := hT ⟨d, hd⟩
  simp only [phi] at hnu habove hT'
  refine ⟨fun hdu => ?_, fun hlt => ?_, fun ⟨hne, hnlt⟩ => ?_⟩
  · subst hdu
    have : T u.1 := hT'.mpr (Or.inl rfl)
    simp [hnu, this]
  · have hs : S d := habove ⟨d, hd⟩ hlt
    have : ¬ T d := fun ht => by
      rcases hT'.mp ht with h | ⟨-, h⟩
      · exact absurd (congrArg Subtype.val h) (fun e => by subst e; exact hlt.2 (hlin.1 _))
      · exact h hlt
    simp [hs, this]
  · have : T d ↔ S d := by
      rw [hT']
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact absurd (congrArg Subtype.val h) hne
        · exact h
      · intro h; exact Or.inr ⟨h, hnlt⟩
    simp [this]

theorem colOf_iff (s : M1 → Bool) {d : A} (hd : WTDig d) : colOf s d ↔ s (toM1 (k1 .cx d)) = true :=
  ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
theorem rowOf_iff (s : M1 → Bool) {d : A} (hd : WTDig d) : rowOf s d ↔ s (toM1 (k1 .cy d)) = true :=
  ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩

theorem empty_of {P : A → Prop} (hP : IsP P) {b : A → Bool} (hb : ∀ d, WTDig d → (P d ↔ b d = true))
    (h0 : ∀ d, WTDig d → b d = false) : P = fun _ => False := by
  funext x; apply propext
  constructor
  · intro hx; have := (hb x (hP x hx)).mp hx; rw [h0 x (hP x hx)] at this; cases this
  · intro h; exact h.elim

theorem full_of {P : A → Prop} (hP : IsP P) {b : A → Bool} (hb : ∀ d, WTDig d → (P d ↔ b d = true))
    (h1 : ∀ d, WTDig d → b d = true) : P = WTDig := by
  funext x; apply propext
  exact ⟨fun hx => hP x hx, fun hx => (hb x hx).mpr (h1 x hx)⟩

theorem fileSeg_unique (hlin : IsLinOrd (WTLe (A := A))) {S : A → Prop} {x x0 : A}
    (h1 : WMFileSeg WTLe WTHasFirst S x) (h0 : S x0) (hx : WTHasFirst x) : WTLe x0 x ∧ S x := by
  exact ⟨((h1 x0).mp h0).1, (h1 x).mpr ⟨hlin.1 x, hx⟩⟩

/-- **A tiling gives a homomorphism of the product.** -/
theorem php_of_wideTiling (hWT : WideTiling A) : PHP (interp1.Map A) := by
  obtain ⟨⟨hlinW, -⟩, τ, hτ⟩ := hWT
  have hlin : IsLinOrd (WTLe (A := A)) :=
    ⟨fun a => hlinW.1 (Sum.inr a), fun a b c => hlinW.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c),
      fun a b h1 h2 => Sum.inr.inj (hlinW.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2),
      fun a b => hlinW.2.2.2 (Sum.inr a) (Sum.inr b)⟩
  obtain ⟨hTile, hFirst, hEL, hER, hHoriz, hVert, xa, ya, hxa, hya, hacc⟩ := hτ
  let tl : (A → Prop) → (A → Prop) → A := fun S U =>
    match τ (Sum.inl S) (Sum.inl U) with
    | Sum.inr t => t
    | Sum.inl _ => bot1 A
  have htl : ∀ S U, IsP S → IsP U → τ (Sum.inl S) (Sum.inl U) = Sum.inr (tl S U) ∧ WTTile (tl S U) := by
    intro S U hS hU
    have := hTile (Sum.inl S) (Sum.inl U) hS hU
    simp only [tl]
    revert this
    rcases τ (Sum.inl S) (Sum.inl U) with a | t
    · intro h; exact h.elim
    · intro h; exact ⟨rfl, h⟩
  have hD : IsP (WTDig (A := A)) := fun _ h => h
  let fF : (A → Prop) → (A → Prop) → Bool := fun S U =>
    decide (∃ U', IsP U' ∧ wtpLe (Sum.inl U' : WPoint A) (Sum.inl U) ∧ WTAcc (tl S U'))
  let gF : (A → Prop) → Bool := fun S =>
    decide (∃ S', IsP S' ∧ wtpLe (Sum.inl S' : WPoint A) (Sum.inl S) ∧ fF S' WTDig = true)
  let h : (M1 → Bool) → M1 := fun s =>
    toM1 (k1 (flagTag (fF (colOf s) (rowOf s)) (gF (colOf s))) (tl (colOf s) (rowOf s)))
  have hval : ∀ s, Valid1 ((h s : M1) : O1 A) := fun s =>
    valid_flag _ _ (htl _ _ (isP_colOf s) (isP_rowOf s)).2
  -- the bottom row's flags
  have hbot : ∀ S U, IsP S → U = (fun _ => False) → (fF S U = true ↔ WTAcc (tl S U)) := by
    intro S U hS hU
    subst hU
    simp only [fF, decide_eq_true_eq]
    constructor
    · rintro ⟨U', hU', hle, hac⟩
      have := (le_bot_iff hlin hU').mp hle
      have e : U' = fun _ => False := funext fun x => propext ⟨fun h => this x h, False.elim⟩
      rw [← e]; exact hac
    · intro hac; exact ⟨_, fun _ h => h.elim, (isLinOrd_wtpLe' hlin).1 _, hac⟩
  refine ⟨h, ?_, ?_⟩
  · intro r hr s hs
    rw [toM1_ofM1 r] at hr hs ⊢
    generalize ofM1 r = rO at hr hs ⊢
    rw [pF1_iff]
    obtain ⟨hrv, hr1⟩ := (pSym1_iff rO).mp hr
    refine ⟨hrv, hr1, hlin, hval s, _, _, flagTag_flags _ _, ?_⟩
    rw [forall_crd] at hs
    replace hs : ∀ d, WTDig d → USem rO.1 rO.2 True d (s (toM1 (k1 .cx d))) ∧
        USem rO.1 rO.2 False d (s (toM1 (k1 .cy d))) := fun d hd =>
      ⟨((pU_x rO d hd _).mp (hs d hd).1).2, ((pU_y rO d hd _).mp (hs d hd).2).2⟩
    have hS := isP_colOf s
    have hU := isP_rowOf s
    have hcol := fun d (hd : WTDig d) => colOf_iff s hd
    have hrow := fun d (hd : WTDig d) => rowOf_iff s hd
    obtain ⟨hτS, hTT⟩ := htl _ _ hS hU
    show F1Sem _ _ (tl (colOf s) (rowOf s)) _ _
    rcases rO with ⟨t, w⟩
    have hm : ∀ P : A → Prop, P = (fun _ => False) → MinPos wtpLe wtpPosn (Sum.inl P : WPoint A) :=
      fun P hP => (minPos_iff hlin (by rw [hP]; exact fun _ h => h.elim)).mpr
        (by rw [hP]; exact fun _ h => h)
    cases t
    case sT => trivial
    case sC =>
      simp only [USem] at hs
      have hS0 := empty_of hS hcol (fun d hd => (hs d hd).1)
      have hU0 := empty_of hU hrow (fun d hd => (hs d hd).2)
      have := (hFirst (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hS (hm _ hU0)).1 (hm _ hS0)
      rw [hτS] at this; exact this
    case sBot =>
      simp only [USem, true_or, false_or, true_and] at hs
      exact hbot _ _ hS (empty_of hU hrow (fun d hd => hs d hd))
    case sL =>
      simp only [USem, not_true_eq_false, false_or, not_false_eq_true, true_or, and_true] at hs
      have hS0 := empty_of hS hcol (fun d hd => (hs d hd))
      have := hEL (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hU (hm _ hS0)
      rw [hτS] at this; exact this
    case sR =>
      simp only [USem, not_true_eq_false, false_or, not_false_eq_true, true_or, and_true] at hs
      have hS1 := full_of hS hcol (fun d hd => (hs d hd))
      have := hER (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hU
        ((maxPos_iff hlin hS).mpr (by rw [hS1]; exact fun _ => Iff.rfl))
      rw [hτS] at this; exact this
    case sTL =>
      simp only [USem, true_and, not_true_eq_false, false_and, or_false, false_and,
        not_false_eq_true, false_or] at hs
      have hS0 := empty_of hS hcol (fun d hd => (hs d hd).1)
      have hU1 := full_of hU hrow (fun d hd => (hs d hd).2)
      simp only [F1Sem, gF, fF]
      rw [hU1]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨S', hS', hle, hf⟩
        have := (le_bot_iff hlin hS').mp (by rw [hS0] at hle; exact hle)
        have e : S' = colOf s := by
          rw [hS0]; exact funext fun x => propext ⟨fun h => this x h, False.elim⟩
        rw [← e]; exact of_decide_eq_true hf
      · intro hf
        exact ⟨_, hS, (isLinOrd_wtpLe' hlin).1 _, decide_eq_true hf⟩
    case sTR =>
      simp only [USem] at hs
      have hS1 := full_of hS hcol (fun d hd => (hs d hd).1)
      have hU1 := full_of hU hrow (fun d hd => (hs d hd).2)
      simp only [F1Sem, gF, fF, decide_eq_true_eq]
      obtain ⟨S0, hS0, rfl⟩ := (wtpPosn_iff hlin xa).mp hxa
      obtain ⟨U0, hU0, rfl⟩ := (wtpPosn_iff hlin ya).mp hya
      have hmax : MaxPos wtpLe wtpPosn (Sum.inl WTDig : WPoint A) :=
        (maxPos_iff hlin hD).mpr fun _ => Iff.rfl
      refine ⟨S0, hS0, by rw [hS1]; exact hmax.2 _ hS0, U0, hU0, hmax.2 _ hU0, ?_⟩
      rw [(htl S0 U0 hS0 hU0).1] at hacc
      exact hacc
    case sF =>
      have hx0 : HasF (w 0) := hrv.2
      simp only [USem, true_and, not_true_eq_false, false_and, or_false, false_and,
        not_false_eq_true, false_or] at hs
      simp only [F1Sem]
      intro hseg
      have hU0 := empty_of hU hrow (fun d hd => (hs d hd).2)
      have hfs : WMFileSeg WTLe WTHasFirst (colOf s) (w 0) := by
        intro y
        constructor
        · intro hy
          exact ((hs y hy.1).1.mp hy.2)
        · intro hy
          have hd := hseg y hy
          exact ⟨hd, (hs y hd).1.mpr hy⟩
      have hin : colOf s (w 0) := (hfs (w 0)).mpr ⟨hlin.1 _, hx0⟩
      have hnm : ¬ MinPos wtpLe wtpPosn (Sum.inl (colOf s) : WPoint A) :=
        fun h => (minPos_iff hlin hS).mp h _ hin
      have := (hFirst (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hS (hm _ hU0)).2 hnm
      rw [hτS] at this
      rcases this with ⟨x, hfsx, hfirst⟩ | ⟨hno, -⟩
      · have hx : WTHasFirst x := ⟨_, hfirst⟩
        obtain ⟨h1, h2⟩ := fileSeg_unique hlin hfsx hin hx
        have h3 := ((hfs x).mp h2).1
        rw [← hlin.2.2.1 _ _ h1 h3] at hfirst
        exact hfirst
      · obtain ⟨t0, ht0⟩ := hx0
        exact absurd ⟨w 0, hfs, ht0⟩ (hno (Sum.inr t0))
    case sG1 =>
      obtain ⟨hd0, hnh⟩ := hrv.2
      simp only [USem, true_and, not_true_eq_false, false_and, or_false, false_and,
        not_false_eq_true, false_or] at hs
      simp only [F1Sem]
      have hU0 := empty_of hU hrow (fun d hd => (hs d hd).2)
      have hin : colOf s (w 0) := ⟨hd0, (hs _ hd0).1 rfl⟩
      have hnm : ¬ MinPos wtpLe wtpPosn (Sum.inl (colOf s) : WPoint A) :=
        fun h => (minPos_iff hlin hS).mp h _ hin
      have := (hFirst (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hS (hm _ hU0)).2 hnm
      rw [hτS] at this
      rcases this with ⟨x, hfsx, -⟩ | ⟨-, hb⟩
      · exact absurd ((hfsx _).mp hin).2 hnh
      · exact hb
    case sG2 =>
      obtain ⟨ha, hb, hab, hdb⟩ := hrv.2
      simp only [USem, true_and, not_true_eq_false, false_and, or_false, false_and,
        not_false_eq_true, false_or] at hs
      simp only [F1Sem]
      have hU0 := empty_of hU hrow (fun d hd => (hs d hd).2)
      have hin : colOf s (w 1) := ⟨hdb, (hs _ hdb).1.1 rfl⟩
      have hna : ¬ colOf s (w 0) := fun h => by
        have h2 := h.2
        rw [(hs _ h.1).1.2 rfl] at h2
        exact Bool.false_ne_true h2
      have hnm : ¬ MinPos wtpLe wtpPosn (Sum.inl (colOf s) : WPoint A) :=
        fun h => (minPos_iff hlin hS).mp h _ hin
      have := (hFirst (Sum.inl (colOf s)) (Sum.inl (rowOf s)) hS (hm _ hU0)).2 hnm
      rw [hτS] at this
      rcases this with ⟨x, hfsx, -⟩ | ⟨-, hbase⟩
      · have h1 := ((hfsx _).mp hin).1
        exact absurd ((hfsx _).mpr ⟨hlin.2.1 _ _ _ hab.1 h1, ha⟩) hna
      · exact hbase
    all_goals simp [T1.isSym1] at hr1
  · intro r hr s s' hs
    rw [toM1_ofM1 r] at hr hs ⊢
    generalize ofM1 r = rO at hr hs ⊢
    rw [pF2_iff]
    obtain ⟨hrv, hr2⟩ := (pSym2_iff rO).mp hr
    refine ⟨hrv, hr2, hlin, hval s, hval s', _, _, _, _, flagTag_flags _ _, flagTag_flags _ _, ?_⟩
    rw [forall_crd] at hs
    replace hs : ∀ d, WTDig d →
        BSem rO.1 rO.2 True d (s (toM1 (k1 .cx d))) (s' (toM1 (k1 .cx d))) ∧
        BSem rO.1 rO.2 False d (s (toM1 (k1 .cy d))) (s' (toM1 (k1 .cy d))) := fun d hd =>
      ⟨((pB_x rO d hd _ _).mp (hs d hd).1).2, ((pB_y rO d hd _ _).mp (hs d hd).2).2⟩
    have hS := isP_colOf s
    have hU := isP_rowOf s
    have hS' := isP_colOf s'
    have hU' := isP_rowOf s'
    have hdec : ∀ (s : M1 → Bool) (d : A) (hd : WTDig d),
        decide (colOf s d) = s (toM1 (k1 .cx d)) ∧ decide (rowOf s d) = s (toM1 (k1 .cy d)) := by
      intro s d hd
      constructor
      · cases h : s (toM1 (k1 .cx d)) <;> simp [colOf, h, hd]
      · cases h : s (toM1 (k1 .cy d)) <;> simp [rowOf, h, hd]
    have heqc : ∀ (s s' : M1 → Bool), (∀ d, WTDig d → s (toM1 (k1 .cx d)) = s' (toM1 (k1 .cx d))) →
        colOf s = colOf s' := by
      intro s s' h; funext x; apply propext
      exact ⟨fun ⟨hd, hx⟩ => ⟨hd, (h x hd) ▸ hx⟩, fun ⟨hd, hx⟩ => ⟨hd, (h x hd).symm ▸ hx⟩⟩
    have heqr : ∀ (s s' : M1 → Bool), (∀ d, WTDig d → s (toM1 (k1 .cy d)) = s' (toM1 (k1 .cy d))) →
        rowOf s = rowOf s' := by
      intro s s' h; funext x; apply propext
      exact ⟨fun ⟨hd, hx⟩ => ⟨hd, (h x hd) ▸ hx⟩, fun ⟨hd, hx⟩ => ⟨hd, (h x hd).symm ▸ hx⟩⟩
    rcases rO with ⟨t, w⟩
    have hk : WTDig (w 0) := by
      cases t <;> simp [T1.isSym2] at hr2 <;> exact hrv.2
    cases t
    case sH =>
      simp only [BSem, true_and, not_true_eq_false, false_and, or_false, not_false_eq_true,
        false_or] at hs
      have hUU := heqr s s' (fun d hd => (hs d hd).2)
      have hinc := wmIncr_of_incrB (S := colOf s) (T := colOf s') hk (fun d hd => by
        rw [(hdec s d hd).1, (hdec s' d hd).1]; exact (hs d hd).1)
      have hsucc := (succ_iff hlin hS hS').mpr hinc
      have := hHoriz _ _ (Sum.inl (rowOf s)) hsucc hU
      rw [(htl _ _ hS hU).1, (htl _ _ hS' hU).1] at this
      simp only [F2Sem]
      rw [← hUU]
      exact this
    case sHT =>
      simp only [BSem, true_and, not_true_eq_false, false_and, or_false, not_false_eq_true,
        false_or] at hs
      have hU1 := full_of hU (fun d hd => rowOf_iff s hd) (fun d hd => (hs d hd).2.1)
      have hU1' := full_of hU' (fun d hd => rowOf_iff s' hd) (fun d hd => (hs d hd).2.2)
      have hinc := wmIncr_of_incrB (S := colOf s) (T := colOf s') hk (fun d hd => by
        rw [(hdec s d hd).1, (hdec s' d hd).1]; exact (hs d hd).1)
      have hsucc := (succ_iff hlin hS hS').mpr hinc
      have := hHoriz _ _ (Sum.inl (rowOf s)) hsucc hU
      rw [(htl _ _ hS hU).1, (htl _ _ hS' hU).1] at this
      simp only [F2Sem]
      refine ⟨?_, ?_⟩
      · show WTHoriz (tl (colOf s) (rowOf s)) (tl (colOf s') (rowOf s'))
        rw [hU1'.trans hU1.symm]
        exact this
      show gF (colOf s') = true ↔ gF (colOf s) = true ∨ fF (colOf s') (rowOf s') = true
      simp only [gF, decide_eq_true_eq]
      rw [hU1']
      constructor
      · rintro ⟨S'', h1, hle, hf⟩
        rcases (le_succ_iff hlin hS hS' h1 hsucc).mp hle with hle | rfl
        · exact Or.inl ⟨S'', h1, hle, hf⟩
        · exact Or.inr hf
      · rintro (⟨S'', h1, hle, hf⟩ | hf)
        · exact ⟨S'', h1, (le_succ_iff hlin hS hS' h1 hsucc).mpr (Or.inl hle), hf⟩
        · exact ⟨_, hS', (le_succ_iff hlin hS hS' hS' hsucc).mpr (Or.inr rfl), hf⟩
    case sV =>
      simp only [BSem, true_and, not_true_eq_false, false_and, or_false, not_false_eq_true,
        false_or] at hs
      have hSS := heqc s s' (fun d hd => (hs d hd).1)
      have hinc := wmIncr_of_incrB (S := rowOf s) (T := rowOf s') hk (fun d hd => by
        rw [(hdec s d hd).2, (hdec s' d hd).2]; exact (hs d hd).2)
      have hsucc := (succ_iff hlin hU hU').mpr hinc
      have := hVert (Sum.inl (colOf s)) _ _ hS hsucc
      rw [(htl _ _ hS hU).1, (htl _ _ hS hU').1] at this
      simp only [F2Sem]
      rw [← hSS]
      refine ⟨this, ?_⟩
      simp only [fF, decide_eq_true_eq]
      constructor
      · rintro ⟨U'', h1, hle, hf⟩
        rcases (le_succ_iff hlin hU hU' h1 hsucc).mp hle with hle | rfl
        · exact Or.inl ⟨U'', h1, hle, hf⟩
        · exact Or.inr hf
      · rintro (⟨U'', h1, hle, hf⟩ | hf)
        · exact ⟨U'', h1, (le_succ_iff hlin hU hU' h1 hsucc).mpr (Or.inl hle), hf⟩
        · exact ⟨_, hU', (le_succ_iff hlin hU hU' hU' hsucc).mpr (Or.inr rfl), hf⟩
    all_goals simp [T1.isSym2] at hr2


end Gen
