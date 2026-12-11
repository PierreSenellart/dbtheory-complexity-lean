import Proof.R1Defs

/-!
# Reduction 1: elements and the PHP predicates on the output
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity
open Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M1" => interp1.Map A

/-- The least element. -/
noncomputable def bot1 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finite.exists_min (id : A → A)).choose
theorem bot1_spec : IsBot (bot1 A) := (Finite.exists_min (id : A → A)).choose_spec

theorem isBot_unique' {a b : A} (ha : IsBot a) (hb : IsBot b) : a = b :=
  le_antisymm (ha b) (hb a)

/-- The constant element with a tag. -/
noncomputable def k0 (t : T1) : O1 A := (t, ![bot1 A, bot1 A])
/-- The element with a tag and one significant coordinate. -/
noncomputable def k1 (t : T1) (a : A) : O1 A := (t, ![a, bot1 A])

abbrev toM1 (x : O1 A) : M1 := x

/-- An element of the interpreted structure, as a tagged pair. -/
def ofM1 (x : M1) : O1 A := x

theorem toM1_ofM1 (x : M1) : x = toM1 (ofM1 x) := rfl

theorem eq_k0 {x : O1 A} (hx : Valid1 x) (ht : x.1.sig = 0) : x = k0 x.1 := by
  obtain ⟨t, w⟩ := x
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · exact isBot_unique' (hx.1 0 (by simp only at ht; simp [ht])) bot1_spec
  · exact isBot_unique' (hx.1 1 (by simp only at ht; simp [ht])) bot1_spec

theorem eq_k1 {x : O1 A} (hx : Valid1 x) (ht : x.1.sig = 1) : x = k1 x.1 (x.2 0) := by
  obtain ⟨t, w⟩ := x
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · rfl
  · exact isBot_unique' (hx.1 1 (by simp only at ht; simp [ht])) bot1_spec

theorem valid_k0 {t : T1} (ht : t.sig = 0) (he : Extra1 t ![bot1 A, bot1 A]) : Valid1 (k0 (A := A) t) :=
  ⟨fun j _ => by fin_cases j <;> exact bot1_spec, he⟩

theorem valid_k1 {t : T1} (ht : t.sig = 1) (a : A) (he : Extra1 t ![a, bot1 A]) : Valid1 (k1 t a) := by
  refine ⟨fun j hj => ?_, he⟩
  fin_cases j
  · simp [k1, ht] at hj
  · exact bot1_spec

/-! ### Coordinates and cells -/

theorem rm1_crd' (x : M1) : RelMap pbCrd ![x] ↔ Valid1 (x : O1 A) ∧ (x : O1 A).1.isCrd = true :=
  rm1_crd x
theorem rm1_s1' (x : M1) : RelMap pbS1 ![x] ↔ Valid1 (x : O1 A) ∧ (x : O1 A).1.isSym1 = true :=
  rm1_s1 x
theorem rm1_s2' (x : M1) : RelMap pbS2 ![x] ↔ Valid1 (x : O1 A) ∧ (x : O1 A).1.isSym2 = true :=
  rm1_s2 x
theorem rm1_bv' (x : M1) : RelMap pbBv ![x] ↔ Valid1 (x : O1 A) ∧ (x : O1 A).1.flags.isSome = true :=
  rm1_bv x
theorem rm1_f1' (r x : M1) :
    RelMap pbF1 ![r, x] ↔ IsLinOrd (WTLe (A := A)) ∧ Valid1 (r : O1 A) ∧ Valid1 (x : O1 A) ∧
      ∃ f g, (x : O1 A).1.flags = some (f, g) ∧ F1Sem (r : O1 A).1 (r : O1 A).2 ((x : O1 A).2 0) f g :=
  rm1_f1 r x
theorem rm1_f2' (r x y : M1) :
    RelMap pbF2 ![r, x, y] ↔ IsLinOrd (WTLe (A := A)) ∧ Valid1 (r : O1 A) ∧ Valid1 (x : O1 A) ∧
      Valid1 (y : O1 A) ∧ ∃ f g f' g', (x : O1 A).1.flags = some (f, g) ∧
        (y : O1 A).1.flags = some (f', g') ∧
        F2Sem (r : O1 A).1 ((x : O1 A).2 0) f g ((y : O1 A).2 0) f' g' :=
  rm1_f2 r x y

theorem pCrd1 (c : M1) : PCrd c ↔ ∃ d, WTDig d ∧ (c = toM1 (k1 .cx d) ∨ c = toM1 (k1 .cy d)) := by
  unfold PCrd
  rw [rm1_crd']
  constructor
  · rintro ⟨hv, hc⟩
    have hs : (c : O1 A).1.sig = 1 := by
      revert hc; rcases (c : O1 A) with ⟨t, w⟩; cases t <;> simp [T1.isCrd, T1.sig]
    refine ⟨(c : O1 A).2 0, ?_, ?_⟩
    · have := hv.2
      revert hc this
      rcases (c : O1 A) with ⟨t, w⟩; cases t <;> simp [T1.isCrd, Extra1]
    · have e := eq_k1 hv hs
      revert hc e
      rcases (c : O1 A) with ⟨t, w⟩
      cases t <;> simp [T1.isCrd] <;> intro e
      · exact Or.inl e
      · exact Or.inr e
  · rintro ⟨d, hd, rfl | rfl⟩
    · exact ⟨valid_k1 rfl d hd, rfl⟩
    · exact ⟨valid_k1 rfl d hd, rfl⟩

theorem forall_crd (P : M1 → Prop) :
    (∀ c, PCrd c → P c) ↔ ∀ d, WTDig d → P (toM1 (k1 .cx d)) ∧ P (toM1 (k1 .cy d)) := by
  constructor
  · intro h d hd
    exact ⟨h _ ((pCrd1 _).mpr ⟨d, hd, Or.inl rfl⟩), h _ ((pCrd1 _).mpr ⟨d, hd, Or.inr rfl⟩)⟩
  · intro h c hc
    obtain ⟨d, hd, rfl | rfl⟩ := (pCrd1 c).mp hc
    · exact (h d hd).1
    · exact (h d hd).2

theorem pSym1_iff (r : O1 A) : PSym1 (toM1 r) ↔ Valid1 r ∧ r.1.isSym1 = true := by
  unfold PSym1
  rw [rm1_s1', rm1_s2']
  constructor
  · exact fun h => h.1
  · rintro ⟨hv, h⟩
    refine ⟨⟨hv, h⟩, fun ⟨_, h'⟩ => ?_⟩
    revert h h'; rcases r with ⟨t, w⟩; cases t <;> simp [T1.isSym1, T1.isSym2]

theorem pSym2_iff (r : O1 A) : PSym2 (toM1 r) ↔ Valid1 r ∧ r.1.isSym2 = true := rm1_s2' r

theorem pF1_iff (r v : O1 A) : PF1 (toM1 r) (toM1 v) ↔ Valid1 r ∧ r.1.isSym1 = true ∧
    IsLinOrd (WTLe (A := A)) ∧ Valid1 v ∧
      ∃ f g, v.1.flags = some (f, g) ∧ F1Sem r.1 r.2 (v.2 0) f g := by
  unfold PF1 PBV
  rw [pSym1_iff, rm1_bv', rm1_f1']
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3, -, h5, h6⟩; exact ⟨h1, h2, h3, h5, h6⟩
  · rintro ⟨h1, h2, h3, h5, f, g, hfl, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨h5, by rw [hfl]; rfl⟩, h3, h1, h5, f, g, hfl, h6⟩

theorem pF2_iff (r v w : O1 A) : PF2 (toM1 r) (toM1 v) (toM1 w) ↔ Valid1 r ∧ r.1.isSym2 = true ∧
    IsLinOrd (WTLe (A := A)) ∧ Valid1 v ∧ Valid1 w ∧
      ∃ f g f' g', v.1.flags = some (f, g) ∧ w.1.flags = some (f', g') ∧
        F2Sem r.1 (v.2 0) f g (w.2 0) f' g' := by
  unfold PF2 PBV
  rw [pSym2_iff, rm1_bv', rm1_bv', rm1_f2']
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -, h3, -, h5, h6, h7⟩; exact ⟨h1, h2, h3, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h5, h6, f, g, f', g', hfl, hfl', h7⟩
    exact ⟨⟨h1, h2⟩, ⟨h5, by rw [hfl]; rfl⟩, ⟨h6, by rw [hfl']; rfl⟩, h3, h1, h5, h6, f, g, f', g',
      hfl, hfl', h7⟩

theorem pU_x (r : O1 A) (d : A) (hd : WTDig d) (b : Bool) :
    PU (toM1 r) (toM1 (k1 .cx d)) b ↔ Valid1 r ∧ USem r.1 r.2 True d b := by
  refine (rm1_u r (toM1 (k1 .cx d)) b).trans ?_
  simp only [k1, T1.isCrd, and_true, true_and, reduceCtorEq, eq_self_iff_true, iff_self]
  exact ⟨fun ⟨h1, _, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨h1, valid_k1 rfl d hd, h4⟩⟩

theorem pU_y (r : O1 A) (d : A) (hd : WTDig d) (b : Bool) :
    PU (toM1 r) (toM1 (k1 .cy d)) b ↔ Valid1 r ∧ USem r.1 r.2 False d b := by
  refine (rm1_u r (toM1 (k1 .cy d)) b).trans ?_
  simp only [k1, T1.isCrd, and_true, true_and, reduceCtorEq, eq_self_iff_true, iff_self]
  exact ⟨fun ⟨h1, _, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨h1, valid_k1 rfl d hd, h4⟩⟩

theorem pB_x (r : O1 A) (d : A) (hd : WTDig d) (b b' : Bool) :
    PB2 (toM1 r) (toM1 (k1 .cx d)) b b' ↔ Valid1 r ∧ BSem r.1 r.2 True d b b' := by
  refine (rm1_b r (toM1 (k1 .cx d)) b b').trans ?_
  simp only [k1, T1.isCrd, and_true, true_and, reduceCtorEq, eq_self_iff_true, iff_self]
  exact ⟨fun ⟨h1, _, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨h1, valid_k1 rfl d hd, h4⟩⟩

theorem pB_y (r : O1 A) (d : A) (hd : WTDig d) (b b' : Bool) :
    PB2 (toM1 r) (toM1 (k1 .cy d)) b b' ↔ Valid1 r ∧ BSem r.1 r.2 False d b b' := by
  refine (rm1_b r (toM1 (k1 .cy d)) b b').trans ?_
  simp only [k1, T1.isCrd, and_true, true_and, reduceCtorEq, eq_self_iff_true, iff_self]
  exact ⟨fun ⟨h1, _, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨h1, valid_k1 rfl d hd, h4⟩⟩

end Gen
