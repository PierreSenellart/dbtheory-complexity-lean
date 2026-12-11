import Proof.HStruct

/-!
# Hardness: the constructed structure is well formed
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR

/-! ### Tag-level facts -/

theorem lk_sort_bit {t t' : Tag} {s : SelT} (h : lk bit t = some (t', s)) :
    (sortT t = 0 ∨ sortT t = 1) ∧ sortT t' = 2 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_declSym {t t' : Tag} {s : SelT} (h : lk declSym t = some (t', s)) :
    sortT t = 3 ∧ sortT t' = 1 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_unitOf {t t' : Tag} {s : SelT} (h : lk unitOf t = some (t', s)) :
    sortT t = 4 ∧ (sortT t' = 3 ∨ sortT t' = 8) := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_headSym {t t' : Tag} {s : SelT} (h : lk headSym t = some (t', s)) :
    sortT t = 5 ∧ sortT t' = 1 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_inBody {t t' : Tag} {s : SelT} (h : lk inBody t = some (t', s)) :
    (sortT t = 6 ∨ sortT t = 7) ∧ sortT t' = 5 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_eqLhs {t t' : Tag} {s : SelT} (h : lk eqLhs t = some (t', s)) :
    sortT t = 6 ∧ sortT t' = 0 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_atomSym {t t' : Tag} {s : SelT} (h : lk atomSym t = some (t', s)) :
    sortT t = 7 ∧ sortT t' = 1 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_posOf {t t' : Tag} {s : SelT} (h : lk posOf t = some (t', s)) :
    sortT t = 8 ∧ (sortT t' = 5 ∨ sortT t' = 6 ∨ sortT t' = 7) := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sort_posVar {t t' : Tag} {s : SelT} (h : lk posVar t = some (t', s)) :
    sortT t = 8 ∧ sortT t' = 0 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sel_pad {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s)) :
    ∀ j : Fin 3, arT t' ≤ j → s j = none := by
  cases R <;> cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_sel_lt {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s)) :
    ∀ j i : Fin 3, s j = some i → (i : ℕ) < arT t := by
  cases R <;> cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem lk_ne_tU {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s)) (hR : R ≠ bit) :
    t ≠ tU := by
  rintro rfl
  cases R <;> simp [lk] at h hR

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem vcond_lk {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s))
    {c : Fin 3 → A} (hc : vcond t c) : vcond t' (selC s c) := by
  cases R <;> cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [vcond, selC, s0, s1, s2, s01, s012, sN]

theorem domL_lk (hq : QsatWf A) {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s))
    {c : Fin 3 → A} (hc : DomL t c) : DomL t' (selC s c) := by
  refine ⟨Or.inr hq, vcond_lk h hc.2.1, fun j hj => ?_⟩
  simp only [selC, lk_sel_pad h j hj]

end FCProof

namespace FCProof

open Tag LinkR

theorem lk_some_declSym {t : Tag} (h : sortT t = 3) : ∃ t' s, lk declSym t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_unitOf {t : Tag} (h : sortT t = 4) : ∃ t' s, lk unitOf t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_headSym {t : Tag} (h : sortT t = 5) : ∃ t' s, lk headSym t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_inBody {t : Tag} (h : sortT t = 6 ∨ sortT t = 7) :
    ∃ t' s, lk inBody t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_eqLhs {t : Tag} (h : sortT t = 6) : ∃ t' s, lk eqLhs t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_posOf {t : Tag} (h : sortT t = 8) : ∃ t' s, lk posOf t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_some_bit {t : Tag} (h : sortT t = 0 ∨ sortT t = 1) : ∃ t' s, lk bit t = some (t', s) := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_atomSym_cases {t : Tag} (h : sortT t = 7) :
    (∃ t' s, lk atomSym t = some (t', s)) ∨ t = tA1 ∨ t = tN0 ∨ t = tN1 := by
  cases t <;> simp_all [sortT, lk] <;> exact absurd h (by decide)
theorem lk_posVar_cases {t t' : Tag} {s : SelT} (h : lk posOf t = some (t', s))
    (h' : sortT t' = 5 ∨ sortT t' = 7) :
    (∃ t'' s', lk posVar t = some (t'', s')) ∨ t = tPN0 ∨ t = tPN1 := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp_all [lk, sortT] <;> exact absurd h' (by decide)
theorem lk_atomSym_special {t : Tag} (h : t = tA1 ∨ t = tN0 ∨ t = tN1) : lk atomSym t = none := by
  rcases h with rfl | rfl | rfl <;> rfl
theorem lk_posVar_special {t : Tag} (h : t = tPN0 ∨ t = tPN1) : lk posVar t = none := by
  rcases h with rfl | rfl <;> rfl
theorem lk_unitOf_target {t t' : Tag} {s : SelT} (h : lk unitOf t = some (t', s)) :
    t' = tDM ∨ t' = tDS ∨ t' = tDK := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section Basic

variable {x y : Out A}

@[simp] theorem out_lt : Lt x y ↔ LtL x.1 y.1 := Iff.rfl
@[simp] theorem out_isVar : IsVar x ↔ sortT x.1.1 = 0 := Iff.rfl
@[simp] theorem out_isSym : IsSym x ↔ sortT x.1.1 = 1 := Iff.rfl
@[simp] theorem out_isBitPos : IsBitPos x ↔ sortT x.1.1 = 2 := Iff.rfl
@[simp] theorem out_isDecl : IsDecl x ↔ sortT x.1.1 = 3 := Iff.rfl
@[simp] theorem out_isUnit : IsUnit x ↔ sortT x.1.1 = 4 := Iff.rfl
@[simp] theorem out_isRule : IsRule x ↔ sortT x.1.1 = 5 := Iff.rfl
@[simp] theorem out_isEqAtom : IsEqAtom x ↔ sortT x.1.1 = 6 := Iff.rfl
@[simp] theorem out_isRelAtom : IsRelAtom x ↔ sortT x.1.1 = 7 := Iff.rfl
@[simp] theorem out_isPos : IsPos x ↔ sortT x.1.1 = 8 := Iff.rfl
@[simp] theorem out_isUniv : IsUniv x ↔ x.1.1 = tU := Iff.rfl
@[simp] theorem out_isAns : IsAns x ↔ x.1.1 = tAns := Iff.rfl
@[simp] theorem out_bit : Bit x y ↔ LinkL bit x.1 y.1 := Iff.rfl
@[simp] theorem out_declSym : DeclSym x y ↔ LinkL declSym x.1 y.1 := Iff.rfl
@[simp] theorem out_unitOf : UnitOf x y ↔ LinkL unitOf x.1 y.1 := Iff.rfl
@[simp] theorem out_headSym : HeadSym x y ↔ LinkL headSym x.1 y.1 := Iff.rfl
@[simp] theorem out_inBody : InBody x y ↔ LinkL inBody x.1 y.1 := Iff.rfl
@[simp] theorem out_eqLhs : EqLhs x y ↔ LinkL eqLhs x.1 y.1 := Iff.rfl
@[simp] theorem out_atomSym : AtomSym x y ↔ AtomSymL x.1 y.1 := Iff.rfl
@[simp] theorem out_posOf : PosOf x y ↔ LinkL posOf x.1 y.1 := Iff.rfl
@[simp] theorem out_posVar : PosVar x y ↔ PosVarL x.1 y.1 := Iff.rfl

theorem out_sortRel (i : Fin 9) : RelMap (Spec.sortRel i) ![x] ↔ sortT x.1.1 = i := by
  fin_cases i <;> exact Iff.rfl

theorem out_ext {x y : Out A} (h : x.1 = y.1) : x = y := Subtype.ext h

theorem pad_eq {t : Tag} {c c' : Fin 3 → A} (h : Pad t c) (h' : Pad t c')
    (he : ∀ j : Fin 3, (j : ℕ) < arT t → c j = c' j) : c = c' := by
  funext j
  by_cases hj : (j : ℕ) < arT t
  · exact he j hj
  · rw [h j (by omega), h' j (by omega)]

theorem link_unique {R : LinkR} {x y z : Tag × (Fin 3 → A)} (h1 : LinkL R x y)
    (h2 : LinkL R x z) : y = z := by
  obtain ⟨s, h1, e1⟩ := h1
  obtain ⟨s', h2, e2⟩ := h2
  rw [h1, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨e, rfl⟩ := h2
  exact Prod.ext e (e1.trans e2.symm)

theorem link_exists (hq : QsatWf A) {R : LinkR} (x : Out A) {t' : Tag} {s : SelT}
    (h : lk R x.1.1 = some (t', s)) : ∃ y : Out A, LinkL R x.1 y.1 :=
  ⟨⟨(t', selC s x.1.2), domL_lk hq h x.2⟩, s, h, rfl⟩

end Basic

/-! ### The order -/

/-- The key of the lexicographic order. -/
def keyL (x : Tag × (Fin 3 → A)) : Lex (ℕ × Lex (A × Lex (A × A))) :=
  toLex (x.1.ctorIdx, toLex (x.2 0, toLex (x.2 1, x.2 2)))

theorem ltL_iff (x y : Tag × (Fin 3 → A)) : LtL x y ↔ keyL x < keyL y := by
  simp only [LtL, keyL, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [he], h⟩
  · rintro (h | ⟨he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ctorIdx_inj he, h⟩

theorem keyL_inj {x y : Tag × (Fin 3 → A)} (h : keyL x = keyL y) : x = y := by
  simp only [keyL, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Prod.ext (ctorIdx_inj h1) ?_
  funext j
  fin_cases j <;> assumption

/-! ### Well-formedness -/

theorem firstVar_unique (hq : QsatWf A) {x y : A} (hx : FirstVar x) (hy : FirstVar y) : x = y := by
  by_contra hne
  rcases hq.total x y hx.1 hy.1 hne with h | h
  · exact hy.2 x hx.1 h
  · exact hx.2 y hy.1 h

theorem nextVar_unique (hq : QsatWf A) {x y z : A} (hy : NextVar x y) (hz : NextVar x z) :
    y = z := by
  by_contra hne
  rcases hq.total y z hy.1 hz.1 hne with h | h
  · exact hz.2.2 y hy.1 hy.2.1 h
  · exact hy.2.2 z hz.1 hz.2.1 h

open Classical in
/-- The number of variables quantified before `x`. -/
noncomputable def precCnt (x : A) : ℕ :=
  (Finset.univ.filter fun z : A => IsQVar z ∧ QPrec z x).card

theorem precCnt_lt (hq : QsatWf A) {z x : A} (h : QPrec z x) : precCnt z < precCnt x := by
  classical
  unfold precCnt
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.mpr ⟨z, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, hq.trans _ _ _ ha.2 h⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hq.isVar_of_prec _ _ h).1, h⟩
  · simp [hq.irrefl z]

theorem exists_min_prec (hq : QsatWf A) (P : A → Prop) (h : ∃ z, IsQVar z ∧ P z) :
    ∃ x, IsQVar x ∧ P x ∧ ∀ z, IsQVar z → P z → ¬ QPrec z x := by
  classical
  have hne : (Finset.univ.filter fun z : A => IsQVar z ∧ P z).Nonempty := by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by simpa using hz⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ precCnt hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨x, hx.1, hx.2, fun z hz hPz hzx => ?_⟩
  have := hmin z (by simpa using ⟨hz, hPz⟩)
  have := precCnt_lt hq hzx
  omega

theorem exists_firstVar (hq : QsatWf A) (h : ¬ NoVar A) : ∃ x : A, FirstVar x := by
  simp only [NoVar, not_forall, not_not] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, hx, -, hmin⟩ := exists_min_prec hq (fun _ => True) ⟨z, hz, trivial⟩
  exact ⟨x, hx, fun z hz => hmin z hz trivial⟩

theorem nextVar_or_last (hq : QsatWf A) {x : A} (hx : IsQVar x) :
    (∃ x', NextVar x x') ∨ LastVar x := by
  by_cases h : ∃ z, IsQVar z ∧ QPrec x z
  · obtain ⟨x', hx', hpx', hmin⟩ := exists_min_prec hq (QPrec x) h
    exact Or.inl ⟨x', hx', hpx', fun z hz hxz hzx => hmin z hz hxz hzx⟩
  · push Not at h
    exact Or.inr ⟨hx, fun z hz hxz => h z hz hxz⟩

end FCProof

namespace FCProof

open Tag LinkR

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The element of tag `t` without coordinates. -/
noncomputable def cstE (t : Tag) (hq : t = tU ∨ QsatWf A) (h : vcond t (fun _ => mn A)) : Out A :=
  ⟨(t, fun _ => mn A), hq, h, fun _ _ => rfl⟩

theorem const_unique {x : Out A} (h : arT x.1.1 = 0) : x.1.2 = fun _ => mn A :=
  funext fun j => x.2.2.2 j (by omega)

theorem atomSymL_unique (hq : QsatWf A) {x y z : Out A} (h1 : AtomSymL x.1 y.1)
    (h2 : AtomSymL x.1 z.1) : y = z := by
  apply out_ext
  rcases h1 with h1 | ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with h2 | ⟨hx', h2⟩ | ⟨hx', h2⟩
  · exact link_unique h1 h2
  · obtain ⟨s, hs, -⟩ := h1; rw [lk_atomSym_special (Or.inl hx')] at hs; cases hs
  · obtain ⟨s, hs, -⟩ := h1; rw [lk_atomSym_special (Or.inr hx')] at hs; cases hs
  · obtain ⟨s, hs, -⟩ := h2; rw [lk_atomSym_special (Or.inl hx)] at hs; cases hs
  · rcases h1 with ⟨t1, f1, p1⟩ | ⟨t1, n1, p1⟩ <;> rcases h2 with ⟨t2, f2, p2⟩ | ⟨t2, n2, p2⟩
    · refine Prod.ext (t1.trans t2.symm) ?_
      exact pad_eq p1 p2 fun j hj => by
        have : j = 0 := by fin_cases j <;> simp_all [arT]
        subst this; exact firstVar_unique hq f1 f2
    · exact absurd f1.1 (n2 _)
    · exact absurd f2.1 (n1 _)
    · refine Prod.ext (t1.trans t2.symm) ?_
      exact pad_eq p1 p2 fun j hj => by simp [arT] at hj
  · rcases hx' with h | h <;> rw [hx] at h <;> cases h
  · obtain ⟨s, hs, -⟩ := h2; rw [lk_atomSym_special (Or.inr hx)] at hs; cases hs
  · rcases hx with h | h <;> rw [hx'] at h <;> cases h
  · rcases h1 with ⟨t1, f1, p1⟩ | ⟨t1, n1, p1⟩ <;> rcases h2 with ⟨t2, f2, p2⟩ | ⟨t2, n2, p2⟩
    · refine Prod.ext (t1.trans t2.symm) ?_
      exact pad_eq p1 p2 fun j hj => by
        have : j = 0 := by fin_cases j <;> simp_all [arT]
        subst this; exact nextVar_unique hq f1 f2
    · exact absurd f1.2.1 (n2.2 _ f1.1)
    · exact absurd f2.2.1 (n1.2 _ f2.1)
    · refine Prod.ext (t1.trans t2.symm) ?_
      exact pad_eq p1 p2 fun j hj => by simp [arT] at hj

theorem posVarL_unique {x y z : Out A} (h1 : PosVarL x.1 y.1) (h2 : PosVarL x.1 z.1) : y = z := by
  apply out_ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact link_unique h1 h2
  · obtain ⟨s, hs, -⟩ := h1
    rcases h2 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] at hs <;> cases hs
  · obtain ⟨s, hs, -⟩ := h2
    rcases h1 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] at hs <;> cases hs
  · rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · rcases h1 with ⟨e1, t1, p1⟩ | ⟨e1, t1, c1, p1⟩ <;>
        rcases h2 with ⟨e2, t2, p2⟩ | ⟨e2, t2, c2, p2⟩
      · exact Prod.ext (t1.trans t2.symm) (pad_eq p1 p2 fun j hj => by simp [arT] at hj)
      · exact absurd e1 e2
      · exact absurd e2 e1
      · refine Prod.ext (t1.trans t2.symm) (pad_eq p1 p2 fun j hj => ?_)
        have : j = 0 := by fin_cases j <;> simp_all [arT]
        subst this; rw [c1, c2]
    · rw [hx] at hx'; cases hx'
    · rw [hx] at hx'; cases hx'
    · rcases h1 with ⟨e1, t1, p1⟩ | ⟨e1, t1, c1, p1⟩ <;>
        rcases h2 with ⟨e2, t2, p2⟩ | ⟨e2, t2, c2, p2⟩
      · exact Prod.ext (t1.trans t2.symm) (pad_eq p1 p2 fun j hj => by simp [arT] at hj)
      · exact absurd e1 e2
      · exact absurd e2 e1
      · refine Prod.ext (t1.trans t2.symm) (pad_eq p1 p2 fun j hj => ?_)
        have : j = 0 := by fin_cases j <;> simp_all [arT]
        subst this; rw [c1, c2]

end FCProof

namespace FCProof

open Tag LinkR

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem bit_inj_var {t1 t2 t' : Tag} {s1 s2 : SelT} (h1 : lk bit t1 = some (t', s1))
    (h2 : lk bit t2 = some (t', s2)) (hs : sortT t1 = sortT t2) : t1 = t2 ∧ s1 = s2 := by
  cases t1 <;> cases t2 <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
    first
      | (obtain ⟨rfl, rfl⟩ := h1; obtain ⟨h, rfl⟩ := h2
         first | exact ⟨rfl, rfl⟩ | (exfalso; revert hs; decide) | cases h)
      | (exfalso; revert hs; decide)

theorem lk_bit_sel {t t' : Tag} {s : SelT} (h : lk bit t = some (t', s)) :
    ∀ j : Fin 3, (j : ℕ) < arT t → s j = some j := by
  cases t <;> simp only [lk, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> decide

theorem out_wf (hq : QsatWf A) : WF (Out A) := by
  have hlt : ∀ x y : Out A, Lt x y ↔ keyL x.1 < keyL y.1 := fun x y => ltL_iff _ _
  refine
    { irrefl := fun a h => lt_irrefl _ ((hlt a a).mp h)
      trans := fun a b c h1 h2 => (hlt a c).mpr (((hlt a b).mp h1).trans ((hlt b c).mp h2))
      total := fun a b => ?_
      sorts_ex := fun a => ⟨sortT a.1.1, (out_sortRel _).mpr rfl⟩
      sorts_uniq := fun a i j hij ⟨h1, h2⟩ => by
        rw [out_sortRel] at h1 h2; rw [← h1, ← h2] at hij; exact lt_irrefl _ hij
      univ_ex := ⟨cstE tU (Or.inl rfl) trivial, rfl, fun y hy => out_ext (Prod.ext hy
        (const_unique (by rw [out_isUniv.mp hy]; rfl)))⟩
      univ_var := fun x hx => by simp only [out_isUniv] at hx; simp [hx, sortT]
      ans_ex := ⟨cstE tAns (Or.inr hq) trivial, rfl, fun y hy => out_ext (Prod.ext hy
        (const_unique (by rw [out_isAns.mp hy]; rfl)))⟩
      ans_sym := fun x hx => by simp only [out_isAns] at hx; simp [hx, sortT]
      typ_bit := fun x y ⟨s, h, _⟩ => by
        have := lk_sort_bit h; simp only [out_isVar, out_isSym, out_isBitPos]; exact this
      typ_declSym := fun x y ⟨s, h, _⟩ => lk_sort_declSym h
      typ_unitOf := fun x y ⟨s, h, _⟩ => lk_sort_unitOf h
      typ_headSym := fun x y ⟨s, h, _⟩ => lk_sort_headSym h
      typ_inBody := fun x y ⟨s, h, _⟩ => lk_sort_inBody h
      typ_eqLhs := fun x y ⟨s, h, _⟩ => lk_sort_eqLhs h
      typ_atomSym := fun x y h => ?_
      typ_posOf := fun x y ⟨s, h, _⟩ => lk_sort_posOf h
      typ_posVar := fun x y h => ?_
      fun_declSym := fun x hx => ?_
      fun_unitOf := fun x hx => ?_
      fun_headSym := fun x hx => ?_
      fun_inBody := fun x hx => ?_
      fun_eqLhs := fun x hx => ?_
      fun_atomSym := fun x hx => ?_
      fun_posOf := fun x hx => ?_
      pos_var := fun p o hp ho => ?_
      pos_uniq := fun p v v' h1 h2 => posVarL_unique h1 h2
      unit_eq := fun p e o h1 h2 => ?_
      unit_novar := fun p e v h1 h2 => ?_
      names := fun x y hxy hne => ?_ }
  · rcases lt_trichotomy (keyL a.1) (keyL b.1) with h | h | h
    · exact Or.inr (Or.inl ((hlt a b).mpr h))
    · exact Or.inl (out_ext (keyL_inj h))
    · exact Or.inr (Or.inr ((hlt b a).mpr h))
  · simp only [out_atomSym, AtomSymL] at h
    rcases h with ⟨s, h, -⟩ | ⟨hx, h⟩ | ⟨hx, h⟩
    · exact lk_sort_atomSym h
    · simp only [out_isRelAtom, out_isSym, hx]
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
    · simp only [out_isRelAtom, out_isSym]
      rcases hx with hx | hx <;> rw [hx] <;> rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  · simp only [out_posVar, PosVarL] at h
    rcases h with ⟨s, h, -⟩ | ⟨hx, h⟩ | ⟨hx, h⟩
    · exact lk_sort_posVar h
    · simp only [out_isPos, out_isVar, hx]
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide
    · simp only [out_isPos, out_isVar, hx]
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide
  · obtain ⟨t', s, h⟩ := lk_some_declSym hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · obtain ⟨t', s, h⟩ := lk_some_unitOf hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · obtain ⟨t', s, h⟩ := lk_some_headSym hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · obtain ⟨t', s, h⟩ := lk_some_inBody hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · obtain ⟨t', s, h⟩ := lk_some_eqLhs hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · have hex : ∃ y : Out A, AtomSymL x.1 y.1 := by
      rcases lk_atomSym_cases hx with ⟨t', s, h⟩ | hx'
      · obtain ⟨y, hy⟩ := link_exists hq x h
        exact ⟨y, Or.inl hy⟩
      · have hvx : x.1.1 = tN0 ∨ x.1.1 = tN1 → IsQVar (x.1.2 0) := by
          rintro (h | h)
          · have := x.2.2.1; rw [h] at this; exact this
          · have := x.2.2.1; rw [h] at this; exact this.1
        rcases hx' with h1 | hN
        · by_cases hn : NoVar A
          · exact ⟨cstE tM (Or.inr hq) trivial, Or.inr (Or.inl ⟨h1, Or.inr ⟨rfl, hn, fun _ _ => rfl⟩⟩)⟩
          · obtain ⟨x0, hx0⟩ := exists_firstVar hq hn
            refine ⟨⟨(tS, ![x0, mn A, mn A]), Or.inr hq, hx0.1, ?_⟩,
              Or.inr (Or.inl ⟨h1, Or.inl ⟨rfl, hx0, ?_⟩⟩)⟩ <;>
            · intro j hj; fin_cases j <;> simp_all [arT]
        · rcases nextVar_or_last hq (hvx hN) with ⟨x', hx'⟩ | hl
          · refine ⟨⟨(tS, ![x', mn A, mn A]), Or.inr hq, hx'.1, ?_⟩,
              Or.inr (Or.inr ⟨hN, Or.inl ⟨rfl, hx', ?_⟩⟩)⟩ <;>
            · intro j hj; fin_cases j <;> simp_all [arT]
          · exact ⟨cstE tM (Or.inr hq) trivial, Or.inr (Or.inr ⟨hN, Or.inr ⟨rfl, hl, fun _ _ => rfl⟩⟩)⟩
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, hy, fun z hz => atomSymL_unique hq hz hy⟩
  · obtain ⟨t', s, h⟩ := lk_some_posOf hx
    obtain ⟨y, hy⟩ := link_exists hq x h
    exact ⟨y, hy, fun z hz => out_ext (link_unique hz hy)⟩
  · simp only [out_posOf] at hp
    obtain ⟨s, hs, ho'⟩ := hp
    have hso : sortT o.1.1 = 5 ∨ sortT o.1.1 = 7 := by
      simpa only [out_isRule, out_isRelAtom] using ho
    rcases lk_posVar_cases hs hso with ⟨t'', s', h⟩ | hN
    · obtain ⟨y, hy⟩ := link_exists hq p h
      exact ⟨y, Or.inl hy⟩
    · have hv : IsQVar (p.1.2 1) := by
        rcases hN with h | h <;> have := p.2.2.1 <;> rw [h] at this
        · exact this.2
        · exact this.2
      by_cases he : p.1.2 0 = p.1.2 1
      · rcases hN with h | h
        · exact ⟨cstE tY0 (Or.inr hq) trivial, Or.inr (Or.inl ⟨h, Or.inl ⟨he, rfl, fun _ _ => rfl⟩⟩)⟩
        · exact ⟨cstE tY1 (Or.inr hq) trivial, Or.inr (Or.inr ⟨h, Or.inl ⟨he, rfl, fun _ _ => rfl⟩⟩)⟩
      · have hpad : Pad tX ![p.1.2 1, mn A, mn A] := by
          intro j hj; fin_cases j <;> simp_all [arT]
        rcases hN with h | h
        · exact ⟨⟨(tX, ![p.1.2 1, mn A, mn A]), Or.inr hq, hv, hpad⟩,
            Or.inr (Or.inl ⟨h, Or.inr ⟨he, rfl, rfl, hpad⟩⟩)⟩
        · exact ⟨⟨(tX, ![p.1.2 1, mn A, mn A]), Or.inr hq, hv, hpad⟩,
            Or.inr (Or.inr ⟨h, Or.inr ⟨he, rfl, rfl, hpad⟩⟩)⟩
  · simp only [out_unitOf, out_posOf] at h1 h2
    obtain ⟨s, h1, -⟩ := h1
    obtain ⟨s', h2, -⟩ := h2
    rcases lk_unitOf_target h1 with h | h | h <;> rw [h] at h2 <;> cases h2
  · simp only [out_unitOf, out_posVar, PosVarL] at h1 h2
    obtain ⟨s, h1, -⟩ := h1
    rcases lk_unitOf_target h1 with h | h | h <;>
      rcases h2 with ⟨s', h2, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [h] at * <;> simp_all [lk]
  · -- names: the bit position of `x`
    have hs : sortT x.1.1 = 0 ∨ sortT x.1.1 = 1 := by
      rcases hxy with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (out_isVar.mp h)
      · exact Or.inr (out_isSym.mp h)
    obtain ⟨t', s, h⟩ := lk_some_bit hs
    obtain ⟨b, hb⟩ := link_exists hq x h
    refine ⟨b, fun hiff => hne ?_⟩
    have hyb : LinkL bit y.1 b.1 := (out_bit (x := y) (y := b)).mp (hiff.mp hb)
    obtain ⟨s1, h1, e1⟩ := hb
    obtain ⟨s2, h2, e2⟩ := hyb
    have hsort : sortT x.1.1 = sortT y.1.1 := by
      rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [out_isVar, out_isSym] at h h' <;> rw [h, h']
    obtain ⟨ht, rfl⟩ := bit_inj_var h1 h2 hsort
    apply out_ext
    refine Prod.ext ht (pad_eq (ht ▸ x.2.2.2) y.2.2.2 fun j hj => ?_)
    have hsel := lk_bit_sel h1 j (ht ▸ hj)
    have e3 := congrFun (e1.symm.trans e2) j
    simp only [selC, hsel] at e3
    exact e3

end FCProof
