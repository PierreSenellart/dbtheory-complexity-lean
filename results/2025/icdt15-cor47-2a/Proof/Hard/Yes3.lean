import Proof.Hard.Yes2

/-!
# Hardness, part 14: cells, rectangles and product facts
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The product element of a cell: the gadget value of its bits at each example. -/
def cellRel (x y : A → Prop) : Out A → Out A → Prop := fun k n =>
  (Ex k ∧ n.1.1 = .num (.iv (decide (x (k.1.2 0))) (decide (y (k.1.2 0))))) ∨
    (Num k ∧ k = n ∧ k.1.1 = .num .xv)

/-- Two cells lie in the rectangle of a symbol with given parameters. -/
def Rect (σ : SK) (p p' : A) (x1 y1 x2 y2 : A → Prop) : Prop :=
  ∀ d, WTDig d → ∃ cs, caseCond σ cs d p p' ∧
    valid σ (decide (x1 d)) (decide (y1 d)) (decide (x2 d)) (decide (y2 d)) cs

theorem ex_dig (k : Out A) (hk : Ex k) : WTDig (k.1.2 0) := by
  have := (condD_of k).2
  rw [ex_iff] at hk
  revert hk this; generalize k.1.1 = τ; intro hk h; cases τ <;> simp [OT.isEx] at hk
  exact h

theorem ex_tag (k : Out A) (hk : Ex k) : k.1.1 = .ex := by
  rw [ex_iff] at hk
  revert hk; generalize k.1.1 = τ; intro hk; cases τ <;> simp [OT.isEx] at hk; rfl

/-- The parameter tuple of an atom of `q`, for the gadget facts. -/
noncomputable def ptup (σ : SK) (d p p' : A) : Fin 4 → A := tupN (1 + σ.np) ![d, p, p', p]

theorem symCond_ptup (σ : SK) (d p p' : A) :
    symCond σ (ptup σ d p p' 1) (ptup σ d p p' 2) ↔ symCond σ p p' := by
  cases σ <;> simp [symCond, ptup, tupN, SK.np]

theorem caseCond_ptup (σ : SK) (cs : Fin 3) (d p p' : A) :
    caseCond σ cs (ptup σ d p p' 0) (ptup σ d p p' 1) (ptup σ d p p' 2) ↔ caseCond σ cs d p p' := by
  cases σ <;> simp [caseCond, ptup, tupN, SK.np]

/-- The case of a digit. -/
noncomputable def csOf (σ : SK) (p p' d : A) : Fin 3 :=
  if h : ∃ cs, caseCond σ cs d p p' then Classical.choose h else 0

theorem csOf_spec {σ : SK} {p p' d : A} (h : ∃ cs, caseCond σ cs d p p') :
    caseCond σ (csOf σ p p' d) d p p' := by
  rw [csOf, dif_pos h]; exact Classical.choose_spec h

/-- The gadget fact of a rectangle at an example. -/
def GFact (σ : SK) (p p' : A) (x1 y1 x2 y2 : A → Prop) (k f : Out A) : Prop :=
  f.1.1 = .fi σ (decide (x1 (k.1.2 0))) (decide (y1 (k.1.2 0))) (decide (x2 (k.1.2 0)))
    (decide (y2 (k.1.2 0))) (csOf σ p p' (k.1.2 0)) ∧ f.1.2 = ptup σ (k.1.2 0) p p'

theorem gfact_exists {σ : SK} {p p' : A} {x1 y1 x2 y2 : A → Prop} (hsym : symCond σ p p')
    (hr : Rect σ p p' x1 y1 x2 y2) (k : Out A) (hk : Ex k) :
    ∃ f : Out A, GFact σ p p' x1 y1 x2 y2 k f := by
  have hd := ex_dig k hk
  obtain ⟨cs, hcs, hv⟩ := hr _ hd
  have hcs' := csOf_spec ⟨cs, hcs⟩
  have hl := SK.np_le σ
  have huniq : csOf σ p p' (k.1.2 0) = cs := caseCond_unique hsym hcs' hcs
  refine ⟨mkE (.fi σ _ _ _ _ (csOf σ p p' (k.1.2 0))) (ptup σ (k.1.2 0) p p')
    ⟨tupN_nrm _ _, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · show WTDig (tupN _ _ 0); rw [tupN_lt (by omega)]; exact hd
  · exact (symCond_ptup σ _ p p').mpr hsym
  · rw [huniq]; exact hv
  · exact (caseCond_ptup σ _ _ p p').mpr hcs'

theorem gfact_fun {σ : SK} {p p' : A} {x1 y1 x2 y2 : A → Prop} {k f f' : Out A}
    (h : GFact σ p p' x1 y1 x2 y2 k f) (h' : GFact σ p p' x1 y1 x2 y2 k f') : f = f' :=
  Subtype.ext (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))

/-- The product fact of a rectangle. -/
def PF (a0 : Out A) (σ : SK) (p p' : A) (x1 y1 x2 y2 : A → Prop) : Out A → Out A → Prop :=
  fun k f => (k = a0 ∧ f = a0) ∨ (Ex k ∧ GFact σ p p' x1 y1 x2 y2 k f)

theorem qatom_not_ex (a : Out A) (ha : QAtom a) : ¬Ex a := by
  rw [qatom_iff] at ha; rw [ex_iff]
  revert ha; generalize a.1.1 = τ; intro ha; cases τ <;> simp_all [OT.isQA, OT.isEx]

theorem gfact_rel {σ : SK} {p p' : A} {x1 y1 x2 y2 : A → Prop} {k f : Out A}
    (h : GFact σ p p' x1 y1 x2 y2 k f) : relSpec f.1.1 = some (σ, 1) := by
  rw [h.1]; rfl

theorem isPF_PF {σ : SK} {p p' : A} {x1 y1 x2 y2 : A → Prop} (hsym : symCond σ p p')
    (hr : Rect σ p p' x1 y1 x2 y2) :
    IsPF (PF (qaE σ ![p, p', p, p] hsym) σ p p' x1 y1 x2 y2) := by
  set a0 := qaE σ ![p, p', p, p] hsym
  have ha0 : QAtom a0 := qaE_qatom _ _ _
  have hs0 : relSpec a0.1.1 = some (σ, 0) := rfl
  have hl := SK.np_le σ
  have hrel : ∀ k f, PF a0 σ p p' x1 y1 x2 y2 k f → SameRel f a0 := by
    rintro k f (⟨-, rfl⟩ | ⟨hk, hg⟩)
    · exact fun n => Iff.rfl
    · intro n
      rw [rel_iff, rel_iff]
      refine relS_congr (gfact_rel hg) hs0 (fun j hj => ?_) _ _
      rw [hg.2]
      show ptup σ (k.1.2 0) p p' (ix (1 + j.1)) = tupN σ.np ![p, p', p, p] (ix (0 + j.1))
      rw [ix_val]
      simp only [ptup]
      rw [tupN_lt (by simp [ix]; omega), tupN_lt hj]
      have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with h | h
      · have : j = 0 := Fin.ext h
        subst this; rfl
      · have : j = 1 := Fin.ext h
        subst this; rfl
  refine ⟨?_, fun e he => ?_, ?_, ⟨a0, ha0, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro k f (⟨rfl, rfl⟩ | ⟨hk, hg⟩)
    · exact Or.inr ⟨ha0, rfl⟩
    · refine Or.inl ⟨hk, ?_⟩
      rw [factOf_iff]
      refine ⟨by rw [hg.1]; trivial, ex_tag k hk, ?_⟩
      rw [hg.2]
      exact tupN_lt (by omega)
  · obtain ⟨f, hf⟩ := gfact_exists hsym hr e he
    exact ⟨f, Or.inr ⟨he, hf⟩⟩
  · rintro k f f' (⟨rfl, rfl⟩ | ⟨hk, hg⟩) (⟨h1, rfl⟩ | ⟨hk', hg'⟩)
    · rfl
    · exact absurd hk' (qatom_not_ex _ ha0)
    · exact absurd hk (h1 ▸ qatom_not_ex _ ha0)
    · exact gfact_fun hg hg'
  · rintro a a' ha ha' (⟨rfl, -⟩ | ⟨hk, -⟩) (⟨rfl, -⟩ | ⟨hk', -⟩)
    · rfl
    · exact absurd hk' (qatom_not_ex _ ha')
    · exact absurd hk (qatom_not_ex _ ha)
    · exact absurd hk (qatom_not_ex _ ha)
  · intro k f k' f' h h' n
    exact (hrel k f h n).trans (hrel k' f' h' n).symm

theorem eq_xvE (n : Out A) (h : n.1.1 = .num .xv) : n = xvE :=
  out_ext h (fun c hc => by rw [h] at hc; simp [OT.np, NK.np] at hc)

/-- The product elements of a rectangle's product fact are the cells. -/
theorem argvec_PF {σ : SK} {p p' : A} {x1 y1 x2 y2 : A → Prop} (hsym : symCond σ p p')
    (hr : Rect σ p p' x1 y1 x2 y2)
    (q : Fin 2) (hq : q.1 < σ.ar) (i : Out A) (hi : i.1.1 = .idx (posK q)) :
    argvec (PF (qaE σ ![p, p', p, p] hsym) σ p p' x1 y1 x2 y2) i =
      cellRel (if q = 0 then x1 else x2) (if q = 0 then y1 else y2) := by
  funext k n
  apply propext
  unfold argvec cellRel
  apply or_congr
  · apply and_congr_right
    intro hk
    constructor
    · rintro ⟨f, (⟨rfl, -⟩ | ⟨-, hg⟩), hf⟩
      · exact absurd hk (qatom_not_ex _ (qaE_qatom _ _ _))
      · rw [arg_iff, hi] at hf
        obtain ⟨p1, ν, o, hp1, hs, hn, -⟩ := argS_iff.mp hf
        rw [posOf_posK] at hp1
        cases hp1
        rw [hg.1] at hs
        simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [hn]
        split_ifs <;> rfl
    · intro hn
      obtain ⟨f, hg⟩ := gfact_exists hsym hr k hk
      refine ⟨f, Or.inr ⟨hk, hg⟩, ?_⟩
      rw [arg_iff, hi]
      refine argS_iff.mpr ⟨q, (if q = 0 then NK.iv (decide (x1 (k.1.2 0))) (decide (y1 (k.1.2 0)))
        else NK.iv (decide (x2 (k.1.2 0))) (decide (y2 (k.1.2 0)))), none, posOf_posK q,
        by rw [hg.1]; simp [argSpec, hq], ?_, by simp⟩
      rw [hn]
      split_ifs <;> rfl
  · apply and_congr_right
    intro _
    apply and_congr_right
    intro hkn
    subst hkn
    constructor
    · rintro ⟨a, ha, (⟨rfl, -⟩ | ⟨ha', -⟩), han⟩
      · rw [arg_qa _ _ _ (σ := σ) rfl] at han
        rw [han.2]; rfl
      · exact absurd ha' (qatom_not_ex _ ha)
    · intro hx
      refine ⟨qaE σ ![p, p', p, p] hsym, qaE_qatom _ _ _, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rw [arg_qa _ _ _ (σ := σ) rfl]
      exact ⟨⟨q, hq, hi⟩, eq_xvE k hx⟩

end HYes
