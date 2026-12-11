import Proof.Hard.Yes8

/-!
# Hardness, part 20: product facts of gadget facts, and `Hom → SProd`
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The constraints give the relation of `J` on a rectangle. -/
theorem jrel_of_rect (_hlin : Lin A) {τ' : (A → Prop) → (A → Prop) → A × Bool} (hc : Cons τ')
    {σ : SK} {p p' : A} (hsym : symCond σ p p') {x1 y1 x2 y2 : A → Prop} (h1 : Pos WTDig x1)
    (h2 : Pos WTDig y1) (h3 : Pos WTDig x2) (h4 : Pos WTDig y2)
    (hr : Rect σ p p' x1 y1 x2 y2) :
    jrel σ (τ' x1 y1).2 (τ' x2 y2).2 p (τ' x1 y1).1 (τ' x2 y2).1 := by
  cases σ with
  | T => trivial
  | S => obtain ⟨hx, hy⟩ := back_S h1 h2 hr; exact (hc x1 y1 h1 h2).2.1 hx hy
  | EL => exact (hc x1 y1 h1 h2).2.2.1 (back_EL h1 hr)
  | ER => exact (hc x1 y1 h1 h2).2.2.2.1 (back_ER hr)
  | TR => obtain ⟨hx, hy⟩ := back_TR hr; exact (hc x1 y1 h1 h2).2.2.2.2.1 hx hy
  | F => obtain ⟨hx, hy⟩ := back_F h1 h2 hsym hr; exact (hc x1 y1 h1 h2).2.2.2.2.2.1 p hsym hx hy
  | R1 =>
    obtain ⟨hx, hy⟩ := back_R1 h2 hsym hr; exact (hc x1 y1 h1 h2).2.2.2.2.2.2.1 p hsym hx hy
  | R2 =>
    obtain ⟨hx2, hx1, hy⟩ := back_R2 h1 h2 hsym hr
    exact (hc x1 y1 h1 h2).2.2.2.2.2.2.2.1 p p' hsym hx2 hx1 hy
  | H =>
    obtain ⟨hcar, hyy⟩ := back_H h1 h3 h2 h4 hsym hr
    have : y2 = y1 := funext fun d => propext (hyy d).symm
    subst this
    exact (hc x1 y2 h1 h2).2.2.2.2.2.2.2.2.1 p x2 hcar h3
  | V =>
    obtain ⟨hxx, hcar⟩ := back_V h1 h3 h2 h4 hsym hr
    have : x2 = x1 := funext fun d => propext (hxx d).symm
    subst this
    exact (hc x2 y1 h1 h2).2.2.2.2.2.2.2.2.2.1 p y2 hcar h4
  | W =>
    obtain ⟨hfull, hx2e, hcar⟩ := back_W h3 h2 h4 hsym hr
    have : x2 = fun _ => False := funext fun d => propext ⟨fun h => hx2e d h, False.elim⟩
    subst this
    exact (hc x1 y1 h1 h2).2.2.2.2.2.2.2.2.2.2 p y2 hfull hcar h4

theorem SK.ar_eq_two {σ : SK} (h : (1 : Fin 2).1 < σ.ar) : σ.ar = 2 := by
  cases σ <;> simp [SK.ar] at h ⊢

/-- Bits of gadget facts. -/
def bX1 : OT → Bool
  | .fi _ b _ _ _ _ => b
  | _ => false
def bY1 : OT → Bool
  | .fi _ _ b _ _ _ => b
  | _ => false
def bX2 : OT → Bool
  | .fi _ _ _ b _ _ => b
  | _ => false
def bY2 : OT → Bool
  | .fi _ _ _ _ b _ => b
  | _ => false

section PFA

variable {F : Out A → Out A → Prop} (hPF : IsPF F)

/-- The cell given by a bit of the gadget facts of a product fact. -/
def CB (F : Out A → Out A → Prop) (bf : OT → Bool) : A → Prop := fun d =>
  WTDig d ∧ ∃ k f, Ex k ∧ k.1.2 0 = d ∧ F k f ∧ bf f.1.1 = true

theorem cb_pos (bf : OT → Bool) : Pos WTDig (CB F bf) := fun _ h => h.1

include hPF in
theorem cb_dec (bf : OT → Bool) {k f : Out A} (hk : Ex k) (hf : F k f) :
    @decide (CB F bf (k.1.2 0)) (Classical.propDecidable _) = bf f.1.1 := by
  have key : CB F bf (k.1.2 0) ↔ bf f.1.1 = true := by
    constructor
    · rintro ⟨-, k', f', hk', hk'd, hf', hb⟩
      have := ex_eq hk' hk hk'd
      subst this
      rw [hPF.2.2.1 k' f' f hf' hf] at hb
      exact hb
    · intro hb; exact ⟨ex_dig k hk, k, f, hk, rfl, hf, hb⟩
  cases hb : bf f.1.1
  · exact cdF (fun h => by rw [key.mp h] at hb; cases hb)
  · exact cdT (key.mpr hb)

variable {a0 : Out A} {σ : SK} (ha0 : QAtom a0) (hT0 : a0.1.1 = .qa σ) (hFa0 : F a0 a0)
include hPF ha0 hT0 hFa0

theorem caseA (hlin : Lin A) {τ' : (A → Prop) → (A → Prop) → A × Bool} (hc : Cons τ')
    (hnJ : ¬∃ k, Ex k ∧ ∃ f, F k f ∧ ∃ g1 g2, f.1.1 = .fj σ g1 g2) :
    ∃ c, CAtom c ∧ (∀ a, QAtom a → F a a → SameRel a c ∧ SameAr a c) ∧
      ∀ i, (∃ a n, QAtom a ∧ F a a ∧ Arg a i n) → Arg c i (hOf τ' (argvec F i)) := by
  have hfi : ∀ k f, Ex k → F k f → ∃ b1 b2 b3 b4 cs, f.1.1 = .fi σ b1 b2 b3 b4 cs := by
    intro k f hk hf
    rcases (fact_shape hPF ha0 hT0 hFa0 hk hf).1 with h | h
    · exact absurd ⟨k, hk, f, hf, h⟩ hnJ
    · exact h
  set X1 := CB F bX1
  set Y1 := CB F bY1
  set X2 := CB F bX2
  set Y2 := CB F bY2
  have hsym : symCond σ (a0.1.2 0) (a0.1.2 1) := by
    have := (condD_of a0).2; rw [hT0] at this; exact this
  have hle := SK.np_le σ
  have hnar : σ.np + σ.ar ≤ 3 := by cases σ <;> simp [SK.np, SK.ar]
  -- the product elements are cells
  have hargvec : ∀ q : Fin 2, q.1 < σ.ar → ∀ i : Out A, i.1.1 = .idx (posK q) →
      argvec F i = cellRel (if q = 0 then X1 else X2) (if q = 0 then Y1 else Y2) := by
    intro q hq i hi
    funext k n
    apply propext
    unfold argvec cellRel
    apply or_congr
    · apply and_congr_right
      intro hk
      obtain ⟨f, hf⟩ := hPF.2.1 k hk
      obtain ⟨b1, b2, b3, b4, cs, hT⟩ := hfi k f hk hf
      have e1 := cb_dec hPF bX1 hk hf
      have e2 := cb_dec hPF bY1 hk hf
      have e3 := cb_dec hPF bX2 hk hf
      have e4 := cb_dec hPF bY2 hk hf
      rw [hT] at e1 e2 e3 e4
      simp only [bX1, bY1, bX2, bY2] at e1 e2 e3 e4
      have hcell : (OT.num (NK.iv (decide ((if q = 0 then X1 else X2) (k.1.2 0)))
          (decide ((if q = 0 then Y1 else Y2) (k.1.2 0))))) =
          OT.num (if q = 0 then .iv b1 b2 else .iv b3 b4) := by
        split_ifs
        · show OT.num (NK.iv (@decide (X1 _) (Classical.propDecidable _))
            (@decide (Y1 _) (Classical.propDecidable _))) = _
          rw [e1, e2]
        · show OT.num (NK.iv (@decide (X2 _) (Classical.propDecidable _))
            (@decide (Y2 _) (Classical.propDecidable _))) = _
          rw [e3, e4]
      rw [hcell]
      constructor
      · rintro ⟨f', hf', hfn⟩
        rw [hPF.2.2.1 k f' f hf' hf, arg_iff, hi, hT] at hfn
        obtain ⟨p1, ν, o, hp1, hs, hn, -⟩ := argS_iff.mp hfn
        rw [posOf_posK] at hp1; cases hp1
        simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact hn
      · intro hn
        refine ⟨f, hf, ?_⟩
        rw [arg_iff, hi, hT]
        exact argS_iff.mpr ⟨q, _, none, posOf_posK q, by simp [argSpec, hq], hn, by simp⟩
    · exact argvec_q hPF ha0 hT0 hFa0 hi hq
  -- the rectangle
  have hrect : Rect σ (a0.1.2 0) (a0.1.2 1) X1 Y1 X2 Y2 := by
    intro d hd
    obtain ⟨f, hf⟩ := hPF.2.1 (exE d hd) (exE_ex d hd)
    obtain ⟨b1, b2, b3, b4, cs, hT⟩ := hfi _ f (exE_ex d hd) hf
    have hcond := (condD_of f).2
    rw [hT] at hcond
    obtain ⟨-, -, hv, hcs⟩ := hcond
    have hfo := pf_fact hPF ha0 hT0 hFa0 (exE_ex d hd) hf
    rw [factOf_iff] at hfo
    have hf0 : f.1.2 0 = d := hfo.2.2.trans (exE_param d hd)
    have hpar := (fact_shape hPF ha0 hT0 hFa0 (exE_ex d hd) hf).2
    have e1 := cb_dec hPF bX1 (exE_ex d hd) hf
    have e2 := cb_dec hPF bY1 (exE_ex d hd) hf
    have e3 := cb_dec hPF bX2 (exE_ex d hd) hf
    have e4 := cb_dec hPF bY2 (exE_ex d hd) hf
    rw [exE_param, hT] at e1 e2 e3 e4
    simp only [bX1, bY1, bX2, bY2] at e1 e2 e3 e4
    refine ⟨cs, ?_, ?_⟩
    · rw [hf0] at hcs
      refine (caseCond_congr (fun h => ?_) (fun h => ?_)).mp hcs
      · have := hpar 0 (by simp; omega); simpa using this
      · have := hpar 1 (by simp; omega); simpa using this
    · show valid σ (@decide (X1 d) (Classical.propDecidable _)) (@decide (Y1 d) (Classical.propDecidable _))
        (@decide (X2 d) (Classical.propDecidable _)) (@decide (Y2 d) (Classical.propDecidable _)) cs
      rw [e1, e2, e3, e4]; exact hv
  have hj := jrel_of_rect hlin hc hsym (cb_pos _) (cb_pos _) (cb_pos _) (cb_pos _) hrect
  -- the atom of `q'`
  set t1 := (τ' X1 Y1).1
  set t2 := (τ' X2 Y2).1
  set f1 := (τ' X1 Y1).2
  set f2 := if σ.ar = 2 then (τ' X2 Y2).2 else false
  let u : Fin 4 → A := fun k => if k.1 < σ.np then a0.1.2 k else if k.1 = σ.np then t1 else t2
  have hu0 : 1 ≤ σ.np → u 0 = a0.1.2 0 := fun h => by simp [u]; omega
  have hu1 : 2 ≤ σ.np → u 1 = a0.1.2 1 := fun h => by simp [u]; omega
  have hut1 : u (ix σ.np) = t1 := by
    have : ix σ.np = ⟨σ.np, by omega⟩ := by ext; simp [ix]; omega
    simp [u, this]
  have hut2 : σ.ar = 2 → u (ix (σ.np + 1)) = t2 := by
    intro har
    have : ix (σ.np + 1) = ⟨σ.np + 1, by omega⟩ := by ext; simp [ix]; omega
    simp [u, this]
  have htile : ∀ x y : A → Prop, Pos WTDig x → Pos WTDig y → WTTile (τ' x y).1 :=
    fun x y hx hy => (hc x y hx hy).1
  have ht1 : WTTile t1 := htile _ _ (cb_pos _) (cb_pos _)
  have ht2 : WTTile t2 := htile _ _ (cb_pos _) (cb_pos _)
  have hcc : caCond σ f1 f2 u := by
    refine ⟨(symCond_congr hu0 hu1).mpr hsym, hlin, by rw [hut1]; exact ht1,
      fun har => by rw [hut2 har]; exact ht2, ?_, fun har => by simp [f2, har]⟩
    have hj' := jrel_param (q := u 0) (fun h => (hu0 (by omega)).symm) hj
    by_cases har : σ.ar = 2
    · rw [hut1, hut2 har]
      simp only [f2, har, if_true]
      exact hj'
    · have h1 : σ.ar = 1 := by cases σ <;> simp_all [SK.ar]
      rw [hut1]
      exact (jrel_unary h1).mp hj'
  let c : Out A := mkE (.ca σ f1 f2) (tupN (σ.np + σ.ar) u)
    ⟨tupN_nrm _ _, (caCond_tupN σ f1 f2 u).mpr hcc⟩
  have hs0 : relSpec a0.1.1 = some (σ, 0) := by rw [hT0]; rfl
  have hsc : relSpec c.1.1 = some (σ, 0) := rfl
  have hctup : ∀ m : ℕ, m < σ.np + σ.ar → c.1.2 (ix m) = u (ix m) := by
    intro m hm
    show tupN (σ.np + σ.ar) u (ix m) = _
    rw [tupN_lt (by simp [ix]; try omega)]
  refine ⟨c, (catom_iff c).mpr trivial, fun a ha hFa => ?_, fun i hi => ?_⟩
  · rw [pf_q hPF ha0 hT0 hFa0 ha hFa]
    refine ⟨fun n => ?_, sameAr_of _ _ hs0 hsc⟩
    rw [rel_iff, rel_iff]
    refine relS_congr hs0 hsc (fun j hj => ?_) _ _
    rw [show 0 + j.1 = j.1 from by omega, hctup j.1 (by omega)]
    have : ix j.1 = j := by ext; simp [ix]; try omega
    simp [u, this, hj]
  · obtain ⟨a, n, ha, hFa, han⟩ := hi
    rw [pf_q hPF ha0 hT0 hFa0 ha hFa, arg_qa _ _ _ hT0] at han
    obtain ⟨⟨q, hq, hiq⟩, -⟩ := han
    rw [hargvec q hq i hiq]
    have hpx : Pos WTDig (if q = 0 then X1 else X2) := by split_ifs <;> exact cb_pos _
    have hpy : Pos WTDig (if q = 0 then Y1 else Y2) := by split_ifs <;> exact cb_pos _
    rw [hOf_cell τ' hpx hpy]
    have hT := htile _ _ hpx hpy
    unfold jvOf
    rw [dif_pos ⟨hlin, hT⟩]
    rw [arg_iff, hiq]
    have hq01 : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    refine argS_iff.mpr ⟨q, .jv (if q = 0 then f1 else f2), some (σ.np + q.1), posOf_posK q,
      by show argSpec (.ca σ f1 f2) q = _; simp [argSpec, hq], ?_, fun c' hc' => ?_⟩
    · show OT.num (.jv _) = _
      rcases hq01 with rfl | rfl
      · rw [if_pos rfl, if_pos rfl, if_pos rfl]
      · have har : σ.ar = 2 := SK.ar_eq_two hq
        have h10 : ¬((1 : Fin 2) = 0) := by decide
        rw [if_neg h10, if_neg h10, if_neg h10]
        have : f2 = (τ' X2 Y2).2 := if_pos har
        rw [this]
    · simp only [Option.some.injEq] at hc'
      subst hc'
      rw [jvE_tup, hctup _ (by omega)]
      rcases hq01 with rfl | rfl
      · rw [if_pos rfl, if_pos rfl, show σ.np + ((0 : Fin 2) : ℕ) = σ.np from rfl, hut1]
      · have har : σ.ar = 2 := SK.ar_eq_two hq
        have h10 : ¬((1 : Fin 2) = 0) := by decide
        rw [if_neg h10, if_neg h10, show σ.np + ((1 : Fin 2) : ℕ) = σ.np + 1 from rfl,
          hut2 har]

end PFA

/-- **A solution of the constraints gives a homomorphism from the product.** -/
theorem sprod_of_hom (hH : Hom A) : SProd (A := Out A) := by
  obtain ⟨hlin, τ', hc⟩ := hH
  refine ⟨hOf τ', fun F hPF => ?_, fun i ⟨n, hn⟩ => absurd hn (qhead_iff i n)⟩
  obtain ⟨a0, ha0, hFa0⟩ := hPF.2.2.2.1
  obtain ⟨σ, hT0⟩ : ∃ σ, a0.1.1 = .qa σ := by
    have := ha0; rw [qatom_iff] at this
    revert this; generalize a0.1.1 = τ; intro h; cases τ <;> simp [OT.isQA] at h
    exact ⟨_, rfl⟩
  by_cases hJ : ∃ k, Ex k ∧ ∃ f, F k f ∧ ∃ g1 g2, f.1.1 = .fj σ g1 g2
  · exact caseB hPF ha0 hT0 hFa0 τ' hJ
  · exact caseA hPF ha0 hT0 hFa0 hlin hc hJ

/-- **The produced structure is a yes-instance iff the constraints are satisfiable.** -/
theorem sYes_iff_hom : SYes (A := Out A) ↔ Hom A :=
  ⟨fun h => hom_of_sprod h.2.2.2.2,
    fun h => ⟨swf_out, slang_out, sfits_out, scont_out, sprod_of_hom h⟩⟩

end HYes
