import Proof.FamK

/-!
# The automata of the interpreted structure

Elements of the interpreted structure, the steps of the automata it presents, and a
simulation lemma reading the acceptance of an atom as that of a semantic automaton.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Elements -/

variable (A) in
/-- The least element. -/
noncomputable def m0 : A := (Finite.exists_min (fun a : A => a)).choose

theorem m0_le (z : A) : m0 A ≤ z := (Finite.exists_min (fun a : A => a)).choose_spec z

theorem eq_m0 {x : A} (h : ∀ z, x ≤ z) : x = m0 A := le_antisymm (h _) (m0_le x)

/-- An optional coordinate. -/
noncomputable def cv (o : Option A) : A := o.getD (m0 A)

/-- The element with a given tag and coordinates. -/
def mkB (T : Tag) (a b : A) (h : DomP T a b) : B A :=
  ⟨(T, ![a, b]), (realize_dom T _).mpr h⟩

@[simp] theorem tg_mkB (T : Tag) (a b : A) (h) : tg (mkB T a b h) = T := rfl
@[simp] theorem c0_mkB (T : Tag) (a b : A) (h) : c0 (mkB T a b h) = a := rfl
@[simp] theorem c1_mkB (T : Tag) (a b : A) (h) : c1 (mkB T a b h) = b := rfl

theorem B_ext {x y : B A} (h1 : tg x = tg y) (h2 : c0 x = c0 y) (h3 : c1 x = c1 y) : x = y := by
  apply Subtype.ext
  apply Prod.ext h1
  funext i
  fin_cases i
  · exact h2
  · exact h3

theorem c1_st {x : B A} {s : ST} (h : tg x = .st s) : c1 x = m0 A := by
  have := dom_of x
  rw [h] at this
  exact eq_m0 this.2

theorem c1_ltr {x : B A} {l : LT} (h : tg x = .ltr l) : c1 x = m0 A := by
  have := dom_of x
  rw [h] at this
  exact eq_m0 this.2

/-! ### Steps -/

theorem stepA_iff (e s l r : B A) :
    StepA e s l r ↔ CMStateOf s e ∧ CMStateOf r e ∧ CMLetter l ∧ SStep s l r := by
  unfold StepA
  constructor
  · rintro ⟨hr, hl, t, hto, hts, htl, htt⟩
    obtain ⟨st, lt, a, ht, he, hsta, -⟩ := (transOf_iff t e).mp hto
    obtain ⟨st', lt', ht', hs, hc0⟩ := (transSrc_iff t s).mp hts
    obtain ⟨st'', lt'', ht'', hl', hc1⟩ := (transLetter_iff t l).mp htl
    obtain ⟨st3, lt3, rs, ht3, hr', hstep⟩ := (transTgt_iff t r).mp htt
    rw [ht] at ht' ht'' ht3
    cases ht'; cases ht''; cases ht3
    refine ⟨(stateOf_iff s e).mpr ⟨st, a, hs, he, hc0 ▸ hsta⟩, hr, hl, st, lt, rs, hs, hl', hr', ?_⟩
    rw [← hc0, ← hc1]
    exact hstep
  · rintro ⟨hs, hr, hl, st, lt, rs, hst, hlt, hrs, hstep⟩
    obtain ⟨st', a, hst', he, hsta⟩ := (stateOf_iff s e).mp hs
    rw [hst] at hst'
    cases hst'
    have hds := dom_of s
    have hdl := dom_of l
    rw [hst] at hds
    rw [hlt] at hdl
    let t : B A := mkB (.ent st lt) (c0 s) (c0 l) ⟨hds.1, hdl.1⟩
    refine ⟨hr, hl, t, ?_, ?_, ?_, ?_⟩
    · obtain ⟨rs', a', hrs', he', hrsa⟩ := (stateOf_iff r e).mp hr
      rw [he] at he'
      cases he'
      rw [hrs] at hrs'
      cases hrs'
      have hdr := dom_of r
      rw [hrs] at hdr
      exact (transOf_iff t e).mpr ⟨st, lt, a, rfl, he, hsta, rs, c0 r, c1 r, hdr.1, hdr.2, hstep,
        hrsa⟩
    · exact (transSrc_iff t s).mpr ⟨st, lt, rfl, hst, rfl⟩
    · exact (transLetter_iff t l).mpr ⟨st, lt, rfl, hlt, rfl⟩
    · exact (transTgt_iff t r).mpr ⟨st, lt, rs, rfl, hrs, hstep⟩

/-! ### Letters -/

theorem domL_of_valid (ℓ : FL A) (h : ℓ.Valid) : DomL (tagL ℓ) (cv (coL ℓ)) := by
  rcases ℓ with c | b | d | _
  · rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, c⟩ <;>
      simp_all [DomL, tagL, coL, tagC, coC, usesL, usesC, ValidLP, cv, FL.Valid, Ltr.Valid, m0_le]
  all_goals simp_all [DomL, tagL, coL, usesL, ValidLP, cv, FL.Valid, m0_le]

/-- The element of a letter. -/
noncomputable def ltrE (ℓ : FL A) (h : ℓ.Valid) : B A :=
  mkB (.ltr (tagL ℓ)) (cv (coL ℓ)) (m0 A) ⟨domL_of_valid ℓ h, m0_le⟩

/-- The letter of an element. -/
noncomputable def decLtr (x : B A) : FL A :=
  match tg x with
  | .ltr l => decL l (c0 x)
  | _ => .dd

theorem decL_tagL (ℓ : FL A) (a : A) : decL (tagL ℓ) ((coL ℓ).getD a) = ℓ := by
  rcases ℓ with c | b | d | _
  · rcases c <;> rfl
  all_goals rfl

theorem decLtr_ltrE (ℓ : FL A) (h : ℓ.Valid) : decLtr (ltrE ℓ h) = ℓ := by
  simp only [decLtr, ltrE, tg_mkB, c0_mkB, cv]
  exact decL_tagL ℓ _

theorem ltrE_decLtr (x : B A) (hx : CMLetter x) : ∃ h, ltrE (decLtr x) h = x := by
  obtain ⟨l, hl⟩ := (letter_iff x).mp hx
  have hd := dom_of x
  rw [hl] at hd
  obtain ⟨hdl, hmin⟩ := hd
  have hval : (decL l (c0 x)).Valid := by
    rcases l with c | b | _ | _
    · rcases c with _ | _ | r | ⟨b, c⟩ <;>
        simp_all [DomL, usesL, usesC, ValidLP, decL, decC, FL.Valid, Ltr.Valid]
    all_goals simp_all [DomL, usesL, ValidLP, decL, FL.Valid]
  have e : decLtr x = decL l (c0 x) := by simp [decLtr, hl]
  rw [e]
  refine ⟨hval, B_ext ?_ ?_ ?_⟩
  · simp only [ltrE, tg_mkB, hl]
    rcases l with c | b | _ | _
    · rcases c <;> rfl
    all_goals rfl
  · simp only [ltrE, c0_mkB, cv]
    rcases l with c | b | _ | _
    · rcases c with _ | _ | r | ⟨b, c⟩
      · simp only [decL, decC, tagL, coL, coC, Option.getD_none]
        simp only [DomL, usesL, usesC] at hdl
        exact (eq_m0 hdl).symm
      · simp only [decL, decC, tagL, coL, coC, Option.getD_none]
        simp only [DomL, usesL, usesC] at hdl
        exact (eq_m0 hdl).symm
      · rfl
      · rfl
    · simp only [decL, tagL, coL, Option.getD_none]
      simp only [DomL, usesL] at hdl
      exact (eq_m0 hdl).symm
    · rfl
    · simp only [decL, tagL, coL, Option.getD_none]
      simp only [DomL, usesL] at hdl
      exact (eq_m0 hdl).symm
  · simp only [ltrE, c1_mkB]
    exact (eq_m0 hmin).symm

/-! ### Simulation -/

section Sim

variable {Q : Type} (N : Aut Q (FL A)) (e : B A) (σ : Q → B A)
  (hst : ∀ x, CMStateOf x e ↔ ∃ q, σ q = x)
  (hstep : ∀ p q (x : B A), CMLetter x → (SStep (σ p) x (σ q) ↔ N.step p (decLtr x) q))
include hst hstep

theorem runA_sim : ∀ (w : List (B A)) (p : Q) (y : B A),
    RunA e (σ p) w y ↔ (∀ x ∈ w, CMLetter x) ∧ ∃ q, σ q = y ∧ N.Run p (w.map decLtr) q
  | [], p, y => by
    simp only [RunA, List.not_mem_nil, false_imp_iff, imp_true_iff, List.map_nil, Aut.Run,
      true_and]
    exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, h1, h2⟩ => h2 ▸ h1⟩
  | x :: w, p, y => by
    simp only [RunA, List.forall_mem_cons, List.map_cons, Aut.Run]
    constructor
    · rintro ⟨r, hs, hr⟩
      obtain ⟨-, hr', hx, hss⟩ := (stepA_iff e _ x r).mp hs
      obtain ⟨q', rfl⟩ := (hst r).mp hr'
      obtain ⟨hw, q, hq, hrun⟩ := (runA_sim w q' y).mp hr
      exact ⟨⟨hx, hw⟩, q, hq, q', (hstep p q' x hx).mp hss, hrun⟩
    · rintro ⟨⟨hx, hw⟩, q, hq, q', hs, hrun⟩
      refine ⟨σ q', (stepA_iff e _ x _).mpr ⟨(hst _).mpr ⟨p, rfl⟩, (hst _).mpr ⟨q', rfl⟩, hx,
        (hstep p q' x hx).mpr hs⟩, (runA_sim w q' y).mpr ⟨hw, q, hq, hrun⟩⟩

theorem accA_sim
    (hinit : ∀ q, (∃ x, CMInitOf x e ∧ CMInitState x (σ q)) ↔ N.init q)
    (hfin : ∀ q, (∃ x, CMFinalOf x e ∧ CMFinalState x (σ q)) ↔ N.final q) (w : List (B A)) :
    AccA e w ↔ (∀ x ∈ w, CMLetter x) ∧ N.Acc (w.map decLtr) := by
  constructor
  · rintro ⟨s, s', hs, hi, hs', hf, hr⟩
    obtain ⟨p, rfl⟩ := (hst s).mp hs
    obtain ⟨hw, q, rfl, hrun⟩ := (runA_sim N e σ hst hstep w p _).mp hr
    exact ⟨hw, p, q, (hinit p).mp hi, (hfin q).mp hf, hrun⟩
  · rintro ⟨hw, p, q, hp, hq, hrun⟩
    exact ⟨σ p, σ q, (hst _).mpr ⟨p, rfl⟩, (hinit p).mpr hp, (hst _).mpr ⟨q, rfl⟩,
      (hfin q).mpr hq, (runA_sim N e σ hst hstep w p _).mpr ⟨hw, q, rfl, hrun⟩⟩

end Sim

end Rd
