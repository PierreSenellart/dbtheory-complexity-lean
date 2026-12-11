import Proof.DefAtoms

/-!
# First-order-friendly descriptions of the output data
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section FO

variable {A : Type} [Language.finsat.Structure A] (a0 : A)

/-- The graph of `aarg`, without the choice function. -/
def aargR (t : MT) (ak : AK) (ii : Fin 5 → A) (b q : A) (r : RK) (a : A) : Prop :=
  match ak with
  | .gX => r = .X ∧ a = b
  | .gW => r = .W ∧ a = b
  | .gY => r = .Y ∧ a = a0
  | .gY2 => r = .Y2 ∧ a = a0
  | .gZ => r = .Z ∧ a = a0
  | .gZ0 => r = .Z0 ∧ a = a0
  | .mT | .mSel2 => r = .X ∧ a = q
  | .mTc =>
    if t = .sAll then (q = ii 1 ∧ r = .Z ∧ a = a0) ∨ (¬ q = ii 1 ∧ r = .X ∧ a = q)
    else if t = .sEx then (q = ii 1 ∧ r = .Y ∧ a = a0) ∨ (¬ q = ii 1 ∧ r = .X ∧ a = q)
    else r = .X ∧ a = q
  | .mSel =>
    if t = .sEq ∨ t = .bNeq then (q = ii 2 ∧ r = .X ∧ a = ii 1) ∨ (¬ q = ii 2 ∧ r = .X ∧ a = q)
    else r = .X ∧ a = q
  | .mR =>
    if t = .bNeg then (HasArgAt (ii 0) q ∧ r = .X ∧ ArgG (ii 0) q a) ∨
      (¬ HasArgAt (ii 0) q ∧ r = .W ∧ a = q)
    else (HasArgAt (ii 0) q ∧ r = .X ∧ ArgG (ii 0) q a) ∨ (¬ HasArgAt (ii 0) q ∧ r = .X ∧ a = q)

theorem argSel_of_not {g q : A} (h : ¬ HasArgAt g q) : argSel g q = q := by
  classical
  unfold argSel; rw [dif_neg h]

theorem argG_iff_argSel (hwf : IsWF A) {g q a : A} (h : HasArgAt g q) :
    ArgG g q a ↔ argSel g q = a := by
  classical
  constructor
  · intro ha
    unfold argSel; rw [dif_pos h]
    exact hwf.arg_fun _ _ _ _ (Classical.choose_spec h) ha
  · rintro rfl
    unfold argSel; rw [dif_pos h]; exact Classical.choose_spec h

theorem aargR_iff (hwf : IsWF A) (t : MT) (ak : AK) (ii : Fin 5 → A) (b q : A) (r : RK) (a : A) :
    aargR a0 t ak ii b q r a ↔ aarg a0 t ak ii b q = (r, a) := by
  classical
  cases ak <;> simp only [aargR, aarg, Prod.mk.injEq]
  all_goals first
    | (constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩)
    | skip
  · split_ifs with h1 h2 h3 h4 <;> simp only [Prod.mk.injEq] <;> aesop
  · split_ifs with h1 h2 <;> simp only [Prod.mk.injEq] <;> aesop
  · by_cases hq : HasArgAt (ii 0) q
    · have := argG_iff_argSel hwf (a := a) hq
      split_ifs <;> simp only [Prod.mk.injEq] <;> aesop
    · have := argSel_of_not hq
      split_ifs <;> simp only [Prod.mk.injEq] <;> aesop


/-- The graph of `aext`. -/
def aextR (ak : AK) (r : RK) (a : A) : Prop :=
  (ak = .mSel ∧ r = .Y ∧ a = a0) ∨ (ak = .mSel2 ∧ r = .Y2 ∧ a = a0)

theorem aextR_iff (ak : AK) (r : RK) (a : A) : aextR a0 ak r a ↔ aext a0 ak = some (r, a) := by
  cases ak <;> simp [aextR, aext] <;> aesop

/-- The occurring variables, without the choice function. -/
def OccVR (t : MT) (ii : Fin 5 → A) (r : RK) (a : A) : Prop :=
  ∃ ak b, aex a0 t ak ii b ∧ ((∃ p, aargR a0 t ak ii b p r a) ∨ aextR a0 ak r a)

theorem occVR_iff (hwf : IsWF A) (t : MT) (ii : Fin 5 → A) (r : RK) (a : A) :
    OccVR a0 t ii r a ↔ OccV a0 t ii (r, a) := by
  simp only [OccVR, OccV, aargR_iff a0 hwf, aextR_iff]

theorem occV_one (ii : Fin 5 → A) (v : RK × A) : ¬ OccV a0 .one ii v := by
  rintro ⟨ak, b, ⟨hk, -⟩, -⟩
  simp [kinds] at hk

theorem occVR_one (ii : Fin 5 → A) (r : RK) (a : A) : ¬ OccVR a0 .one ii r a := by
  rintro ⟨ak, b, ⟨hk, -⟩, -⟩
  simp [kinds] at hk

theorem wf_of_mex {t : MT} {ii : Fin 5 → A} (hm : mex a0 t ii) (ht : t ≠ .one) : IsWF A := by
  cases t <;> first | exact absurd rfl ht | exact hm.1

theorem occVR_iff' (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii) (r : RK) (a : A) :
    OccVR a0 t ii r a ↔ OccV a0 t ii (r, a) := by
  by_cases ht : t = .one
  · subst ht; exact ⟨fun h => absurd h (occVR_one a0 ii r a), fun h => absurd h (occV_one a0 ii _)⟩
  · exact occVR_iff a0 (wf_of_mex a0 hm ht) t ii r a

/-- The domain condition of a `Good` atom. -/
def gdR (sk : SK) (w : Tup A) : Prop :=
  match sk with
  | .U => w 5 = a0 ∧ w 6 = a0 ∧ w 7 = a0 ∧ w 8 = a0 ∧ w 9 = a0
  | .T | .R => w 6 = a0 ∧ w 7 = a0 ∧ w 8 = a0 ∧ w 9 = a0
  | .Sel k => clex k (w 5) (w 6) (w 7) ∧ w 8 = a0 ∧ w 9 = a0

theorem gdTup_apply (ii : Fin 5 → A) (s : Sym A) (j : Fin 10) :
    gdTup ii a0 s j = if h : j.1 < 5 then ii ⟨j.1, h⟩ else
      if h' : j.1 < 8 then s.idx3 a0 ⟨j.1 - 5, by omega⟩ else a0 := rfl

theorem gdR_iff (sk : SK) (w : Tup A) :
    (∃ s : Sym A, symex s ∧ s.key = sk ∧ w = gdTup (ix w) a0 s) ↔ gdR a0 sk w := by
  constructor
  · rintro ⟨s, hs, rfl, hw⟩
    have h5 := congrFun hw 5; have h6 := congrFun hw 6; have h7 := congrFun hw 7
    have h8 := congrFun hw 8; have h9 := congrFun hw 9
    simp only [gdTup_apply] at h5 h6 h7 h8 h9
    clear hw
    cases s <;> simp_all [gdR, Sym.key, Sym.idx3, symex]
  · intro h
    have hw : ∀ s : Sym A, s.idx3 a0 0 = w 5 → s.idx3 a0 1 = w 6 → s.idx3 a0 2 = w 7 →
        w 8 = a0 → w 9 = a0 → w = gdTup (ix w) a0 s := by
      intro s h0 h1 h2 h8 h9
      funext j
      rcases j with ⟨j, hj⟩
      rw [gdTup_apply]
      split_ifs with c1 c2
      · rfl
      · obtain rfl | rfl | rfl : j = 5 ∨ j = 6 ∨ j = 7 := by simp only at c1 c2; omega
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
      · obtain rfl | rfl : j = 8 ∨ j = 9 := by simp only at c1 c2; omega
        · exact h8
        · exact h9
    cases sk with
    | U => exact ⟨.U, trivial, rfl, hw _ h.1.symm h.2.1.symm h.2.2.1.symm h.2.2.2.1 h.2.2.2.2⟩
    | T => exact ⟨.T (w 5), trivial, rfl, hw _ rfl h.1.symm h.2.1.symm h.2.2.1 h.2.2.2⟩
    | R => exact ⟨.R (w 5), trivial, rfl, hw _ rfl h.1.symm h.2.1.symm h.2.2.1 h.2.2.2⟩
    | Sel k => exact ⟨.Sel k (w 5) (w 6) (w 7), h.1, rfl, hw _ rfl rfl rfl h.2.1 h.2.2⟩

theorem tupI_eq_iff (w : Tup A) (x : A) :
    w = tupI (ix w) x a0 ↔ w 5 = x ∧ ∀ j : Fin 10, 6 ≤ j.1 → w j = a0 := by
  constructor
  · intro h
    refine ⟨by rw [h]; simp, fun j hj => ?_⟩
    rw [h]; simp only [tupI]; rw [dif_neg (by omega), if_neg (by omega)]
  · rintro ⟨h5, h⟩
    funext j
    simp only [tupI]
    split_ifs with c1 c2
    · rfl
    · rw [← h5]; congr 1; ext; simp [c2]
    · exact h j (by omega)

theorem tupI_a0_iff (w : Tup A) : w = tupI (ix w) a0 a0 ↔ ∀ j : Fin 10, 5 ≤ j.1 → w j = a0 := by
  rw [tupI_eq_iff]
  constructor
  · rintro ⟨h5, h⟩ j hj
    by_cases hj5 : j.1 = 5
    · rw [show j = 5 from Fin.ext hj5]; exact h5
    · exact h j (by omega)
  · intro h; exact ⟨h 5 (by decide), fun j hj => h j (by omega)⟩

theorem cTup_iff (w : Tup A) : w = cTup a0 ↔ ∀ j, w j = a0 :=
  ⟨fun h j => by rw [h]; rfl, fun h => funext h⟩

theorem slotTup_iff (w : Tup A) : w = slotTup (w 0) a0 ↔ ∀ j : Fin 10, 1 ≤ j.1 → w j = a0 := by
  constructor
  · intro h j hj; rw [h]; simp only [slotTup]; rw [if_neg (by omega)]
  · intro h; funext j; simp only [slotTup]
    split_ifs with c
    · rw [show j = 0 from Fin.ext c]
    · exact h j (by omega)

theorem ix_ne_ix2 (w : Tup A) :
    ix w ≠ ix2 w ↔ ∃ j : Fin 5, w ⟨j.1, by omega⟩ ≠ w ⟨j.1 + 5, by omega⟩ := by
  constructor
  · intro h; by_contra h'; push_neg at h'; exact h (funext h')
  · rintro ⟨j, hj⟩ h; exact hj (congrFun h j)

/-- The domain of the output, without the choice function. -/
def OutDomR : OT × Tup A → Prop
  | (.cq t, w) => t.isBig = false ∧ mex a0 t (ix w) ∧ ∀ j : Fin 10, 5 ≤ j.1 → w j = a0
  | (.big, w) => ∀ j, w j = a0
  | (.am t ak, w) => mex a0 t (ix w) ∧ aex a0 t ak (ix w) (w 5) ∧
      ∀ j : Fin 10, 6 ≤ j.1 → w j = a0
  | (.gd t sk, w) => t.isBig = false ∧ mex a0 t (ix w) ∧ gdR a0 sk w
  | (.gR t, w) | (.gV t, w) | (.pS1 t, w) | (.pS2 t, w) =>
      t.isBig = false ∧ mex a0 t (ix w) ∧ ∀ j : Fin 10, 5 ≤ j.1 → w j = a0
  | (.vS t r, w) => t.isBig = false ∧ mex a0 t (ix w) ∧ OccVR a0 t (ix w) r (w 5) ∧
      ∀ j : Fin 10, 6 ≤ j.1 → w j = a0
  | (.cl t t', w) => t.isBig = true ∧ t'.isBig = true ∧ mex a0 t (ix w) ∧ mex a0 t' (ix2 w) ∧
      (t ≠ t' ∨ ∃ j : Fin 5, w ⟨j.1, by omega⟩ ≠ w ⟨j.1 + 5, by omega⟩)
  | (.pB1 t, w) | (.pB2 t, w) => t.isBig = true ∧ mex a0 t (ix w) ∧
      ∀ j : Fin 10, 5 ≤ j.1 → w j = a0
  | (.vB t r, w) => t.isBig = true ∧ mex a0 t (ix w) ∧ OccVR a0 t (ix w) r (w 5) ∧
      ∀ j : Fin 10, 6 ≤ j.1 → w j = a0
  | (.slot, w) => ∀ j : Fin 10, 1 ≤ j.1 → w j = a0
  | (.extra, w) => ∀ j, w j = a0
  | (.nSym _, _) | (.nR, _) | (.nV, _) | (.nVar _ _, _) | (.nAl _, _) => True

theorem outDomR_iff (x : OT × Tup A) : OutDomR a0 x ↔ OutDom a0 x := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp only [OutDomR, OutDom, tupI_a0_iff, cTup_iff, slotTup_iff,
    ← gdR_iff, ix_ne_ix2] <;> simp only [tupI_eq_iff]
  case vS t r =>
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, (occVR_iff' a0 t _ h2 r _).mp h3, trivial, h4⟩,
      fun ⟨h1, h2, h3, _, h4⟩ => ⟨h1, h2, (occVR_iff' a0 t _ h2 r _).mpr h3, h4⟩⟩
  case vB t r =>
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, (occVR_iff' a0 t _ h2 r _).mp h3, trivial, h4⟩,
      fun ⟨h1, h2, h3, _, h4⟩ => ⟨h1, h2, (occVR_iff' a0 t _ h2 r _).mpr h3, h4⟩⟩
  case am t ak =>
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
  all_goals simp

end FO

end Proof
