import Proof.Scan

/-!
# The scanners of the automata are scanners

The scanner states of `Proof.ENFA` and `Proof.GNFA` satisfy `Proof.IsScanner`, with
the flag updates `Proof.eU`, `Proof.gU`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

/-- The flag update of an error scanner, read at position `e` with parameter `x`. -/
noncomputable def eU (s : ESc) (va : Fin 2 → A) (x : A) (e : A) (b m : Bool) (d : Dat) : Dat :=
  fun i => decide ((eUpd s d b m i).sem (asg2 va ![e, x]))

/-- The flag update of a vertical-check scanner. -/
noncomputable def gU (k : LK) (y : Bool) (va : Fin 2 → A) (x : A) (e : A) (b m : Bool) (d : Dat) :
    Dat :=
  fun i => decide ((gUpd k y d b m i).sem (asg2 va ![e, x]))

theorem sem_updG (u : Fin 4 → Gd V2) (d' : Dat) (va vs vt : Fin 2 → A) :
    (updG u d').sem (asg3 va vs vt) ↔ d' = fun i => decide ((u i).sem (asg2 va vs)) := by
  simp only [updG, sem_map, asg3_emb, sem, sem_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · simp [← h0]
    · simp [← h1]
    · simp [← h2]
    · simp [← h3]
  · rintro rfl
    simp

theorem vec_eq {v : Fin 2 → A} {e x : A} : v = ![e, x] ↔ v 0 = e ∧ v 1 = x := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext i; fin_cases i <;> simp [h0, h1]

/-- The maximum is unique. -/
theorem max_unique (hl : IsLinOrd (WTLe (A := A))) {e e' : A} (h : ∀ z, WTLe z e)
    (h' : ∀ z, WTLe z e') : e = e' := hl.2.2.1 _ _ (h' e) (h e')

theorem succ_unique (hl : IsLinOrd (WTLe (A := A))) {e e' e'' : A} (h : SuccW e e')
    (h' : SuccW e e'') : e' = e'' := by
  by_contra hne
  rcases hl.2.2.2 e' e'' with h1 | h1
  · exact h'.2 e' ⟨h.1, h1, fun h2 => hne (hl.2.2.1 _ _ h1 h2)⟩
  · exact h.2 e'' ⟨h'.1, h1, fun h2 => hne (hl.2.2.1 _ _ h2 h1)⟩

theorem succ_not_max (hl : IsLinOrd (WTLe (A := A))) {e e' : A} (h : SuccW e e') :
    ¬∀ z, WTLe z e := fun hm => h.1.2 (hm e')

theorem eNext_scan_a0 (s : ESc) (d : Dat) (ℓ : Lt) : eNext (.scan s d) ℓ .a0 = ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_h (s : ESc) (d : Dat) (ℓ : Lt) : eNext (.scan s d) ℓ .h = ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_f (s : ESc) (d : Dat) (ℓ : Lt) : eNext (.scan s d) ℓ .f = ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_fr (s : ESc) (d : Dat) (ℓ : Lt) : eNext (.scan s d) ℓ .fr = ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_acc (s : ESc) (d : Dat) (ℓ : Lt) :
    eNext (.scan s d) ℓ .acc = if s = .sl ∧ ℓ.isBlB = false then tt else ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_scan (s : ESc) (d : Dat) (ℓ : Lt) (s' : ESc) (d' : Dat) :
    eNext (.scan s d) ℓ (.scan s' d') = match ℓ with
      | .bl b m => if s = s' then
          and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX) (updG (eUpd s d b m) d')))
        else ff
      | _ => ff := by
  cases s <;> cases ℓ <;> rfl
theorem eNext_scan_out (s : ESc) (d : Dat) (ℓ : Lt) (s' : ESc) (d' : Dat) :
    eNext (.scan s d) ℓ (.out s' d') = match ℓ with
      | .bl b m => if s = s' then
          and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (eUpd s d b m) d')))
        else ff
      | _ => ff := by
  cases s <;> cases ℓ <;> rfl

theorem vec_self (v : Fin 2 → A) : ![v 0, v 1] = v := by
  funext i; fin_cases i <;> rfl

theorem eU_eq (s : ESc) (va vs : Fin 2 → A) (b m : Bool) (d : Dat) :
    eU s va (vs 1) (vs 0) b m d = fun i => decide ((eUpd s d b m i).sem (asg2 va vs)) := by
  unfold eU; rw [vec_self]

/-- **The steps of an error scanner**, on a block letter. -/
theorem eStep_scan_bl (va : Fin 2 → A) (s : ESc) (d : Dat) (vs : Fin 2 → A) (b m : Bool)
    (t : St A EQ) :
    t ∈ (ENFA va).step (.scan s d, vs) (.bl b m) ↔
      (t.1 = .scan s (eU s va (vs 1) (vs 0) b m d) ∧ (¬∀ z, WTLe z (vs 0)) ∧
            SuccW (vs 0) (t.2 0) ∧ t.2 1 = vs 1) ∨
          (t.1 = .out s (eU s va (vs 1) (vs 0) b m d) ∧ (∀ z, WTLe z (vs 0)) ∧
            t.2 0 = vs 0 ∧ t.2 1 = vs 1) := by
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩
  · simp [eNext_scan_a0, sem]
  · simp [eNext_scan_h, sem]
  · simp [eNext_scan_f, sem]
  · simp [eNext_scan_fr, sem]
  · rw [eNext_scan_acc]; simp [Lt.isBlB, sem]
  · rw [eNext_scan_scan]
    simp only [reduceCtorEq, false_and, or_false, EQ.scan.injEq]
    by_cases hs : s = s'
    · subst hs
      simp only [if_true, sem, sem_updG, asg3_s, asg3_t, true_and, eU_eq]
      constructor
      · rintro ⟨h1, h2, h3, rfl⟩; exact ⟨rfl, h1, h2, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h2, h3, h4, h1⟩
    · simp only [if_neg hs, sem, false_iff, not_and]
      intro h; exact absurd h.1.symm hs
  · rw [eNext_scan_out]
    simp only [reduceCtorEq, false_and, false_or, EQ.out.injEq]
    by_cases hs : s = s'
    · subst hs
      simp only [if_true, sem, sem_updG, asg3_s, asg3_t, true_and, eU_eq]
      constructor
      · rintro ⟨h1, h2, h3, rfl⟩; exact ⟨rfl, h1, h2, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h2, h3, h4, h1⟩
    · simp only [if_neg hs, sem, false_iff, not_and]
      intro h; exact absurd h.1.symm hs

/-- **The steps of an error scanner**, on another letter. -/
theorem eStep_scan_nbl (va : Fin 2 → A) (s : ESc) (d : Dat) (vs : Fin 2 → A) {ℓ : Lt}
    (hℓ : ¬ℓ.isBl) (t : St A EQ) :
    t ∈ (ENFA va).step (.scan s d, vs) ℓ ↔ s = .sl ∧ t.1 = .acc := by
  have hb : ℓ.isBlB = false := by cases ℓ <;> simp_all [Lt.isBl, Lt.isBlB]
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩
  · simp [eNext_scan_a0, sem]
  · simp [eNext_scan_h, sem]
  · simp [eNext_scan_f, sem]
  · simp [eNext_scan_fr, sem]
  · rw [eNext_scan_acc]
    by_cases h : s = .sl
    · simp [h, hb, sem]
    · simp [h, sem]
  · rw [eNext_scan_scan]
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp_all [sem, Lt.isBl]
  · rw [eNext_scan_out]
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp_all [sem, Lt.isBl]

theorem eSink (va : Fin 2 → A) (v : Fin 2 → A) : Sink (M := ENFA va) (.acc, v) := by
  intro ℓ
  ext ⟨q, vt⟩
  simp only [ENFA, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  cases ℓ <;> cases q <;> simp [eNext, sem]

/-- **The error scanners are scanners.** -/
theorem eScanner (hl : IsLinOrd (WTLe (A := A))) (va : Fin 2 → A) (s : ESc) (x elast : A)
    (hmax : ∀ z, WTLe z elast) :
    IsScanner (ENFA va) (fun e d => ((EQ.scan s d : EQ), ![e, x])) (fun d => (.out s d, ![elast, x]))
      (eU s va x) (fun t => t.1 = .acc) where
  fwd_succ e e' d b m hs hnm := by
    rw [eStep_scan_bl]
    left
    simp [hs, hnm]
  fwd_max e d b m hm := by
    rw [eStep_scan_bl]
    right
    simp [hm, max_unique hl hmax hm]
  inv_bl e d b m t ht := by
    rw [eStep_scan_bl] at ht
    obtain ⟨q, v⟩ := t
    rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨v 0, by simpa using h3, by simpa using h2, ?_⟩
      simp only at h1 h4
      simp only [h1, Prod.mk.injEq, true_and, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact vec_eq.mpr ⟨rfl, by simpa using h4⟩
    · right; left
      simp only at h1 h2 h3 h4
      refine ⟨by simpa using h2, ?_⟩
      simp only [h1, Prod.mk.injEq, true_and, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine vec_eq.mpr ⟨?_, by simpa using h4⟩
      rw [h3]; simpa using max_unique hl (by simpa using h2) hmax
  inv_other e d y t hy ht := ((eStep_scan_nbl va s d _ hy t).mp ht).2
  sink t ht := by obtain ⟨q, v⟩ := t; simp only at ht; subst ht; exact eSink va v
  not_acc e d := by simp

/-! ### Steps of the vertical checks -/

theorem gNext_x_bl (k : LK) (d : Dat) (b m : Bool) (q : GQ) :
    gNext k (.gx d) (.bl b m) q = match q with
      | .gx d' => and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX)
          (updG (gUpd k false d b m) d')))
      | .gm d' => and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (gUpd k false d b m) d')))
      | _ => ff := by
  cases q <;> rfl

theorem gNext_x_nbl (k : LK) (d : Dat) {ℓ : Lt} (hℓ : ¬ℓ.isBl) (q : GQ) :
    gNext k (.gx d) ℓ q = ff := by
  rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> first | exact absurd trivial hℓ | (cases q <;> rfl)

theorem gNext_y_bl (k : LK) (d : Dat) (b m : Bool) (q : GQ) :
    gNext k (.gy d) (.bl b m) q = match q with
      | .gy d' => and (not (maxW sE)) (and (succW sE tE) (and (eq tX sX)
          (updG (gUpd k true d b m) d')))
      | .gout d' => and (maxW sE) (and (eq tE sE) (and (eq tX sX) (updG (gUpd k true d b m) d')))
      | _ => ff := by
  cases q <;> rfl

theorem gNext_y_nbl (k : LK) (d : Dat) {ℓ : Lt} (hℓ : ¬ℓ.isBl) (q : GQ) :
    gNext k (.gy d) ℓ q = ff := by
  rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> first | exact absurd trivial hℓ | (cases q <;> rfl)

theorem gU_eq (k : LK) (y : Bool) (va vs : Fin 2 → A) (b m : Bool) (d : Dat) :
    gU k y va (vs 1) (vs 0) b m d = fun i => decide ((gUpd k y d b m i).sem (asg2 va vs)) := by
  unfold gU; rw [vec_self]

/-- **The scanners of the vertical checks are scanners.** -/
theorem gxScanner (hl : IsLinOrd (WTLe (A := A))) (k : LK) (va : Fin 2 → A) (x elast : A)
    (hmax : ∀ z, WTLe z elast) :
    IsScanner (GNFA k va) (fun e d => ((GQ.gx d : GQ), ![e, x])) (fun d => (.gm d, ![elast, x]))
      (gU k false va x) (fun _ => False) where
  fwd_succ e e' d b m hs hnm := by
    simp only [GNFA, Set.mem_setOf_eq, gNext_x_bl, sem, sem_updG]
    simp only [hs, hnm, not_false_eq_true, Matrix.cons_val_one, Matrix.cons_val_zero,
      asg3_s, asg3_t, true_and]
    rfl
  fwd_max e d b m hm := by
    simp only [GNFA, Set.mem_setOf_eq, gNext_x_bl, sem, sem_updG]
    simp only [hm, max_unique hl hmax hm, Matrix.cons_val_one, Matrix.cons_val_zero,
      asg3_s, asg3_t, true_and, implies_true]
    rfl
  inv_bl e d b m t ht := by
    obtain ⟨q, v⟩ := t
    simp only [GNFA, Set.mem_setOf_eq, gNext_x_bl] at ht
    rcases q with _ | d' | d' | _ | _ <;> simp only [sem] at ht
    · left
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨v 0, by simpa using h2, by simpa using h1, ?_⟩
      rw [sem_updG] at h4
      simp only [Prod.mk.injEq, GQ.gx.injEq]
      refine ⟨?_, vec_eq.mpr ⟨rfl, by simpa using h3⟩⟩
      rw [h4]; unfold gU; simp
    · right; left
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨by simpa using h1, ?_⟩
      rw [sem_updG] at h4
      simp only [Prod.mk.injEq, GQ.gm.injEq]
      refine ⟨?_, vec_eq.mpr ⟨?_, by simpa using h3⟩⟩
      · rw [h4]; unfold gU; simp
      · simp only [asg3_t, asg3_s] at h2
        rw [h2]; simpa using max_unique hl (by simpa using h1) hmax
  inv_other e d y t hy ht := by
    obtain ⟨q, v⟩ := t
    simp [GNFA, gNext_x_nbl k d hy, sem] at ht
  sink t ht := ht.elim
  not_acc e d := id

theorem gyScanner (hl : IsLinOrd (WTLe (A := A))) (k : LK) (va : Fin 2 → A) (x elast : A)
    (hmax : ∀ z, WTLe z elast) :
    IsScanner (GNFA k va) (fun e d => ((GQ.gy d : GQ), ![e, x])) (fun d => (.gout d, ![elast, x]))
      (gU k true va x) (fun _ => False) where
  fwd_succ e e' d b m hs hnm := by
    simp only [GNFA, Set.mem_setOf_eq, gNext_y_bl, sem, sem_updG]
    simp only [hs, hnm, not_false_eq_true, Matrix.cons_val_one, Matrix.cons_val_zero,
      asg3_s, asg3_t, true_and]
    rfl
  fwd_max e d b m hm := by
    simp only [GNFA, Set.mem_setOf_eq, gNext_y_bl, sem, sem_updG]
    simp only [hm, max_unique hl hmax hm, Matrix.cons_val_one, Matrix.cons_val_zero,
      asg3_s, asg3_t, true_and, implies_true]
    rfl
  inv_bl e d b m t ht := by
    obtain ⟨q, v⟩ := t
    simp only [GNFA, Set.mem_setOf_eq, gNext_y_bl] at ht
    rcases q with _ | d' | d' | d' | d' <;> simp only [sem] at ht
    · left
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨v 0, by simpa using h2, by simpa using h1, ?_⟩
      rw [sem_updG] at h4
      simp only [Prod.mk.injEq, GQ.gy.injEq]
      refine ⟨?_, vec_eq.mpr ⟨rfl, by simpa using h3⟩⟩
      rw [h4]; unfold gU; simp
    · right; left
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨by simpa using h1, ?_⟩
      rw [sem_updG] at h4
      simp only [Prod.mk.injEq, GQ.gout.injEq]
      refine ⟨?_, vec_eq.mpr ⟨?_, by simpa using h3⟩⟩
      · rw [h4]; unfold gU; simp
      · simp only [asg3_t, asg3_s] at h2
        rw [h2]; simpa using max_unique hl (by simpa using h1) hmax
  inv_other e d y t hy ht := by
    obtain ⟨q, v⟩ := t
    simp [GNFA, gNext_y_nbl k d hy, sem] at ht
  sink t ht := ht.elim
  not_acc e d := id

end Proof
