import Proof.ELang3

/-!
# The language of the vertical checks

A word accepted by `Proof.GNFA k va` is `c X u c Y` with two blocks `X`, `Y` and
exactly one row separator in `u`, and a condition depending on the kind `k`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

/-- The kind-dependent condition of a vertical check. -/
def GCond (k : LK) (va : Fin 2 → A) (x : A) (β β' : A → Bool × Bool) (u : List Lt) : Prop :=
  match k with
  | .d1 => .z1 ∉ u
  | .d2 => .z2 ∉ u
  | .tl => ((β x).2 = true ∧ ∃ e, (β' e).2 = true ∧ ¬WTVert x e) ∨ .z1 ∈ u
  | .dg => (β' (va 0)).1 = (β (va 0)).1 ∨ .z1 ∈ u

/-- The flags between the two blocks, after reading `u`. -/
def gmFold (d : Dat) (u : List Lt) : Dat := u.foldl gmUpd d

/-- No letter of `u` is refused between the two blocks. -/
def GmOk : Dat → List Lt → Prop
  | _, [] => True
  | d, ℓ :: u => gmOk d ℓ = true ∧ GmOk (gmUpd d ℓ) u

section Steps

variable (k : LK) (va : Fin 2 → A)

theorem gStep_g0 (v : Fin 2 → A) (ℓ : Lt) (t : St A GQ) :
    t ∈ (GNFA k va).step (.g0, v) ℓ ↔
      ℓ = .cel ∧ t.1 = .gx ![false, false, false, false] ∧ ∀ z, WTLe (t.2 0) z := by
  obtain ⟨q, vt⟩ := t
  simp only [GNFA, Set.mem_setOf_eq]
  rcases q with _ | d | d | d | d <;> cases ℓ <;> simp [gNext, sem]
  by_cases h : d = ![false, false, false, false] <;> simp [h, sem]

theorem gStep_gm (d : Dat) (v : Fin 2 → A) (ℓ : Lt) (t : St A GQ) :
    t ∈ (GNFA k va).step (.gm d, v) ℓ ↔
      (t.1 = .gm (gmUpd d ℓ) ∧ gmOk d ℓ = true ∧ t.2 = v) ∨
      (ℓ = .cel ∧ d 1 = true ∧ t.1 = .gy ![d 0, false, d 2, d 3] ∧ (∀ z, WTLe (t.2 0) z) ∧
        t.2 1 = v 1) := by
  obtain ⟨q, vt⟩ := t
  simp only [GNFA, Set.mem_setOf_eq]
  have hv : (vt 0 = v 0 ∧ vt 1 = v 1) ↔ vt = v := by
    constructor
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; simp
  rcases q with _ | d' | d' | d' | d'
  · cases ℓ <;> simp [gNext, sem]
  · cases ℓ <;> simp [gNext, sem]
  · simp only [gNext]
    by_cases h : d' = gmUpd d ℓ ∧ gmOk d ℓ = true
    · rw [if_pos h]
      simp only [sem, asg3_s, asg3_t, GQ.gm.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        and_false, or_false, h, true_and, Prod.mk.injEq]
      exact hv
    · rw [if_neg h]
      simp only [sem, false_iff, not_or, GQ.gm.injEq, reduceCtorEq, false_and, and_false,
        not_false_eq_true, and_true, Prod.mk.injEq]
      rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
  · rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [gNext, sem]
    by_cases h : d 1 = true ∧ d' = ![d 0, false, d 2, d 3]
    · obtain ⟨h1, rfl⟩ := h; simp [h1, sem]
    · rw [if_neg h]; simp only [sem, false_iff, not_and]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
  · cases ℓ <;> simp [gNext, sem]

theorem gSink (d : Dat) (v : Fin 2 → A) : Sink (M := GNFA k va) (.gout d, v) := by
  intro ℓ
  ext ⟨q, vt⟩
  simp only [GNFA, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  cases ℓ <;> cases q <;> simp [gNext, sem]

end Steps

theorem gmFold_cons (d : Dat) (ℓ : Lt) (u : List Lt) :
    gmFold d (ℓ :: u) = gmFold (gmUpd d ℓ) u := rfl

theorem gmUpd_bits (d : Dat) (ℓ : Lt) :
    gmUpd d ℓ 0 = d 0 ∧ gmUpd d ℓ 1 = (d 1 || decide (ℓ = .sep)) ∧
      gmUpd d ℓ 2 = (d 2 || decide (ℓ = .z1)) ∧ gmUpd d ℓ 3 = (d 3 || decide (ℓ = .z2)) := by
  cases ℓ <;> simp [gmUpd]

theorem gmFold_bits (u : List Lt) : ∀ d : Dat,
    gmFold d u 0 = d 0 ∧ gmFold d u 1 = (d 1 || decide (.sep ∈ u)) ∧
      gmFold d u 2 = (d 2 || decide (.z1 ∈ u)) ∧ gmFold d u 3 = (d 3 || decide (.z2 ∈ u)) := by
  induction u with
  | nil => intro d; simp [gmFold]
  | cons ℓ u ih =>
    intro d
    rw [gmFold_cons]
    obtain ⟨h0, h1, h2, h3⟩ := ih (gmUpd d ℓ)
    obtain ⟨g0, g1, g2, g3⟩ := gmUpd_bits d ℓ
    refine ⟨h0.trans g0, ?_, ?_, ?_⟩
    · rw [h1, g1]; by_cases h : ℓ = .sep
      · simp [h, List.mem_cons, Bool.or_assoc]
      · simp [h, Ne.symm h, List.mem_cons, Bool.or_assoc]
    · rw [h2, g2]; by_cases h : ℓ = .z1
      · simp [h, List.mem_cons, Bool.or_assoc]
      · simp [h, Ne.symm h, List.mem_cons, Bool.or_assoc]
    · rw [h3, g3]; by_cases h : ℓ = .z2
      · simp [h, List.mem_cons, Bool.or_assoc]
      · simp [h, Ne.symm h, List.mem_cons, Bool.or_assoc]

theorem gmOk_iff (u : List Lt) : ∀ d : Dat,
    GmOk d u ↔ (d 1 = true → .sep ∉ u) ∧ u.count .sep ≤ 1 := by
  induction u with
  | nil => intro d; simp [GmOk]
  | cons ℓ u ih =>
    intro d
    simp only [GmOk, ih]
    obtain ⟨-, g1, -, -⟩ := gmUpd_bits d ℓ
    rw [g1]
    by_cases h : ℓ = .sep
    · subst h
      cases hd : d 1
      · simp only [gmOk, hd, Bool.not_false, decide_true, Bool.or_true, forall_const, true_and,
          List.count_cons_self, Bool.false_eq_true, false_imp_iff]
        rw [← List.count_eq_zero]
        omega
      · simp [gmOk, hd]
    · have : gmOk d ℓ = true := by cases ℓ <;> simp_all [gmOk]
      simp [this, h, Ne.symm h, List.count_cons]

section

variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es) (hN : 0 < es.length)
  (k : LK) (va : Fin 2 → A)

include hl hes hN

theorem gst_eq (t : St A GQ) : t = (t.1, ![t.2 0, t.2 1]) := by
  obtain ⟨q, v⟩ := t
  simp only [Prod.mk.injEq, true_and]
  exact (vec_self v).symm

theorem gtgt_min_eq {t : St A GQ} (h : ∀ z, WTLe (t.2 0) z) :
    t = (t.1, ![es[0]'hN, t.2 1]) := by
  conv_lhs => rw [gst_eq hl hes hN t]
  rw [min_eq hl hes hN h]

/-- From the second block on. -/
theorem gy_run (x : A) (d : Dat) (w : List Lt) (t : St A GQ) (hf : gFinal k t.1 = true)
    (hr : Reach (GNFA k va) (.gy d, ![es[0]'hN, x]) w t) :
    ∃ β', w = blkw es β' ∧ gFinB k (foldU (gU k true va x) es β' d) = true := by
  have SC := gyScanner hl k va x _ (es_maxL hl hes hN)
  obtain ⟨β', w', hw, hw'⟩ := scan_inv hl hes SC 0 hN d w t hr id (by
    rintro e d' rfl; simp [gFinal] at hf)
  rw [reach_sink (gSink k va _ _)] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact ⟨β', by simpa using hw, by simpa [gFinal] using hf⟩

/-- Between the two blocks. -/
theorem gm_run (w : List Lt) : ∀ (d : Dat) (v : Fin 2 → A) (t : St A GQ),
    gFinal k t.1 = true → Reach (GNFA k va) (.gm d, v) w t →
      ∃ u w', w = u ++ .cel :: w' ∧ GmOk d u ∧ (gmFold d u) 1 = true ∧
        Reach (GNFA k va) (.gy ![gmFold d u 0, false, gmFold d u 2, gmFold d u 3],
          ![es[0]'hN, v 1]) w' t := by
  induction w with
  | nil =>
    intro d v t hf hr
    rw [reach_nil] at hr; subst hr; simp [gFinal] at hf
  | cons ℓ w ih =>
    intro d v t hf hr
    rw [reach_cons] at hr
    obtain ⟨s', hs', hr⟩ := hr
    rw [gStep_gm] at hs'
    rcases hs' with ⟨h1, h2, h3⟩ | ⟨rfl, h1, h2, h3, h4⟩
    · rw [gst_eq hl hes hN s', h1, h3, vec_self] at hr
      obtain ⟨u, w', rfl, hu, hu1, hr'⟩ := ih _ v t hf hr
      exact ⟨ℓ :: u, w', rfl, ⟨h2, hu⟩, hu1, hr'⟩
    · rw [gtgt_min_eq hl hes hN h3, h2, h4] at hr
      exact ⟨[], w, rfl, trivial, h1, hr⟩

theorem gm_fwd (u : List Lt) : ∀ (d : Dat) (v : Fin 2 → A), GmOk d u →
    Reach (GNFA k va) (.gm d, v) u (.gm (gmFold d u), v) := by
  induction u with
  | nil => intro d v _; simp [gmFold]
  | cons ℓ u ih =>
    intro d v ⟨h1, h2⟩
    refine reach_step ((gStep_gm k va d v ℓ (.gm (gmUpd d ℓ), v)).mpr (Or.inl ⟨rfl, h1, rfl⟩)) ?_
    exact ih _ v h2

theorem gx_bits (x : A) (β : A → Bool × Bool) :
    let d := foldU (gU k false va x) es β ![false, false, false, false]
    d 1 = false ∧ d 2 = false ∧ d 3 = false ∧ (k = .tl → d 0 = (β x).2) ∧
      (k = .dg → d 0 = (β (va 0)).1) := by
  intro d
  have k1 : ∀ k', foldU (gU k' false va x) es β ![false, false, false, false] 1 = false := by
    intro k'; rw [fold_keep (gU_keep va x k' false 1 (by intro b m d; cases k' <;> rfl))]; rfl
  have k2 : ∀ k', foldU (gU k' false va x) es β ![false, false, false, false] 2 = false := by
    intro k'; rw [fold_keep (gU_keep va x k' false 2 (by intro b m d; cases k' <;> rfl))]; rfl
  have k3 : ∀ k', foldU (gU k' false va x) es β ![false, false, false, false] 3 = false := by
    intro k'; rw [fold_keep (gU_keep va x k' false 3 (by intro b m d; cases k' <;> rfl))]; rfl
  refine ⟨k1 k, k2 k, k3 k, ?_, ?_⟩
  · rintro rfl
    show foldU (gU .tl false va x) es β _ 0 = _
    rw [fold_or (gU_tl0 va x)]
    simp [hes.mem]
  · rintro rfl
    show foldU (gU .dg false va x) es β _ 0 = _
    rw [fold_set (gU_dg0 va x) hes.nodup]
    simp [hes.mem]

theorem gy_fin (x : A) (β' : A → Bool × Bool) (d : Dat) (hd : d 1 = false) :
    gFinB k (foldU (gU k true va x) es β' d) = true ↔
      match k with
      | .d1 => d 2 = false
      | .d2 => d 3 = false
      | .tl => (d 0 = true ∧ ∃ e, (β' e).2 = true ∧ ¬WTVert x e) ∨ d 2 = true
      | .dg => (β' (va 0)).1 = d 0 ∨ d 2 = true := by
  have kp : ∀ k' (i : Fin 4), (∀ b m d, gUpd k' true d b m i = ofBool (d i)) →
      foldU (gU k' true va x) es β' d i = d i :=
    fun k' i hi => fold_keep (gU_keep va x k' true i hi) _ _ _
  cases k
  · simp only [gFinB]
    rw [kp .d1 2 (by intro b m d; rfl)]
    simp
  · simp only [gFinB]
    rw [kp .d2 3 (by intro b m d; rfl)]
    simp
  · simp only [gFinB]
    rw [kp .tl 0 (by intro b m d; rfl), kp .tl 2 (by intro b m d; rfl),
      fold_or (gU_tl1 va x), hd]
    simp [hes.mem]
  · simp only [gFinB]
    rw [kp .dg 2 (by intro b m d; rfl), fold_dg1 va x es hes.nodup, hd]
    simp [hes.mem]

/-- **The language of a vertical check.** -/
theorem mem_GNFA (w : List Lt) :
    w ∈ (GNFA k va).accepts ↔ ∃ β u β' x, w = .cel :: blkw es β ++ u ++ .cel :: blkw es β' ∧
      u.count .sep = 1 ∧ GCond k va x β β' u := by
  have SX := fun x => gxScanner hl k va x _ (es_maxL hl hes hN)
  have SY := fun x => gyScanner hl k va x _ (es_maxL hl hes hN)
  rw [mem_accepts_iff]
  constructor
  · rintro ⟨s, hs, t, hf, hr⟩
    simp only [GNFA, Set.mem_setOf_eq] at hs hf
    rw [gst_eq hl hes hN s, hs] at hr
    rcases w with _ | ⟨y, w1⟩
    · rw [reach_nil] at hr; subst hr; simp [gFinal] at hf
    rw [reach_cons] at hr
    obtain ⟨s1, hs1, hr⟩ := hr
    rw [gStep_g0] at hs1
    obtain ⟨rfl, h1, h2⟩ := hs1
    rw [gtgt_min_eq hl hes hN h2, h1] at hr
    set x := s1.2 1
    obtain ⟨β, w2, hw1, hw2⟩ := scan_inv hl hes (SX x) 0 hN _ w1 t hr id (by
      rintro e d' rfl; simp [gFinal] at hf)
    simp only [List.drop_zero] at hw1 hw2
    obtain ⟨u, w3, rfl, hu, hu1, hw3⟩ := gm_run hl hes hN k va w2 _ _ t hf hw2
    obtain ⟨β', rfl, hfin⟩ := gy_run hl hes hN k va x _ w3 t hf hw3
    obtain ⟨b1, b2, b3, btl, bdg⟩ := gx_bits hl hes hN k va x β
    set d := foldU (gU k false va x) es β ![false, false, false, false]
    obtain ⟨f0, f1, f2, f3⟩ := gmFold_bits u d
    have hsep : .sep ∈ u := by rw [f1, b1] at hu1; simpa using hu1
    have hcount : u.count .sep = 1 := by
      have := ((gmOk_iff u d).mp hu).2
      have := List.count_pos_iff.mpr hsep
      omega
    refine ⟨β, u, β', x, by rw [hw1]; simp, hcount, ?_⟩
    rw [gy_fin hl hes hN k va x β' _ (by simp)] at hfin
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons] at hfin
    rw [f0, f2, f3, b2, b3] at hfin
    cases k <;> simp only [GCond] <;> simp only [Bool.false_or, decide_eq_false_iff_not,
      decide_eq_true_eq] at hfin
    · exact hfin
    · exact hfin
    · rw [btl rfl] at hfin; exact hfin
    · rw [bdg rfl] at hfin; exact hfin
  · rintro ⟨β, u, β', x, rfl, hcount, hcond⟩
    obtain ⟨b1, b2, b3, btl, bdg⟩ := gx_bits hl hes hN k va x β
    set d := foldU (gU k false va x) es β ![false, false, false, false]
    obtain ⟨f0, f1, f2, f3⟩ := gmFold_bits u d
    have hsep : .sep ∈ u := List.count_pos_iff.mp (by omega)
    have hok : GmOk d u := (gmOk_iff u d).mpr ⟨fun h => by rw [b1] at h; simp at h, by omega⟩
    have hu1 : gmFold d u 1 = true := by rw [f1]; simp [hsep]
    let d' : Dat := ![gmFold d u 0, false, gmFold d u 2, gmFold d u 3]
    have hfin : gFinB k (foldU (gU k true va x) es β' d') = true := by
      rw [gy_fin hl hes hN k va x β' _ (by simp [d'])]
      simp only [d', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
      rw [f0, f2, f3, b2, b3]
      cases k <;> simp only [GCond] at hcond <;> simp only [Bool.false_or,
        decide_eq_false_iff_not, decide_eq_true_eq]
      · exact hcond
      · exact hcond
      · rw [btl rfl]; exact hcond
      · rw [bdg rfl]; exact hcond
    refine ⟨(.g0, ![es[0]'hN, x]), rfl, (.gout (foldU (gU k true va x) es β' d'),
      ![es[es.length - 1]'(by omega), x]), hfin, ?_⟩
    refine reach_step ((gStep_g0 k va _ _ (.gx ![false, false, false, false],
      ![es[0]'hN, x])).mpr ⟨rfl, rfl, es_min0 hl hes hN⟩) ?_
    have h1 := scan_fwd hl hes (SX x) β 0 hN ![false, false, false, false] (u ++ .cel :: blkw es β')
      _ (reach_trans (gm_fwd hl hes hN k va u d _ hok) (reach_step ((gStep_gm k va _ _ _
        (.gy d', ![es[0]'hN, x])).mpr (Or.inr ⟨rfl, hu1, rfl, es_min0 hl hes hN, rfl⟩))
        (by
          have := scan_fwd hl hes (SY x) β' 0 hN d' [] _ (reach_nil.mpr rfl)
          simpa using this)))
    simpa using h1

end

end Proof
