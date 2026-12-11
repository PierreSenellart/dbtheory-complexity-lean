import Proof.Cols

/-!
# Zero rows and comparisons at the weight vectors of interest
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The edge `e` is not covered by the vertex part of `u`. -/
def Unc (u : B q A → Bool) (e : Edge A) : Prop := xOf u e.hi = false ∧ xOf u e.lo = false

theorem lex_edges (e e' : Edge A) :
    (∃ v, ¬(v = e'.hi ∨ v = e'.lo) ∧ (v = e.hi ∨ v = e.lo) ∧
      ∀ v', v < v' → ((v' = e'.hi ∨ v' = e'.lo) ↔ (v' = e.hi ∨ v' = e.lo))) ↔ e' < e := by
  have h1 := e.lo_lt_hi
  have h2 := e'.lo_lt_hi
  rw [Edge.lt_iff]
  constructor
  · rintro ⟨v, hv1, hv2, hv3⟩
    push Not at hv1
    rcases hv2 with rfl | rfl
    · -- v = e.hi
      left
      rcases lt_trichotomy e'.hi e.hi with h | h | h
      · exact h
      · exact absurd h.symm hv1.1
      · have := (hv3 e'.hi h).mp (Or.inl rfl)
        rcases this with h' | h'
        · exact absurd h' h.ne'
        · exact absurd h' (h1.trans h).ne'
    · -- v = e.lo
      right
      have hhi := (hv3 e.hi h1).mpr (Or.inl rfl)
      have hhi' : e.hi = e'.hi := by
        rcases hhi with h | h
        · exact h
        · exfalso
          have hlt : e.lo < e'.hi := h1.trans (h ▸ h2)
          rcases (hv3 e'.hi hlt).mp (Or.inl rfl) with h' | h'
          · rw [h] at h'; exact absurd h' h2.ne'
          · exact absurd h' hlt.ne'
      refine ⟨hhi'.symm, ?_⟩
      rcases lt_trichotomy e'.lo e.lo with h | h | h
      · exact h
      · exact absurd h.symm hv1.2
      · exfalso
        rcases (hv3 e'.lo h).mp (Or.inr rfl) with h' | h'
        · rw [hhi'] at h'; exact absurd h' h2.ne
        · exact absurd h' h.ne'
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨e.hi, ?_, Or.inl rfl, fun v' hv' => ?_⟩
      · push Not; exact ⟨h.ne', (h2.trans h).ne'⟩
      · exact iff_of_false (by push Not; exact ⟨(h.trans hv').ne', (h2.trans (h.trans hv')).ne'⟩)
          (by push Not; exact ⟨hv'.ne', (h1.trans hv').ne'⟩)
    · refine ⟨e.lo, ?_, Or.inr rfl, fun v' hv' => ?_⟩
      · push Not; exact ⟨h ▸ h1.ne, h'.ne'⟩
      · rw [h]
        constructor
        · rintro (h3 | h3)
          · exact Or.inl h3
          · exact absurd (h3 ▸ hv') (lt_asymm h')
        · rintro (h3 | h3)
          · exact Or.inl h3
          · exact absurd (h3 ▸ hv') (lt_irrefl _)

variable [Finite A] [Nonempty A]

theorem ynz_one : Ynz (q := q) (A := A) (fun _ => true) :=
  ⟨0, Classical.arbitrary A, Classical.arbitrary A, rfl⟩

theorem zero_c (u : B q A → Bool) (hY : ¬Ynz u) (e : Edge A) : Zero u (cRow e) ↔ Unc u e := by
  unfold Zero Unc
  rw [hasOne_c]
  simp [hY]

theorem zero_o (u : B q A → Bool) (e : Edge A) : Zero u (oRow e) := not_hasOne_o u e
theorem zero_o2 (u : B q A → Bool) (e : Edge A) : Zero u (o2Row e) := not_hasOne_o2 u e
theorem zero_t (u : B q A → Bool) (hY : ¬Ynz u) : Zero u (tRow (q := q) (A := A)) := by
  unfold Zero; rw [hasOne_t]; tauto

theorem not_zero_c_one (e : Edge A) : ¬Zero (q := q) (fun _ => true) (cRow e) := by
  unfold Zero; rw [hasOne_c]; simp [xOf]

theorem zero_t_one : Zero (q := q) (A := A) (fun _ => true) tRow ↔ tFull q = false := by
  unfold Zero; rw [hasOne_t]; simp [ynz_one]

/-- The ranking function along the keys agrees with the shape of the row `T`. -/
def Cons (q p : Problem.Param) : Prop := ZF p ∧ (p = .maxAsc ↔ tFull q = false)

theorem cons_vp (q : Problem.Param) : Cons q (vp q) := by
  refine ⟨zf_vp q, ?_⟩
  cases q <;> simp [vp, tFull]

theorem pv_cc_one {p : Problem.Param} (hp : Cons q p) (e e' : Edge A) :
    PV p (fun _ => true) (cRow (q := q) e') (cRow e) ↔ e' < e := by
  obtain ⟨hz, ht⟩ := hp
  have hnz : ∀ e : Edge A, Spec.HasOne q (fun _ => true) (cRow e) :=
    fun e => not_not.mp (not_zero_c_one e)
  rcases hz with rfl | rfl | rfl
  · unfold PV Spec.AheadBy
    simp [hnz]
  · unfold PV Spec.AheadBy
    simp only [sumScore_c, vs_one, lt_self_iff_false, not_false_eq_true, true_and, false_or,
      klt_cc]
  · have key : ∀ e e' : Edge A,
        Spec.AheadBy q .lex (fun _ => true) (cRow (q := q) e') (cRow e) ↔ e' < e := by
      intro e e'
      unfold Spec.AheadBy
      rw [lexBefore_full _ _ _ (full_c e') (full_c e)]
      simp only [Spec.Wt, one_c_vx, and_true]
      exact lex_edges e e'
    unfold PV
    rw [key, key, klt_cc]
    constructor
    · rintro (h | ⟨-, h⟩) <;> exact h
    · intro h; exact Or.inl h

theorem pv_tc_one {p : Problem.Param} (hp : Cons q p) (e : Edge A) :
    PV p (fun _ => true) (tRow (q := q)) (cRow e) := by
  obtain ⟨hz, ht⟩ := hp
  by_cases hT : tFull q = true
  · have hp' : p ≠ .maxAsc := fun h => by simp [ht.mp h] at hT
    left
    rcases hz with rfl | rfl | rfl
    · exact absurd rfl hp'
    · unfold Spec.AheadBy
      rw [sumScore_t, sumScore_c, vs_one, if_pos hT]
      omega
    · unfold Spec.AheadBy
      rw [lexBefore_full _ _ _ (full_t hT) (full_c e)]
      refine ⟨e.hi, fun h => not_one_t_vx _ h.1, ⟨(one_c_vx e _).mpr (Or.inl rfl), rfl⟩,
        fun v' hv' => iff_of_false (fun h => not_one_t_vx _ h.1) ?_⟩
      rintro ⟨h, -⟩
      rcases (one_c_vx e v').mp h with h | h
      · exact hv'.ne' h
      · exact (e.lo_lt_hi.trans hv').ne' h
  · exact pv_zero_nonzero hz _ _ _ (zero_t_one.mpr (by simpa using hT)) (not_zero_c_one e)

theorem not_pv_ct_one {p : Problem.Param} (hp : Cons q p) (hT : tFull q = true) (e : Edge A) :
    ¬PV p (fun _ => true) (cRow e) (tRow (q := q)) := by
  have hpt := pv_tc_one hp e
  obtain ⟨hz, ht⟩ := hp
  have hp' : p ≠ .maxAsc := fun h => by simp [ht.mp h] at hT
  have hA : Spec.AheadBy q p (fun _ => true) (tRow (q := q)) (cRow e) := by
    rcases hpt with h | ⟨-, h⟩
    · exact h
    · exact absurd h (klt_tc e)
  rintro (h | ⟨h, -⟩)
  · rcases hz with rfl | rfl | rfl
    · exact hp' rfl
    · unfold Spec.AheadBy at h hA; omega
    · unfold Spec.AheadBy at h
      rw [lexBefore_full _ _ _ (full_c e) (full_t hT)] at h
      obtain ⟨v, -, hv, -⟩ := h
      exact not_one_t_vx _ hv.1
  · exact h hA

end Thm16
