import Proof.Basic

/-!
# The reduction from 3-dimensional matching: correctness

The produced structure is well-formed, and it is a yes-instance of the repair problem
exactly when the source triple system has a 3-dimensional matching.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

/-- The cell of the element `a` of class `i`. -/
def C (i : Fin 3) (a : A) : interp.Map A := mk (cT i) (cst a)

/-- The point of the element `a` of class `i`. -/
def Pe (i : Fin 3) (a : A) : interp.Map A := mk (eT i) (cst a)

/-- The point holding a cell in the database. -/
def vp (c : interp.Map A) : interp.Map A := mk (vt c.1) c.2

omit [LinearOrder A] [Language.tripleSys.Structure A] in
@[simp] theorem C_eq_C {i j : Fin 3} {a b : A} : C i a = C j b ↔ i = j ∧ a = b := by
  simp [C, cT_inj, cst_inj]

/-! ### Cells and their values -/

theorem cell_vp {c : interp.Map A} (hc : Cell c) : Pt (vp c) ∧ Val c (vp c) := by
  obtain ⟨t, x, rfl⟩ := mk_cases c
  rw [cell_iff] at hc
  exact ⟨(pt_iff _ _).mpr (ptL_vt hc), (val_iff _ _ _ _).mpr (valL_vt hc)⟩

theorem val_eq_vp {c d : interp.Map A} (hc : Cell c) (hd : Pt d) (hv : Val c d) : d = vp c := by
  obtain ⟨t, x, rfl⟩ := mk_cases c
  obtain ⟨t', y, rfl⟩ := mk_cases d
  rw [cell_iff] at hc
  rw [val_iff] at hv
  obtain ⟨rfl, h0⟩ := valL_imp hv
  rw [pt_iff] at hd
  have hdx := (diag_iff x).mp (by
    cases t <;> simp_all [CellL])
  have hdy := (diag_iff y).mp (diag_of_ptL_vt hc hd)
  simp only [vp, mk_fst, mk_snd, mk_eq_mk, true_and]
  rw [hdx, hdy, h0]

/-- The cells, by kind. -/
theorem cell_cases {c : interp.Map A} (hc : Cell c) :
    (∃ i a, K i a ∧ c = C i a) ∨
      ∃ a, (c = mk .c1 (cst a) ∨ c = mk .c2 (cst a) ∨ c = mk .c3 (cst a)) := by
  obtain ⟨t, x, rfl⟩ := mk_cases c
  rw [cell_iff, cellL_iff] at hc
  rcases hc with ⟨i, rfl, hx, hk⟩ | ⟨ht, hx⟩
  · exact Or.inl ⟨i, x 0, hk, by rw [C, ← hx]⟩
  · refine Or.inr ⟨x 0, ?_⟩
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (by rw [← hx])
    · exact Or.inr (Or.inl (by rw [← hx]))
    · exact Or.inr (Or.inr (by rw [← hx]))

theorem cell_C {i : Fin 3} {a : A} (h : K i a) : Cell (C i a) := by
  rw [C, cell_iff, cellL_iff]
  exact Or.inl ⟨i, rfl, rfl, h⟩

omit [LinearOrder A] [Language.tripleSys.Structure A] in
@[simp] theorem vp_C (i : Fin 3) (a : A) : vp (C i a) = Pe i a := by
  simp [vp, C, Pe]

/-! ### Distances -/

section Dist

variable {m : A} (hm : ∀ a, m ≤ a)
include hm

theorem dist_le_one (p q : interp.Map A) : distA p q ≤ 1 ↔ p = q ∨ AdjL p.1 q.1 p.2 q.2 := by
  classical
  rw [distA_eq hm]
  by_cases hpq : p = q
  · simp [hpq]
  · by_cases ha : AdjL p.1 q.1 p.2 q.2
    · simp [hpq, ha]
    · simp only [hpq, ha, if_false, false_or]
      norm_num

theorem metric (p q r : interp.Map A) :
    0 ≤ distA p q ∧ (distA p q = 0 ↔ p = q) ∧ distA p q = distA q p ∧
      distA p r ≤ distA p q + distA q r := by
  classical
  have hs : AdjL p.1 q.1 p.2 q.2 ↔ AdjL q.1 p.1 q.2 p.2 := adjL_symm _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [distA_eq hm]; split_ifs <;> norm_num
  · rw [distA_eq hm]; split_ifs <;> simp_all
  · rw [distA_eq hm, distA_eq hm]
    by_cases hpq : p = q
    · subst hpq; rfl
    · rw [if_neg hpq, if_neg (Ne.symm hpq)]
      by_cases ha : AdjL p.1 q.1 p.2 q.2
      · rw [if_pos ha, if_pos (hs.mp ha)]
      · rw [if_neg ha, if_neg (fun h => ha (hs.mpr h))]
  · rw [distA_eq hm, distA_eq hm, distA_eq hm]
    by_cases hpr : p = r
    · subst hpr
      rw [if_pos rfl]
      apply add_nonneg <;> split_ifs <;> norm_num
    · by_cases hpq : p = q
      · subst hpq
        simp only [if_true, zero_add]
        exact le_refl _
      · by_cases hqr : q = r
        · subst hqr
          simp only [if_true, add_zero]
          exact le_refl _
        · simp only [hpr, hpq, hqr, if_false]
          split_ifs <;> norm_num

end Dist

/-! ### Well-formedness -/

theorem wf_map [Nonempty A] [Finite A] : WF (interp.Map A) := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hm' : ∀ a, m ≤ a := hm
  have hpos := pos_iff' (A := A) hm'
  refine ⟨?_, ?_, ?_, ?_, fun x y _ _ => entry_iff x y, ?_⟩
  · intro k hk
    rcases (hpos k).mp hk with rfl | rfl <;> simp [P0, P1, leT]
  · intro k l hk hl hkl hlk
    rcases (hpos k).mp hk with rfl | rfl <;> rcases (hpos l).mp hl with rfl | rfl <;>
      simp_all [P0, P1, leT]
  · intro k l n hk hl hn hkl hln
    rcases (hpos k).mp hk with rfl | rfl <;> rcases (hpos l).mp hl with rfl | rfl <;>
      rcases (hpos n).mp hn with rfl | rfl <;> simp_all [P0, P1, leT]
  · intro k l hk hl
    rcases (hpos k).mp hk with rfl | rfl <;> rcases (hpos l).mp hl with rfl | rfl <;>
      simp [P0, P1, leT]
  · intro c hc
    exact ⟨vp c, (cell_vp hc).1, (cell_vp hc).2, fun q hq hv => val_eq_vp hc hq hv⟩

end Proof
