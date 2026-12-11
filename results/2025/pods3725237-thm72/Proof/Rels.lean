import Proof.Atoms

/-!
# The other relations of the output structure
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)

include hm

theorem letter_iff (x : Out A) : CVLetter x ↔ ∃ l, Real l ∧ x = mk (lam m l) := by
  unfold CVLetter
  rw [relMap1]
  simp only [eq_mk_iff]
  generalize x.1 = t
  generalize x.2 0 = v
  constructor
  · intro h
    cases t with
    | lt l =>
      cases l <;> simp [relCond, Cond.eval, isMin_iff m hm] at h
      · exact ⟨.start, trivial, rfl, h⟩
      · exact ⟨.sep, trivial, rfl, h⟩
      · exact ⟨.fin, trivial, rfl, h⟩
      · exact ⟨.ma, trivial, rfl, h⟩
      · exact ⟨.mb, trivial, rfl, h⟩
      · exact ⟨.mc, trivial, rfl, h⟩
      · exact ⟨.bit v _, h, rfl, rfl⟩
      · exact ⟨.tile v, h, rfl, rfl⟩
    | _ => simp [relCond, Cond.eval] at h
  · rintro ⟨l, hl, h1, h2⟩
    subst h1 h2
    cases l <;> simp [relCond, lam, Cond.eval, hm] <;> exact hl

theorem bnd_iff (x : Out A) : CVBnd x ↔ ∃ b, x = mk (.bnd b, m) := by
  unfold CVBnd
  rw [relMap1]
  simp only [eq_mk_iff]
  generalize x.1 = t
  generalize x.2 0 = v
  cases t <;> simp [relCond, Cond.eval, isMin_iff m hm]

theorem not_ar (x : Out A) : ¬CVAr x := by
  unfold CVAr
  rw [relMap1]
  simp [relCond, Cond.eval]

theorem disj_iff (x : Out A) : CVDisj x ↔ x = mk (.disj, m) := by
  unfold CVDisj
  rw [relMap1]
  simp only [eq_mk_iff]
  generalize x.1 = t
  generalize x.2 0 = v
  cases t <;> simp [relCond, Cond.eval, isMin_iff m hm]

theorem not_posOf (x y : Out A) : ¬CVPosOf x y := by
  unfold CVPosOf
  rw [relMap2]
  simp [relCond, Cond.eval]

omit hm in
theorem before_iff (x y : Out A) : CVBefore x y ↔ ∃ l1 l2, x.1 = .lt l1 ∧ y.1 = .lt l2 ∧
    (rkL l1 < rkL l2 ∨ (l1 = l2 ∧ x.2 0 < y.2 0)) := by
  unfold CVBefore
  rw [relMap2]
  generalize x.1 = t1
  generalize y.1 = t2
  generalize x.2 0 = v1
  generalize y.2 0 = v2
  cases t1 <;> cases t2 <;> simp [relCond, Cond.eval]
  rename_i l1 l2
  split_ifs with h1 h2 <;> simp_all [Cond.eval]

theorem atomOf_iff (α d : Out A) : CVAtomOf α d ↔ d = mk (.disj, m) ∧
    ∃ a pa, α = mk (.at a, pa) ∧ (atomP a 0).eval ![pa, m] := by
  unfold CVAtomOf
  rw [relMap2]
  simp only [eq_mk_iff]
  generalize α.1 = t1
  generalize d.1 = t2
  generalize α.2 0 = v1
  generalize d.2 0 = v2
  cases t1 <;> cases t2 <;> simp [relCond, Cond.eval, isMin_iff m hm]
  rename_i a
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2] at h1
    exact h1
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [h2]
    exact h1

theorem src_iff (a : ATg) (pa : A) (x : Out A) : CVSrc (mk (.at a, pa)) x ↔
    (atomP a 0).eval ![pa, m] ∧ x = mk (.var (srcV a), m) := by
  unfold CVSrc
  rw [relMap2]
  simp only [eq_mk_iff]
  generalize x.1 = t
  generalize x.2 0 = v
  cases t <;> simp [relCond, Cond.eval, isMin_iff m hm, mk]
  rename_i y
  split_ifs with h <;> simp [Cond.eval, h, isMin_iff m hm]
  intro hv; subst hv; exact Iff.rfl

theorem tgt_iff (a : ATg) (pa : A) (x : Out A) : CVTgt (mk (.at a, pa)) x ↔
    (atomP a 0).eval ![pa, m] ∧ x = mk (.var (tgtV a), m) := by
  unfold CVTgt
  rw [relMap2]
  simp only [eq_mk_iff]
  generalize x.1 = t
  generalize x.2 0 = v
  cases t <;> simp [relCond, Cond.eval, isMin_iff m hm, mk]
  rename_i y
  split_ifs with h <;> simp [Cond.eval, h, isMin_iff m hm]
  intro hv; subst hv; exact Iff.rfl

end VM
