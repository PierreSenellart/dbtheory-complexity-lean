import Proof.Interp

/-!
# The interpreted structures are well-formed
-/

set_option linter.unusedSectionVars false

namespace ProofRed

open FirstOrder Language Structure DescriptiveComplexity

variable {q : Problem.Param} {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

theorem mn2_eq {u v u' v' : A} (h : Mn2 u v) (h' : Mn2 u' v') : u = u' ∧ v = v' :=
  ⟨le_antisymm (h.1 u') (h'.1 u), le_antisymm (h.2 v') (h'.2 v)⟩

theorem mn2_eq' {u v : A} (h : Mn2 u v) : u = v := le_antisymm (h.1 v) (h.2 u)

/-- Distinct examples have distinct vectors. -/
theorem extensional (a b : M q A) (ha : negS a.1 (a.2 0) (a.2 1) ∨ posS a.1 (a.2 0) (a.2 1))
    (hb : negS b.1 (b.2 0) (b.2 1) ∨ posS b.1 (b.2 0) (b.2 1))
    (key : ∀ c : M q A, coordS c.1 (c.2 0) (c.2 1) →
      (bitS a.1 c.1 (a.2 0) (a.2 1) (c.2 0) (c.2 1) ↔
        bitS b.1 c.1 (b.2 0) (b.2 1) (c.2 0) (c.2 1))) : a = b := by
  rw [pt_eta a, pt_eta b]
  generalize a.1 = t at *
  generalize a.2 0 = u at *
  generalize a.2 1 = v at *
  generalize b.1 = t' at *
  generalize b.2 0 = u' at *
  generalize b.2 1 = v' at *
  rw [pt_inj]
  have key' : ∀ c : M q A, coordS c.1 (c.2 0) (c.2 1) →
      (hitS t c.1 u v (c.2 0) (c.2 1) ↔ hitS t' c.1 u' v' (c.2 0) (c.2 1)) := by
    intro c hc
    have := key c hc
    simp only [bitS] at this
    simpa [ha, hb, hc] using this
  have kc := fun h u v (huv : EdgeOK u v) => key' (pt q (.cc h) u v) (by simpa [coordS] using huv)
  have kd := fun h u v (huv : Mn2 u v) => key' (pt q (.dc h) u v) (by simpa [coordS] using huv)
  have kv := fun u => key' (pt q .vx u u) (by simp [coordS])
  have k1 := fun u v (huv : Mn2 u v) => key' (pt q .d1 u v) (by simpa [coordS] using huv)
  have k2 := fun u v (huv : Mn2 u v) => key' (pt q .d2 u v) (by simpa [coordS] using huv)
  simp only [pt_fst, pt_snd0, pt_snd1] at kc kd kv k1 k2
  have kvu := kv u
  have kvv := kv v
  clear kv key key'
  cases t <;> simp only [negS, posS, or_false, false_or] at ha
  case neg h0 | posL h0 | posR h0 =>
    have e := (kc h0 u v ha).mp (by simp [hitS])
    have huv : u ≠ v := ne_of_lt ha.1
    cases t' <;> simp [hitS] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
      simp_all [hitS, eq_comm]
  case dneg h0 | dposL h0 | dposR h0 =>
    have e := (kd h0 u v ha).mp (by simp [hitS])
    have k1' := k1 u v ha
    have k2' := k2 u v ha
    cases t' <;> simp [hitS] at e <;> subst e <;>
      simp only [negS, posS, or_false, false_or] at hb <;>
      obtain ⟨rfl, rfl⟩ := mn2_eq ha hb <;> simp_all [hitS]

/-- The interpreted structure is well-formed. -/
theorem wf [Finite A] [Nonempty A] : Spec.WF q (M q A) := by
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  refine ⟨fun a => ?_, ⟨pt q .qry mn mn, ?_, fun b hb => ?_⟩, fun a b h => ?_, fun a h => ?_,
    fun a b ha hb h => ?_⟩
  · simp only [Spec.IsEx, isCoord_iff, isPos_iff, isNeg_iff, isQuery_iff, isPad_iff]
    generalize a.1 = t
    cases t <;> simp [coordS, negS, posS, qryS] <;> tauto
  · rw [isQuery_iff]
    exact ⟨hmn, hmn⟩
  · rw [isQuery_iff] at hb
    rw [pt_eta b]
    generalize b.1 = t at *
    cases t <;> simp only [qryS] at hb
    obtain ⟨h1, h2⟩ := mn2_eq hb ⟨hmn, hmn⟩
    rw [h1, h2]
  · rw [isBit_iff] at h
    obtain ⟨h1, h2, -⟩ := h
    rw [isPos_iff, isNeg_iff, isQuery_iff, isCoord_iff]
    tauto
  · rw [isBudget_iff] at h
    rw [isCoord_iff]
    generalize a.1 = t at *
    cases t <;> simp only [budS] at h <;> simp [coordS, h]
  · rw [isEx_iff] at ha hb
    refine extensional a b ha hb fun c hc => ?_
    have := h c ((isCoord_iff c).mpr hc)
    rwa [isBit_iff, isBit_iff] at this

end ProofRed
