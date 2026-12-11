import Proof.UpMain

/-!
# Upper bound, part 6: the candidate does not fit, and the decomposition of the complement
-/

namespace Problem.Up

open Finset

def posAt (r : RawInst) (j : ℕ) : RawEx := (posR r).getD j ([], [])

/-- Some negative example is answered: certificate `(j, m)`. -/
def checkN (r : RawInst) (c : ℕ × Map) (_ : ℕ) : Bool :=
  decide (c.1 < (negR r).length) && homR c.2 (ch r) (cb r) (negAt r c.1).2 (negAt r c.1).1

/-- Some positive example is not answered: certificate `j`, universal certificate `m`. -/
def checkP (r : RawInst) (j : ℕ) (m : Map) : Bool :=
  decide (j < (posR r).length) && !homR m (ch r) (cb r) (posAt r j).2 (posAt r j).1

def NegAns (x : Instance) : Prop :=
  ∃ e ∈ x.neg, Answers x.candidate e.facts.toFinset e.tuple

def PosFail (x : Instance) : Prop :=
  ∃ e ∈ x.pos, ¬Answers x.candidate e.facts.toFinset e.tuple

variable {r : RawInst}

theorem checkN_sound (c : ℕ × Map) (h : checkN r c 0 = true) : NegAns (instOf r) := by
  simp only [checkN, Bool.and_eq_true, decide_eq_true_eq] at h
  have hnegAt : negAt r c.1 = (negR r)[c.1] := by simp [negAt, h.1]
  rw [hnegAt] at h
  exact ⟨exOf (negR r)[c.1], by rw [instOf_neg]; exact List.mem_map_of_mem (List.getElem_mem _),
    answers_raw.2 ⟨_, homR_iff.1 h.2⟩⟩

theorem checkN_complete (h : NegAns (instOf r)) :
    ∃ c : ℕ × Map, c.1 < (negR r).length ∧ Small (ch r ++ adomR (cb r)) (allNums r) c.2 ∧
      ∀ d, checkN r c d = true := by
  obtain ⟨e, he, hans⟩ := h
  rw [instOf_neg, List.mem_map] at he
  obtain ⟨e, he, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨f, hf⟩ := answers_raw.1 hans
  refine ⟨(j, mapOf f (ch r ++ adomR (cb r))), hj, small_mapOf fun u hu => ?_, fun d => ?_⟩
  · refine ex_sub (List.mem_append_right _ he) ?_
    rcases List.mem_append.1 (isHom_values hf hu) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (adomR_subset_numsF h)
  · have hnegAt : negAt r j = (negR r)[j] := by simp [negAt, hj]
    simp only [checkN, hnegAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hj, homR_iff.2 (isHom_mapOf hf)⟩

theorem checkP_sound (j : ℕ)
    (h : ∀ m, Small (ch r ++ adomR (cb r)) (allNums r) m → checkP r j m = true) :
    PosFail (instOf r) := by
  have h0 := h [] (small_nil _ _)
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq] at h0
  have hposAt : posAt r j = (posR r)[j] := by simp [posAt, h0.1]
  refine ⟨exOf (posR r)[j], by rw [instOf_pos]; exact List.mem_map_of_mem (List.getElem_mem _),
    fun hans => ?_⟩
  obtain ⟨f, hf⟩ := answers_raw.1 hans
  have := h (mapOf f (ch r ++ adomR (cb r))) (small_mapOf fun u hu => by
    refine ex_sub (List.mem_append_left _ (List.getElem_mem h0.1)) ?_
    rcases List.mem_append.1 (isHom_values hf hu) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (adomR_subset_numsF h))
  simp only [checkP, hposAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    homR_iff.2 (isHom_mapOf hf)] at this
  simp at this

theorem checkP_complete (h : PosFail (instOf r)) :
    ∃ j, j < (posR r).length ∧ ∀ m, checkP r j m = true := by
  obtain ⟨e, he, hans⟩ := h
  rw [instOf_pos, List.mem_map] at he
  obtain ⟨e, he, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  refine ⟨j, hj, fun m => ?_⟩
  have hposAt : posAt r j = (posR r)[j] := by simp [posAt, hj]
  simp only [checkP, hposAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨hj, ?_⟩
  cases hh : homR m (ch r) (cb r) (posR r)[j].2 (posR r)[j].1
  · rfl
  · exact absurd (answers_raw.2 ⟨_, homR_iff.1 hh⟩) hans

/-- The complement of the yes-instances. -/
theorem not_isYes_iff (x : Instance) :
    ¬IsYes x ↔ baseR (instRaw x) = false ∨ NegAns x ∨ PosFail x ∨
      (x.WellFormed ∧ x.InLanguage x.candidate ∧ Main x) := by
  have hx : instOf (instRaw x) = x := instOf_instRaw x
  have hb : baseR (instRaw x) = true ↔ x.WellFormed ∧ x.InLanguage x.candidate := by
    rw [baseR_iff, hx]
  unfold IsYes Instance.IsRepair Fits NegAns PosFail Main
  constructor
  · intro h
    by_cases hbase : baseR (instRaw x) = true
    · right
      obtain ⟨hWF, hIL⟩ := hb.1 hbase
      by_contra hcon
      push Not at hcon
      apply h
      refine ⟨hWF, hIL, ⟨fun e he => hcon.2.1 e he, fun e he => hcon.1 e he⟩, ?_⟩
      rintro ⟨p, hp1, hp2, hp3⟩
      exact hcon.2.2 hWF hIL p hp1 hp2 hp3
    · left; simpa using hbase
  · rintro (h | h | h | h) hy
    · rw [show baseR (instRaw x) = true from hb.2 ⟨hy.1, hy.2.1⟩] at h; simp at h
    · obtain ⟨e, he, hans⟩ := h; exact hy.2.2.1.2 e he hans
    · obtain ⟨e, he, hans⟩ := h; exact hans (hy.2.2.1.1 e he)
    · exact hy.2.2.2 h.2.2

end Problem.Up
