import Proof.Final2

/-!
# The represented query has the shape of the minimization lemma
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

/-! ## Words without markers -/

/-- A letter that is not a marker. -/
def NoMark {A : Type} (l : Letter A) : Prop := l ≠ .ma ∧ l ≠ .mb ∧ l ≠ .mc

theorem accepts_noMark {A σ : Type} (M : NFA (Letter A) σ)
    (hstep : ∀ s l s', s' ∈ M.step s l → NoMark l) (hne : ∀ s ∈ M.start, s ∉ M.accept)
    {w : List (Letter A)} (hw : w ∈ M.accepts) : w ≠ [] ∧ ∀ l ∈ w, NoMark l := by
  obtain ⟨s0, h0, sF, hF, hr⟩ := accepts_iff_run.mp hw
  have key : ∀ (w : List (Letter A)) (s : σ), Run M s w sF → ∀ l ∈ w, NoMark l := by
    intro w
    induction w with
    | nil => intro _ _ l hl; simp at hl
    | cons a w ih =>
      intro s hr l hl
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hstep _ _ _ hs1
      · exact ih s1 hr l hl
  refine ⟨?_, key w s0 hr⟩
  rintro rfl
  rw [Run.nil_iff] at hr
  subst hr
  exact hne _ h0 hF

variable {A : Type} (S : TSys A)

theorem noMark_v (j : Option A) : ∀ s l s', s' ∈ (vNFA S j).step s l → NoMark l := by
  intro s l s' h
  change VStep S j _ _ _ at h
  cases h <;> simp [NoMark]

theorem noMark_err : ∀ {w : List (Letter A)}, w ∈ (errNFA S).accepts → w ≠ [] ∧ ∀ l ∈ w, NoMark l := by
  intro w hw
  rcases (mem_errNFA S).mp hw with h | h | h | h | h | h | h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change IncStep _ _ _ at h
      cases h <;> (try cases l) <;> simp_all [NoMark, IsDelim]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change HorStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change FstStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change LstStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change StStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change AccStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h
  · refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) h
    · change BotStep S _ _ _ at h; cases h <;> simp [NoMark]
    · rw [Set.mem_singleton_iff.mp hs]; intro h; cases h

theorem noMark_l (j : Option A) {w : List (Letter A)} (hw : w ∈ (lNFA S j).accepts) :
    w = [.mc] ∨ (w ≠ [] ∧ ∀ l ∈ w, NoMark l) := by
  rcases (mem_lNFA S).mp hw with h | h | h
  · exact Or.inr (accepts_noMark _ (noMark_v S j) (fun s hs => by
      rw [Set.mem_singleton_iff.mp hs]; intro h; cases h) h)
  · exact Or.inr (noMark_err S h)
  · exact Or.inl (mcNFA_accepts.mp h)

theorem noMark_shape [LinearOrder A] [Language.wtile.Structure A] {w : List (Letter A)}
    (hw : w ∈ (shapeLin (A := A)).accepts) : w ≠ [] ∧ ∀ l ∈ w, NoMark l := by
  refine accepts_noMark _ (fun s l s' h => ?_) (fun s hs => ?_) hw
  · change KStep' _ _ _ _ at h; cases h <;> simp [NoMark]
  · rw [Set.mem_singleton_iff.mp hs]; rintro ⟨h, -⟩; cases h

end VM
