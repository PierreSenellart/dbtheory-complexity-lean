import Proof.Words

/-!
# The language of the image of an automaton

An automaton on numbered letters whose states, transitions, initial and final states are the
images of those of an automaton on letters (restricted to "real" letters, numbered injectively)
recognizes the numbered real words of that automaton.
-/

namespace VM

variable {L σ T : Type} (N : NFA L σ) (Real : L → Prop) (num : L → ℕ)
  (hnum : ∀ l l', Real l → Real l' → num l = num l' → l = l')
  (ι : σ → T) (hι : Function.Injective ι) (E : NFA ℕ T)
  (hstep : ∀ s c s', s' ∈ E.step s c ↔
    ∃ s0 l s0', s = ι s0 ∧ Real l ∧ num l = c ∧ s' = ι s0' ∧ s0' ∈ N.step s0 l)

include hnum hι hstep in
theorem run_image : ∀ (w : List ℕ) (s0 : σ) (x : T),
    Run E (ι s0) w x ↔ ∃ w' s0', (∀ l ∈ w', Real l) ∧ w = w'.map num ∧ x = ι s0' ∧
      Run N s0 w' s0'
  | [], s0, x => by
    rw [Run.nil_iff]
    constructor
    · rintro rfl; exact ⟨[], s0, by simp, rfl, rfl, Run.nil _ _⟩
    · rintro ⟨w', s0', -, hw, rfl, hr⟩
      cases w' with
      | nil => rw [Run.nil_iff] at hr; rw [hr]
      | cons _ _ => simp at hw
  | c :: w, s0, x => by
    rw [Run.cons_iff]
    constructor
    · rintro ⟨s1, hs1, hr⟩
      obtain ⟨t0, l, t1, he, hl, hc, rfl, hst⟩ := (hstep _ _ _).mp hs1
      obtain rfl := hι he
      obtain ⟨w', s0', hw', hw, rfl, hr'⟩ := (run_image w t1 x).mp hr
      refine ⟨l :: w', s0', ?_, by simp [hc, hw], rfl, Run.cons hst hr'⟩
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl
      · exact hw' l' hl'
    · rintro ⟨w', s0', hw', hw, rfl, hr⟩
      cases w' with
      | nil => simp at hw
      | cons l w' =>
        simp only [List.map_cons, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨t1, hst, hr⟩ := Run.cons_iff.mp hr
        refine ⟨ι t1, (hstep _ _ _).mpr ⟨s0, l, t1, rfl, hw' l (List.mem_cons_self ..), rfl, rfl,
          hst⟩, (run_image _ t1 _).mpr ⟨w', s0', fun l' hl' => hw' l' (List.mem_cons_of_mem _ hl'),
          rfl, rfl, hr⟩⟩

include hnum hι hstep in
theorem accepts_image (hstart : ∀ s, s ∈ E.start ↔ ∃ s0 ∈ N.start, s = ι s0)
    (hacc : ∀ s, s ∈ E.accept ↔ ∃ s0 ∈ N.accept, s = ι s0) (w : List ℕ) :
    w ∈ E.accepts ↔ ∃ w' ∈ N.accepts, (∀ l ∈ w', Real l) ∧ w = w'.map num := by
  rw [accepts_iff_run]
  constructor
  · rintro ⟨x0, h0, xF, hF, hr⟩
    obtain ⟨s0, hs0, rfl⟩ := (hstart x0).mp h0
    obtain ⟨w', s0', hw', hw, rfl, hr'⟩ := (run_image N Real num hnum ι hι E hstep w s0 xF).mp hr
    obtain ⟨sF, hsF, he⟩ := (hacc _).mp hF
    obtain rfl := hι he
    exact ⟨w', accepts_iff_run.mpr ⟨s0, hs0, s0', hsF, hr'⟩, hw', hw⟩
  · rintro ⟨w', hw'acc, hw', rfl⟩
    obtain ⟨s0, hs0, sF, hsF, hr⟩ := accepts_iff_run.mp hw'acc
    exact ⟨ι s0, (hstart _).mpr ⟨s0, hs0, rfl⟩, ι sF, (hacc _).mpr ⟨sF, hsF, rfl⟩,
      (run_image N Real num hnum ι hι E hstep _ s0 _).mpr ⟨w', sF, hw', rfl, rfl, hr⟩⟩

end VM
