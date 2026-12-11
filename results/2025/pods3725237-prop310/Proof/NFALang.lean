import Problem
import Proof.Path

/-!
# Languages of automata given as data

An automaton given by lists of initial states, final states and transitions over
numbers accepts the coded words of an automaton over arbitrary states and letters,
when the transitions are the coded steps and the state code is injective on the
states that occur.
-/

namespace Proof

open Problem

variable {α σ : Type} (M : NFA α σ) (N : NFAData) (cS : σ → ℕ) (cL : α → ℕ) (Ok : σ → Prop)

theorem lang_transfer
    (hinj : ∀ s s', Ok s → Ok s' → cS s = cS s' → s = s')
    (hinit : ∀ q, q ∈ N.initial ↔ ∃ s ∈ M.start, q = cS s)
    (hfin : ∀ q, q ∈ N.final ↔ ∃ s ∈ M.accept, q = cS s)
    (htr : ∀ q a r, (q, a, r) ∈ N.trans ↔ ∃ s l s', s' ∈ M.step s l ∧ q = cS s ∧ a = cL l ∧ r = cS s')
    (hok_start : ∀ s ∈ M.start, Ok s) (hok_acc : ∀ s ∈ M.accept, Ok s)
    (hok_step : ∀ s l s', s' ∈ M.step s l → Ok s ∧ Ok s') (w : List ℕ) :
    w ∈ N.lang ↔ ∃ w0 ∈ M.accepts, w = w0.map cL := by
  unfold NFAData.lang
  constructor
  · intro hw
    obtain ⟨q0, hq0, qf, hqf, hp⟩ := accepts_iff.1 hw
    obtain ⟨s0, hs0, rfl⟩ := (hinit q0).1 hq0
    have key : ∀ (w : List ℕ) (s : σ), Ok s → NPath N.toNFA (cS s) w qf →
        ∃ w0, w = w0.map cL ∧ ∃ sf ∈ M.accept, NPath M s w0 sf := by
      intro w
      induction w with
      | nil =>
        intro s hs hp
        cases hp
        obtain ⟨sf, hsf, he⟩ := (hfin _).1 hqf
        exact ⟨[], rfl, sf, hsf, by rw [hinj s sf hs (hok_acc sf hsf) he]; exact .nil _⟩
      | cons a w ih =>
        intro s hs hp
        cases hp with
        | @cons _ q' _ _ _ hstep hrest =>
          obtain ⟨s1, l, s1', hst, h1, h2, h3⟩ := (htr _ _ _).1 hstep
          obtain ⟨hok1, hok1'⟩ := hok_step _ _ _ hst
          have := hinj s s1 hs hok1 h1
          subst this
          subst h3
          obtain ⟨w0, rfl, sf, hsf, hp'⟩ := ih s1' hok1' hrest
          exact ⟨l :: w0, by rw [h2]; rfl, sf, hsf, .cons hst hp'⟩
    obtain ⟨w0, rfl, sf, hsf, hp'⟩ := key w s0 (hok_start s0 hs0) hp
    exact ⟨w0, accepts_iff.2 ⟨s0, hs0, sf, hsf, hp'⟩, rfl⟩
  · rintro ⟨w0, hw0, rfl⟩
    obtain ⟨s0, hs0, sf, hsf, hp⟩ := accepts_iff.1 hw0
    refine accepts_iff.2 ⟨cS s0, (hinit _).2 ⟨s0, hs0, rfl⟩, cS sf, (hfin _).2 ⟨sf, hsf, rfl⟩, ?_⟩
    clear hs0 hsf hw0
    induction hp with
    | nil => exact .nil _
    | cons hst _ ih =>
      exact .cons ((htr _ _ _).2 ⟨_, _, _, hst, rfl, rfl, rfl⟩) ih

end Proof
