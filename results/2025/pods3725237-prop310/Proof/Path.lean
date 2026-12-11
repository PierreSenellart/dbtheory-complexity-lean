import Mathlib

/-!
# Runs of nondeterministic automata

Paths of a Mathlib `NFA`, and the invariant principle used to show that no infix of
a word is accepted: annotate the word, and carry an invariant along the run.
-/

namespace Proof

variable {α σ : Type*} (M : NFA α σ)

/-- A run of `M` from `q` reading `w` and ending in `r`. -/
inductive NPath : σ → List α → σ → Prop
  | nil (q : σ) : NPath q [] q
  | cons {q r s : σ} {a : α} {w : List α} : r ∈ M.step q a → NPath r w s → NPath q (a :: w) s

variable {M}

theorem NPath.single {q r : σ} {a : α} : NPath M q [a] r ↔ r ∈ M.step q a := by
  constructor
  · rintro (_ | ⟨h, (_ | _)⟩); exact h
  · intro h; exact .cons h (.nil r)

theorem NPath.append_iff {q r : σ} {u w : List α} :
    NPath M q (u ++ w) r ↔ ∃ m, NPath M q u m ∧ NPath M m w r := by
  induction u generalizing q with
  | nil => exact ⟨fun h => ⟨q, .nil q, h⟩, fun ⟨m, hm, h⟩ => by cases hm; exact h⟩
  | cons a u ih =>
    constructor
    · rintro (_ | ⟨h1, h2⟩)
      obtain ⟨m, hm, hm'⟩ := ih.1 h2
      exact ⟨m, .cons h1 hm, hm'⟩
    · rintro ⟨m, (_ | ⟨h1, h2⟩), hm'⟩
      exact .cons h1 (ih.2 ⟨m, h2, hm'⟩)

theorem NPath.append {q m r : σ} {u w : List α} (h1 : NPath M q u m) (h2 : NPath M m w r) :
    NPath M q (u ++ w) r := NPath.append_iff.2 ⟨m, h1, h2⟩

theorem NPath.cons' {q m r : σ} {a : α} {w : List α} (h1 : m ∈ M.step q a) (h2 : NPath M m w r) :
    NPath M q (a :: w) r := .cons h1 h2

theorem NPath.snoc {q m r : σ} {a : α} {w : List α} (h1 : NPath M q w m) (h2 : r ∈ M.step m a) :
    NPath M q (w ++ [a]) r := h1.append (NPath.single.2 h2)

/-- A loop. -/
theorem NPath.loop {q : σ} {w : List α} (h : ∀ a ∈ w, q ∈ M.step q a) : NPath M q w q := by
  induction w with
  | nil => exact .nil q
  | cons a w ih =>
    exact .cons (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- A run along a family of states indexed by a fold. -/
theorem NPath.fold {β : Type*} (S : β → σ) (f : β → α → β) {x : β} {w : List α}
    (h : ∀ x, ∀ a ∈ w, S (f x a) ∈ M.step (S x) a) : NPath M (S x) w (S (w.foldl f x)) := by
  induction w generalizing x with
  | nil => exact .nil _
  | cons a w ih =>
    exact .cons (h x a (by simp)) (ih fun y b hb => h y b (by simp [hb]))

theorem mem_evalFrom_iff {S : Set σ} {w : List α} {r : σ} :
    r ∈ M.evalFrom S w ↔ ∃ q ∈ S, NPath M q w r := by
  induction w generalizing S with
  | nil => simp only [NFA.evalFrom_nil]; exact ⟨fun h => ⟨r, h, .nil r⟩, fun ⟨q, hq, h⟩ => by
      cases h; exact hq⟩
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨m, hm, hp⟩
      simp only [NFA.stepSet, Set.mem_iUnion] at hm
      obtain ⟨q, hq, hm⟩ := hm
      exact ⟨q, hq, .cons hm hp⟩
    · rintro ⟨q, hq, (_ | ⟨hm, hp⟩)⟩
      exact ⟨_, by simp only [NFA.stepSet, Set.mem_iUnion]; exact ⟨q, hq, hm⟩, hp⟩

theorem accepts_iff {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ r ∈ M.accept, NPath M q w r := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨q, hq, hp⟩ := mem_evalFrom_iff.1 h
    exact ⟨q, hq, r, hr, hp⟩
  · rintro ⟨q, hq, r, hr, hp⟩
    exact ⟨r, hr, mem_evalFrom_iff.2 ⟨q, hq, hp⟩⟩

/-! ### Infixes and chains -/

theorem isChain_of_infix {β : Type*} {R : β → β → Prop} {l₁ l₂ : List β} (h : l₁ <:+: l₂)
    (hc : l₂.IsChain R) : l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := h
  rw [List.isChain_append, List.isChain_append] at hc
  exact hc.1.2.1

/-- **The invariant principle.** Annotate a word by a chain of annotations; an invariant
relating the first annotation of an infix, the current state and the current
annotation, established on the first letter and carried by every step, holds at the
end of every run of `M` on an infix. -/
theorem inv_of_run {Ann : Type*} {anns : List Ann} {lbl : Ann → α} {Adj : Ann → Ann → Prop}
    (hc : anns.IsChain Adj) (Inv : Ann → σ → Ann → Prop)
    (h1 : ∀ a ∈ anns, ∀ q0 ∈ M.start, ∀ q1 ∈ M.step q0 (lbl a), Inv a q1 a)
    (h2 : ∀ a0 a a', a ∈ anns → a' ∈ anns → Adj a a' → ∀ q q', Inv a0 q a →
      q' ∈ M.step q (lbl a') → Inv a0 q' a')
    {a : Ann} {rest : List Ann} (hinf : (a :: rest) <:+: anns) {q0 r : σ} (hq0 : q0 ∈ M.start)
    (hp : NPath M q0 ((a :: rest).map lbl) r) :
    Inv a r ((a :: rest).getLast (by simp)) := by
  have key : ∀ (cur : Ann) (rest : List Ann), (cur :: rest) <:+: anns → ∀ q, Inv a q cur →
      NPath M q (rest.map lbl) r → Inv a r ((cur :: rest).getLast (by simp)) := by
    intro cur rest
    induction rest generalizing cur with
    | nil => intro _ q hq hp; cases hp; exact hq
    | cons b rest ih =>
      intro hinf q hq hp
      cases hp with
      | cons hm hp' =>
        have hch := isChain_of_infix hinf hc
        have hadj : Adj cur b := by
          rw [List.isChain_cons_cons] at hch; exact hch.1
        have hcur : cur ∈ anns := hinf.subset (by simp)
        have hb : b ∈ anns := hinf.subset (by simp)
        have hinf' : (b :: rest) <:+: anns := by
          obtain ⟨s, t, hst⟩ := hinf
          exact ⟨s ++ [cur], t, by rw [← hst]; simp⟩
        have := ih b hinf' _ (h2 a cur b hcur hb hadj q _ hq hm) hp'
        simpa using this
  cases hp with
  | cons hm hp' =>
    exact key a rest hinf _ (h1 a (hinf.subset (by simp)) q0 hq0 _ hm) hp'

end Proof
