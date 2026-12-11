import Problem

/-!
# Example 4.13 of the full version, checked against `Problem.lean`

Shows that Theorem 4.11 of the published version (the reduction underlying the
published proof of Corollary 4.15(1)) fails for unary queries.

Relation symbols: `R = 0` (binary), `S = 1` (unary). Values `a = 0`, `b = 1`.
Variables `x = 0`, `y = 1`.

* `q(x) :- R(x,x)`
* `E⁺ = {({R(a,a), S(a)}, a)}`, `E⁻ = {({R(a,a), S(b)}, a)}`
* `qS(x) :- S(x)` is a weakly most-general fitting CQ for `E` (`qS_weaklyMostGeneral`)
* `q ∧ qS`, i.e. `q'(x) :- R(x,x), S(x)`, is **not** a `⪯^cod`-specialization for `(q, E)`
  (`not_spec`): `p(x) :- R(x,x), R(x,y), S(y)` fits `E` and `q' ⊊ p ⊆ q`.

Published Theorem 4.11 (direction 2 → 1) predicts the opposite, since `q` fits `E⁺`, `q`
has no repeated answer variable, and `E'⁻ = E⁻` (the negative example is in `[[q]]`).
-/

namespace Counterexample
open Problem

def R : ℕ := 0
def S : ℕ := 1

def q : CQ := ⟨[0], [⟨0, [0, 0]⟩]⟩
def ePos : DataExample := ⟨[⟨0, [0, 0]⟩, ⟨1, [0]⟩], [0]⟩
def eNeg : DataExample := ⟨[⟨0, [0, 0]⟩, ⟨1, [1]⟩], [0]⟩
def x : Instance := ⟨q, [ePos], [eNeg]⟩

def qS : CQ := ⟨[0], [⟨1, [0]⟩]⟩
def q' : CQ := ⟨[0], [⟨0, [0, 0]⟩, ⟨1, [0]⟩]⟩
def p : CQ := ⟨[0], [⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩, ⟨1, [1]⟩]⟩

/-- Separating example: `q` and `p` hold, `q'` does not. -/
def eSep : DataExample := ⟨[⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩, ⟨1, [1]⟩], [0]⟩

lemma inSchema_R : x.InSchema 0 2 := Or.inl ⟨⟨0, [0, 0]⟩, by simp [x, q], rfl, rfl⟩
lemma inSchema_S : x.InSchema 1 1 :=
  Or.inr ⟨ePos, by simp [x], ⟨1, [0]⟩, by simp [ePos], rfl, rfl⟩

lemma inSchema_iff (R n : ℕ) : x.InSchema R n ↔ (R = 0 ∧ n = 2) ∨ (R = 1 ∧ n = 1) := by
  constructor
  · rintro (⟨α, hα, h1, h2⟩ | ⟨e, he, f, hf, h1, h2⟩)
    · simp [x, q] at hα; subst hα; simp at h1 h2; omega
    · simp [x] at he
      rcases he with rfl | rfl <;> simp [ePos, eNeg] at hf <;>
        rcases hf with rfl | rfl <;> simp at h1 h2 <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact inSchema_R
    · exact inSchema_S

lemma wellFormed : x.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro R n m h1 h2; rw [inSchema_iff] at h1 h2; omega
  · intro v hv; simp [x, q] at hv; subst hv; exact ⟨⟨0, [0, 0]⟩, by simp [x, q], by simp⟩
  · intro e he; simp [x] at he; rcases he with rfl | rfl <;> rfl

lemma holds_q_of_q' (e : DataExample) (h : q'.Holds e) : q.Holds e := by
  obtain ⟨h, hb, hh⟩ := h
  exact ⟨h, fun α hα => hb α (by simp [q] at hα; simp [q', hα]), hh⟩

lemma holds_q_of_p (e : DataExample) (h : p.Holds e) : q.Holds e := by
  obtain ⟨h, hb, hh⟩ := h
  exact ⟨h, fun α hα => hb α (by simp [q] at hα; simp [p, hα]), hh⟩

lemma holds_p_of_q' (e : DataExample) (h : q'.Holds e) : p.Holds e := by
  obtain ⟨h, hb, hh⟩ := h
  refine ⟨fun _ => h 0, ?_, by simpa [p, q'] using hh⟩
  intro α hα
  simp [p] at hα
  have h1 := hb ⟨0, [0, 0]⟩ (by simp [q'])
  have h2 := hb ⟨1, [0]⟩ (by simp [q'])
  rcases hα with rfl | rfl | rfl <;> simpa using ‹_›

lemma holds_qS_of_q' (e : DataExample) (h : q'.Holds e) : qS.Holds e := by
  obtain ⟨h, hb, hh⟩ := h
  exact ⟨h, fun α hα => hb α (by simp [qS] at hα; simp [q', hα]), by simpa [qS, q'] using hh⟩

lemma not_holds_q'_sep : ¬ q'.Holds eSep := by
  rintro ⟨h, hb, hh⟩
  have h2 := hb ⟨1, [0]⟩ (by simp [q'])
  simp [q', eSep] at hh h2
  omega

lemma holds_p_sep : p.Holds eSep :=
  ⟨fun v => v, by intro α hα; simp [p] at hα; rcases hα with rfl | rfl | rfl <;> simp [eSep],
    rfl⟩

lemma holds_q_sep : q.Holds eSep := holds_q_of_p _ holds_p_sep

lemma isExample_sep : x.IsExample eSep := by
  refine ⟨rfl, ?_⟩
  intro f hf; simp [eSep] at hf; rw [inSchema_iff]
  rcases hf with rfl | rfl | rfl <;> simp

lemma fits_p : x.Fits p := by
  refine ⟨?_, ?_⟩
  · intro e he; simp [x] at he; subst he
    exact ⟨fun _ => 0, by intro α hα; simp [p] at hα; rcases hα with rfl | rfl | rfl <;>
      simp [ePos], rfl⟩
  · intro e he; simp [x] at he; subst he
    rintro ⟨h, hb, hh⟩
    have h1 := hb ⟨0, [0, 1]⟩ (by simp [p])
    have h2 := hb ⟨1, [1]⟩ (by simp [p])
    simp [p, eNeg] at hh h1 h2
    omega

lemma fits_q' : x.Fits q' := by
  refine ⟨?_, ?_⟩
  · intro e he; simp [x] at he; subst he
    exact ⟨fun _ => 0, by intro α hα; simp [q'] at hα; rcases hα with rfl | rfl <;>
      simp [ePos], rfl⟩
  · intro e he; simp [x] at he; subst he
    rintro ⟨h, hb, hh⟩
    have h2 := hb ⟨1, [0]⟩ (by simp [q'])
    simp [q', eNeg] at hh h2
    omega

lemma isCQ_of (c : CQ) (hl : c.head = [0])
    (hs : ∃ α ∈ c.body, 0 ∈ α.args)
    (hb : ∀ α ∈ c.body, (α.rel = 0 ∧ α.args.length = 2) ∨ (α.rel = 1 ∧ α.args.length = 1)) :
    x.IsCQ c := by
  refine ⟨by simp [hl, Instance.arity, x, q], ?_, ?_⟩
  · intro v hv; rw [hl] at hv; simp at hv; subst hv; exact hs
  · intro α hα; rw [inSchema_iff]; exact hb α hα

lemma spec_p : x.SpecCandidate p := by
  refine ⟨isCQ_of p rfl ⟨⟨0, [0, 0]⟩, by simp [p], by simp⟩ ?_, fits_p,
    fun e _ h => holds_q_of_p e h⟩
  intro α hα; simp [p] at hα; rcases hα with rfl | rfl | rfl <;> simp

lemma spec_q' : x.SpecCandidate q' := by
  refine ⟨isCQ_of q' rfl ⟨⟨0, [0, 0]⟩, by simp [q'], by simp⟩ ?_, fits_q',
    fun e _ h => holds_q_of_q' e h⟩
  intro α hα; simp [q'] at hα; rcases hα with rfl | rfl <;> simp

/-- `p ≺^cod_q q'`. -/
lemma codLt : x.CodLt x.query p q' := by
  refine ⟨?_, ?_⟩
  · intro e _ hd hq
    have := holds_q_of_q' e; have := holds_q_of_p e; have := holds_p_of_q' e
    tauto
  · intro hle
    have hd := hle eSep isExample_sep (fun hiff => not_holds_q'_sep (hiff.mp holds_q_sep))
    exact hd (iff_of_true holds_q_sep holds_p_sep)

/-- `q ∧ qS` is not a `⪯^cod`-specialization for `(q, E)`. -/
theorem not_spec : ¬ x.IsCodSpecialization q' := fun h => h.2 p spec_p codLt

/-- Premises of published Theorem 4.11 (2 → 1): `q` fits `E⁺`, and every negative
example is in `[[q]]` (so `E'⁻ = E⁻`). -/
theorem q_fits_pos : ∀ e ∈ x.pos, q.Holds e := by
  intro e he; simp [x] at he; subst he
  exact ⟨fun _ => 0, by intro α hα; simp [q] at hα; subst hα; simp [ePos], rfl⟩

theorem q_holds_neg : ∀ e ∈ x.neg, q.Holds e := by
  intro e he; simp [x] at he; subst he
  exact ⟨fun _ => 0, by intro α hα; simp [q] at hα; subst hα; simp [eNeg], rfl⟩

/-- `q'` is equivalent to `q ∧ qS` (it is literally that conjunction). -/
theorem q'_conj (e : DataExample) : q'.Holds e ↔ q.Holds e ∧ qS.Holds e := by
  refine ⟨fun h => ⟨holds_q_of_q' e h, holds_qS_of_q' e h⟩, ?_⟩
  rintro ⟨⟨h, hb, hh⟩, ⟨h', hb', hh'⟩⟩
  have e1 : h 0 = h' 0 := by
    have : [h 0] = [h' 0] := by simp [q] at hh; simp [qS] at hh'; rw [hh, hh']
    simpa using this
  refine ⟨h, ?_, by simpa [q', q] using hh⟩
  intro α hα; simp [q'] at hα
  rcases hα with rfl | rfl
  · exact hb _ (by simp [q])
  · have := hb' ⟨1, [0]⟩ (by simp [qS]); simpa [e1] using this

/-- `qS` fits `E`. -/
theorem fits_qS : x.Fits qS := by
  refine ⟨?_, ?_⟩
  · intro e he; simp [x] at he; subst he
    exact ⟨fun _ => 0, by intro α hα; simp [qS] at hα; subst hα; simp [ePos], rfl⟩
  · intro e he; simp [x] at he; subst he
    rintro ⟨h, hb, hh⟩
    have h2 := hb ⟨1, [0]⟩ (by simp [qS])
    simp [qS, eNeg] at hh h2
    omega

/-- `qS` is a weakly most-general fitting CQ for `E` (among the unary CQs over the schema):
every such CQ `c` with `qS ⊆ c` satisfies `c ⊆ qS`. -/
theorem qS_weaklyMostGeneral (c : CQ) (hc : x.IsCQ c)
    (hcont : x.Contained qS c) : x.Contained c qS := by
  -- `c` holds on the canonical example of `qS`, so every atom of `c` is an `S`-atom.
  have hcan : c.Holds ⟨[⟨1, [0]⟩], [0]⟩ :=
    hcont _ ⟨rfl, by intro f hf; simp at hf; subst hf; exact inSchema_S⟩
      ⟨fun v => v, by intro α hα; simp [qS] at hα; subst hα; simp, rfl⟩
  obtain ⟨g, hg, -⟩ := hcan
  obtain ⟨hlen, hsafe, -⟩ := hc
  have hl1 : c.head.length = 1 := by simpa [Instance.arity, x, q] using hlen
  obtain ⟨v, hv⟩ : ∃ v, c.head = [v] := by
    match hh : c.head, hl1 with
    | [v], _ => exact ⟨v, rfl⟩
  obtain ⟨α, hα, hvα⟩ := hsafe v (by simp [hv])
  have hαS := hg α hα
  simp at hαS
  obtain ⟨hrel, hargs⟩ := hαS
  -- `α = S(v)`
  have hαargs : α.args = [v] := by
    match ha : α.args, hargs with
    | [w], _ => rw [ha] at hvα; simp at hvα; subst hvα; rfl
  intro e _ ⟨h, hb, hh⟩
  refine ⟨fun _ => h v, ?_, by simpa [qS, hv] using hh⟩
  intro β hβ; simp [qS] at hβ; subst hβ
  have := hb α hα
  rw [hrel, hαargs] at this
  simpa using this

end Counterexample
