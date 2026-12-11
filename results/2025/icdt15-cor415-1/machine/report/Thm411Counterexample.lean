import Problem

/-! Example 4.13 of the full version, checked against the definitions of `Problem.lean`:
the direction (2 ⇒ 1) of the conference Theorem 4.11 fails for unary queries.
Relation symbols: R = 0 (binary), S = 1 (unary). Values: a = 0, b = 1. -/

namespace Thm411


open Problem

def R (u v : ℕ) : Atom := ⟨0, [u, v]⟩
def S (u : ℕ) : Atom := ⟨1, [u]⟩

def q : CQ := ⟨[0], [R 0 0]⟩
def posEx : DataExample := ⟨[R 0 0, S 0], [0]⟩
def negEx : DataExample := ⟨[R 0 0, S 1], [0]⟩
def x : Instance := ⟨q, [posEx], [negEx]⟩

/-- `q'(x) :- R(x,x), S(x)` = `q ∧ q''`. -/
def q' : CQ := ⟨[0], [R 0 0, S 0]⟩
/-- `q''(x) :- S(x)`. -/
def q'' : CQ := ⟨[0], [S 0]⟩
/-- `p(x) :- R(x,x), R(x,y), S(y)`. -/
def p : CQ := ⟨[0], [R 0 0, R 0 1, S 1]⟩

/-- The instance of `Instance.Fits`, for arbitrary example lists. -/
def FitsE (pos neg : List DataExample) (r : CQ) : Prop :=
  (∀ e ∈ pos, r.Holds e) ∧ ∀ e ∈ neg, ¬ r.Holds e

/-- Weakly most-general fitting CQ for `(pos, neg)` among the CQs of `x` (arity 1, schema of
`x`): it fits, and every fitting CQ that contains it is equivalent to it. -/
def WMGF (pos neg : List DataExample) (r : CQ) : Prop :=
  x.IsCQ r ∧ FitsE pos neg r ∧
    ∀ r', x.IsCQ r' → FitsE pos neg r' → x.Contained r r' → x.Contained r' r

theorem wellFormed : x.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro Rr n m hn hm
    simp [Instance.InSchema, x, q, posEx, negEx, R, S] at hn hm
    omega
  · intro v hv; simp [x, q] at hv; subst hv; exact ⟨R 0 0, by simp [x, q], by simp [R]⟩
  · intro e he; simp [x] at he; rcases he with rfl | rfl <;> rfl

theorem q_fits_pos : ∀ e ∈ x.pos, q.Holds e := by
  intro e he; simp [x] at he; subst he
  exact ⟨fun _ => 0, by simp [q, posEx, R], by simp [q, posEx]⟩

theorem q_holds_neg : q.Holds negEx :=
  ⟨fun _ => 0, by simp [q, negEx, R], by simp [q, negEx]⟩

theorem q'_eq : q' = ⟨q.head, q.body ++ q''.body⟩ := rfl

theorem not_q''_neg : ¬ q''.Holds negEx := by
  rintro ⟨g, hb, hh⟩
  have h1 := hb (S 0) (by simp [q''])
  simp [negEx, q''] at hh
  simp [S, negEx, R, hh] at h1

/-- `q''` is weakly most-general fitting for `(E⁺, E'⁻)` with `E'⁻ = E⁻` (since `q` holds on
the negative example). -/
theorem q''_wmgf : WMGF x.pos x.neg q'' := by
  refine ⟨⟨rfl, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v hv; simp [q''] at hv; subst hv; exact ⟨S 0, by simp [q''], by simp [S]⟩
  · intro α hα; simp [q''] at hα; subst hα
    right; exact ⟨posEx, by simp [x], S 0, by simp [posEx], rfl, rfl⟩
  · intro e he; simp [x] at he; subst he
    exact ⟨fun _ => 0, by simp [q'', posEx, S], by simp [q'', posEx]⟩
  · intro e he; simp [x] at he; subst he; exact not_q''_neg
  · intro r ⟨hlen, hsafe, _⟩ _ hcont
    -- `q''` holds on `({S(0)}, [0])`, hence so does `r`.
    have he0 : x.IsExample ⟨[S 0], [0]⟩ := by
      refine ⟨rfl, ?_⟩
      intro f hf; simp at hf; subst hf
      right; exact ⟨posEx, by simp [x], S 0, by simp [posEx], rfl, rfl⟩
    obtain ⟨h, hb, hh⟩ := hcont _ he0 ⟨fun _ => 0, by simp [q'', S], rfl⟩
    -- every atom of `r` is `S(v)`
    have hatom : ∀ α ∈ r.body, ∃ v, α = S v := by
      intro α hα
      have := hb α hα
      simp only [List.mem_singleton, S, Atom.mk.injEq] at this
      obtain ⟨h1, h2⟩ := this
      obtain ⟨rel, args⟩ := α
      simp only at h1 h2; subst h1
      rcases args with _ | ⟨v, _ | ⟨w, t⟩⟩
      · simp at h2
      · exact ⟨v, rfl⟩
      · simp at h2
    obtain ⟨x0, hx0⟩ : ∃ x0, r.head = [x0] := by
      match hr : r.head, hlen with
      | [x0], _ => exact ⟨x0, rfl⟩
    intro e _ ⟨g, hgb, hgh⟩
    obtain ⟨α, hα, hxα⟩ := hsafe x0 (by simp [hx0])
    obtain ⟨v, rfl⟩ := hatom α hα
    simp [S] at hxα; subst hxα
    refine ⟨fun _ => g x0, ?_, ?_⟩
    · intro β hβ; simp [q''] at hβ; subst hβ
      simpa [S] using hgb (S x0) hα
    · rw [hx0] at hgh; simpa [q''] using hgh

open Classical in
/-- Condition 2 of the conference Theorem 4.11 holds for `q'`. -/
theorem cond2 : (∀ e ∈ x.pos, q.Holds e) ∧ q' = ⟨q.head, q.body ++ q''.body⟩ ∧
    WMGF x.pos (x.neg.filter fun e => decide (q.Holds e)) q'' := by
  classical
  have hfilt : (x.neg.filter fun e => decide (q.Holds e)) = x.neg := by
    simp [x, q_holds_neg]
  exact ⟨q_fits_pos, q'_eq, by rw [hfilt]; exact q''_wmgf⟩

theorem p_specCandidate : x.SpecCandidate p := by
  refine ⟨⟨rfl, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v hv; simp [p] at hv; subst hv; exact ⟨R 0 0, by simp [p], by simp [R]⟩
  · intro α hα; simp [p] at hα
    rcases hα with rfl | rfl | rfl
    · left; exact ⟨R 0 0, by simp [x, q], rfl, rfl⟩
    · left; exact ⟨R 0 0, by simp [x, q], rfl, rfl⟩
    · right; exact ⟨posEx, by simp [x], S 0, by simp [posEx], rfl, rfl⟩
  · intro e he; simp [x] at he; subst he
    exact ⟨fun _ => 0, by simp [p, posEx, R, S], by simp [p, posEx]⟩
  · intro e he; simp [x] at he; subst he
    rintro ⟨g, hb, hh⟩
    simp [p, negEx] at hh
    have h1 := hb (R 0 1) (by simp [p])
    have h2 := hb (S 1) (by simp [p])
    simp [R, S, negEx, hh] at h1 h2
    omega
  · intro e _ ⟨g, hb, hh⟩
    exact ⟨g, fun α hα => by simp [x, q] at hα; subst hα; exact hb _ (by simp [p]), by
      simpa [x, q, p] using hh⟩

theorem q'_contained_p : x.Contained q' p := by
  intro e _ ⟨g, hb, hh⟩
  refine ⟨fun v => if v = 1 then g 0 else g v, ?_, ?_⟩
  · intro α hα; simp [p] at hα
    rcases hα with rfl | rfl | rfl
    · simpa [R] using hb (R 0 0) (by simp [q'])
    · simpa [R] using hb (R 0 0) (by simp [q'])
    · simpa [S] using hb (S 0) (by simp [q'])
  · simpa [p, q'] using hh

theorem q'_contained_q : x.Contained q' x.query := by
  intro e _ ⟨g, hb, hh⟩
  exact ⟨g, fun α hα => by simp [x, q] at hα; subst hα; exact hb _ (by simp [q']), by
    simpa [x, q, q'] using hh⟩

/-- `p ≺^cod_q q'`. -/
theorem p_lt_q' : x.CodLt x.query p q' := by
  constructor
  · intro e he hpq
    have hq : x.query.Holds e := by
      by_contra hq
      exact hpq ⟨fun h => absurd h hq, fun h => absurd (p_specCandidate.2.2 e he h) hq⟩
    have hp : ¬ p.Holds e := fun h => hpq ⟨fun _ => h, fun _ => hq⟩
    exact fun hiff => hp (q'_contained_p e he (hiff.1 hq))
  · intro hle
    let e : DataExample := ⟨[R 0 0, R 0 1, S 1], [0]⟩
    have he : x.IsExample e := by
      refine ⟨rfl, ?_⟩
      intro f hf; simp [e] at hf
      rcases hf with rfl | rfl | rfl
      · left; exact ⟨R 0 0, by simp [x, q], rfl, rfl⟩
      · left; exact ⟨R 0 0, by simp [x, q], rfl, rfl⟩
      · right; exact ⟨posEx, by simp [x], S 0, by simp [posEx], rfl, rfl⟩
    have hq : x.query.Holds e := ⟨fun _ => 0, by simp [x, q, e, R], by simp [x, q, e]⟩
    have hp : p.Holds e :=
      ⟨id, by simp [p, e, R, S], by simp [p, e]⟩
    have hq' : ¬ q'.Holds e := by
      rintro ⟨g, hb, hh⟩
      simp [q', e] at hh
      have := hb (S 0) (by simp [q'])
      simp [S, R, e, hh] at this
    exact hle e he (fun hiff => hq' (hiff.1 hq)) ⟨fun _ => hp, fun _ => hq⟩

/-- `q'` satisfies condition 2 of the conference Theorem 4.11 but is not a
`⪯^cod`-specialization: the conference theorem fails for unary queries. -/
theorem not_specialization : ¬ x.IsCodSpecialization q' :=
  fun h => h.2 p p_specCandidate p_lt_q'

end Thm411

#print axioms Thm411.wellFormed
#print axioms Thm411.cond2
#print axioms Thm411.not_specialization
