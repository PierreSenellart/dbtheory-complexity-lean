import Proof.Check

namespace Proof
open Problem Spec

variable {q : Instance}

theorem mem_posTerms {t : Term} : t ∈ posTerms q ↔
    (∃ a ∈ q.posAtoms, t ∈ a.args) ∨ (∃ e ∈ q.eqs, t = e.1 ∨ t = e.2) := by
  simp only [posTerms, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]

theorem posVar_iff {v : ℕ} : q.PosVar v ↔ Term.var v ∈ posTerms q := by
  rw [mem_posTerms, Instance.PosVar]
  simp only [Term.HasVar]
  constructor
  · rintro (h | ⟨e, he, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, Or.inl h1.symm⟩
    · exact Or.inr ⟨e, he, Or.inr h2.symm⟩
  · rintro (h | ⟨e, he, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, Or.inl h1.symm⟩
    · exact Or.inr ⟨e, he, Or.inr h2.symm⟩

theorem okT_const (c : ℕ) : okT q (.const c) = true := by
  simp [okT, termToSum]

theorem okT_var (v : ℕ) : okT q (.var v) = true ↔ q.PosVar v := by
  simp [okT, termToSum, posVar_iff]

theorem okT_iff {t : Term} : okT q t = true ↔ ∀ v, t.HasVar v → q.PosVar v := by
  cases t with
  | const c => simp [okT_const, Term.HasVar]
  | var v => simp [okT_var, Term.HasVar]

theorem wfB_iff : wfB q = true ↔ q.WellFormed := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_eq_false_iff, ne_eq,
    Instance.WellFormed, Atom.OverSchema]
  have h1 : (∀ p ∈ q.schema, ¬p.2 = 0) ↔ (∀ p ∈ q.schema, 0 < p.2) :=
    forall₂_congr fun _ _ => Nat.pos_iff_ne_zero.symm
  have h2 : (∀ p ∈ q.schema, ∀ p' ∈ q.schema, ¬p.1 = p'.1 ∨ p.2 = p'.2) ↔
      (∀ p ∈ q.schema, ∀ p' ∈ q.schema, p.1 = p'.1 → p.2 = p'.2) :=
    forall₂_congr fun _ _ => forall₂_congr fun _ _ => by tauto
  have h3 : (∀ v ∈ q.answer, ofSum (Sum.inr v) ∈ posTerms q) ↔ (∀ v ∈ q.answer, q.PosVar v) :=
    forall₂_congr fun v _ => (posVar_iff (q := q) (v := v)).symm
  have h4 : (∀ e ∈ q.neqs, okT q e.1 = true ∧ okT q e.2 = true) ↔
      (∀ e ∈ q.neqs, ∀ v, (e.1.HasVar v ∨ e.2.HasVar v) → q.PosVar v) := by
    refine forall₂_congr fun e _ => ?_
    rw [okT_iff, okT_iff]
    constructor
    · rintro ⟨ha, hb⟩ v (h | h)
      · exact ha v h
      · exact hb v h
    · intro h
      exact ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩
  rw [h1, h2, h3, h4]
  simp only [and_assoc]

/-! ### Paths -/

theorem validPath_cons_cons (x y : Term) (l : List Term) :
    validPath q (x :: y :: l) = true ↔
      ((x, y) ∈ q.eqs ∨ (y, x) ∈ q.eqs) ∧ validPath q (y :: l) = true := by
  simp [validPath]

theorem validPath_iff {l : List Term} :
    validPath q l = true ↔ l.IsChain (fun x y => (x, y) ∈ q.eqs ∨ (y, x) ∈ q.eqs) := by
  induction l with
  | nil => simp [validPath]
  | cons x l ih =>
    cases l with
    | nil => simp [validPath]
    | cons y l =>
      rw [validPath_cons_cons, ih, List.isChain_cons_cons]

/-- Equalities of `Φ₁` hold under `h`. -/
def EqsHold (q : Instance) (h : ℕ → ℕ) : Prop := ∀ e ∈ q.eqs, e.1.eval h = e.2.eval h

theorem eval_eq_of_validPath {h : ℕ → ℕ} (hh : EqsHold q h) :
    ∀ (l : List Term) (s t : Term), validPath q l = true → l.head? = some s →
      l.reverse.head? = some t → s.eval h = t.eval h
  | [], _, _, _, hs, _ => by simp at hs
  | [x], s, t, _, hs, ht => by
    simp at hs ht; subst hs; subst ht; rfl
  | x :: y :: l, s, t, hv, hs, ht => by
    rw [validPath_cons_cons] at hv
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have hxy : x.eval h = y.eval h := by
      rcases hv.1 with h1 | h1
      · exact hh _ h1
      · exact (hh _ h1).symm
    rw [hxy]
    refine eval_eq_of_validPath hh (y :: l) y t hv.2 rfl ?_
    rw [List.head?_reverse] at ht ⊢
    simpa using ht

theorem eval_eq_of_conn {h : ℕ → ℕ} (hh : EqsHold q h) {paths : List (List Term)}
    (hv : ∀ l ∈ paths, validPath q l = true) {s t : Term} (hc : conn paths s t = true) :
    s.eval h = t.eval h := by
  simp only [conn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨l, hl, hs, ht⟩ := hc
  exact eval_eq_of_validPath hh l s t (hv l hl) hs ht

theorem zip_get {α β : Type} {P : α × β → Prop} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length) (h : ∀ x ∈ l₁.zip l₂, P x) (i : ℕ) (hi : i < l₁.length) :
    P (l₁[i], l₂[i]'(hlen ▸ hi)) := by
  have hi' : i < (l₁.zip l₂).length := by simp only [List.length_zip, hlen] at hi ⊢; omega
  have := h _ (List.getElem_mem hi')
  simpa [List.getElem_zip] using this

/-! ### Soundness -/

theorem eval_mapT (h : ℕ → ℕ) (G : List (Term × Term)) (t : Term) :
    (mapT q G t).eval h =
      t.eval (fun v => if Term.var v ∈ posTerms q then h v else (lookupG G (.var v)).eval h) := by
  cases t with
  | const c => simp [mapT, okT_const, Term.eval]
  | var v =>
    by_cases hv : Term.var v ∈ posTerms q
    · have : okT q (.var v) = true := (okT_var v).2 (posVar_iff.2 hv)
      simp [mapT, this, Term.eval, hv]
    · have : okT q (.var v) = false := by
        rw [← Bool.not_eq_true, okT_var, posVar_iff]; exact hv
      simp [mapT, this, Term.eval, hv]

theorem check_sound (q : Instance) (w : W) (hc : check (q, w) = true) : ¬ IsYes q := by
  rcases w with ⟨⟨s, t⟩, B, G, ps, paths⟩
  rintro ⟨hwf, D, -, c, h, -, hpos, heq, hneq, hneg⟩
  have hhold : EqsHold q h := heq
  simp only [check, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true] at hc
  rcases hc with hc | ⟨hv, hc⟩
  · rw [← Bool.not_eq_true, wfB_iff] at hc; exact hc hwf
  rcases hc with hc | hc
  · simp only [checkAB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hconn, hcase⟩ := hc
    have he := eval_eq_of_conn hhold hv hconn
    rcases hcase with ⟨⟨h1, h2⟩, h3⟩ | hmem
    · cases s <;> cases t <;> simp_all [termToSum, Term.eval]
    · exact hneq _ hmem he
  · simp only [checkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hB, hlen⟩, hzip⟩ := hc
    refine hneg _ hB ⟨fun v => if Term.var v ∈ posTerms q then h v else
      (lookupG G (.var v)).eval h, fun v hv => by simp [posVar_iff.1 hv], fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hz := zip_get hlen hzip i hi
    set_option linter.unusedSimpArgs false in
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hz
    obtain ⟨⟨⟨hp, hpred⟩, hlen'⟩, hargs⟩ := hz
    convert hpos _ hp using 1
    simp only [Atom.eval, hpred, Fact.mk.injEq, true_and]
    apply List.ext_getElem (by simpa using hlen')
    intro j hj1 hj2
    simp only [List.getElem_map]
    rw [← eval_mapT]
    have hlen'' : ((B[i]).args.map (mapT q G)).length =
        (ps[i]'(hlen ▸ hi)).args.length := by simpa using hlen'
    have := zip_get hlen'' hargs j (by simpa using hj1)
    simp only [List.getElem_map] at this
    exact eval_eq_of_conn hhold hv this

end Proof
