import Spec

/-!
# The semantic core: ⪯^cod-generalizations and the product query

Theorem 4.4(1) of the paper, specialised to positive examples: `q'` is a
⪯^cod-generalization for `(q, E⁺)` iff it is in the language, fits `E⁺ ∪ {e_q}`, and is
contained in the product query `q*` whose canonical example is the direct product of
`e_q` and the examples of `E⁺` (the most-specific fitting CQ).
-/

namespace Core

open Problem

noncomputable section

/-! ### Chandra–Merlin -/

/-- `p ⊆ q` iff `q` maps into the canonical example of `p`. -/
theorem contained_iff (p q : CQ) : Contained p q ↔ q.Answers p.body.toFinset p.head := by
  constructor
  · intro h
    apply h
    refine ⟨id, by simp, fun α hα => ?_⟩
    simpa using hα
  · rintro ⟨g, hg, hb⟩ I a ⟨h, hh, hI⟩
    refine ⟨h ∘ g, ?_, ?_⟩
    · rw [← List.map_map, hg, hh]
    · intro β hβ
      have h1 := hb β hβ
      rw [List.mem_toFinset] at h1
      have h2 := hI _ h1
      simpa [List.map_map] using h2

theorem contained_trans {a b c : CQ} (h1 : Contained a b) (h2 : Contained b c) : Contained a c :=
  fun I t h => h2 I t (h1 I t h)

/-! ### Containment of difference between queries containing `q` -/

theorem codLE_of_contained {q a b : CQ} (hqa : Contained q a) (hab : Contained a b) :
    CodLE q a b := by
  intro e he
  simp only [Set.mem_symmDiff, denot, Set.mem_ofPred_eq] at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (hqa _ _ h1) h2
  · exact Or.inr ⟨hab _ _ h1, h2⟩

theorem contained_of_codLE {q a b : CQ} (hqb : Contained q b) (h : CodLE q a b) :
    Contained a b := by
  intro I t ha
  by_cases hq : q.Answers I t
  · exact hqb I t hq
  · have : (⟨I, t⟩ : DataExample) ∈ symmDiff (denot q) (denot a) := by
      simp only [Set.mem_symmDiff, denot, Set.mem_ofPred_eq]
      exact Or.inr ⟨ha, hq⟩
    have h2 := h this
    simp only [Set.mem_symmDiff, denot, Set.mem_ofPred_eq] at h2
    rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact absurd h3 hq
    · exact h3

/-! ### The product -/

/-- Coding of lists of values as values. -/
def code (l : List ℕ) : ℕ := Encodable.encode l

/-- Decoding of values as lists of values. -/
def uncode (v : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) v).getD []

@[simp] theorem uncode_code (l : List ℕ) : uncode (code l) = l := by
  simp [code, uncode]

theorem code_injective : Function.Injective code := fun a b h => by
  rw [← uncode_code a, ← uncode_code b, h]

/-- The `i`-th column of a list of facts. -/
def col (sec : List Fact) (i : ℕ) : ℕ := code (sec.map fun f => f.args.getD i 0)

/-- The product fact of a section (one fact per factor), if all its facts have the same
relation symbol and arity. -/
def secAtom : List Fact → Option Atom
  | [] => none
  | f :: s =>
    if (f :: s).all (fun g => decide (g.rel = f.rel ∧ g.args.length = f.args.length)) then
      some ⟨f.rel, (List.range f.args.length).map (col (f :: s))⟩
    else none

/-- The facts of the product of a list of examples. -/
def prodBody (es : List DataExample) : List Atom :=
  (List.sections (es.map fun e => e.facts.toList)).filterMap secAtom

/-- The tuple of the product of a list of examples, of length `k`. -/
def prodHead (es : List DataExample) (k : ℕ) : List ℕ :=
  (List.range k).map fun i => code (es.map fun e => e.tuple.getD i 0)

/-- The canonical example of a CQ. -/
def canonEx (q : CQ) : DataExample := ⟨q.body.toFinset, q.head⟩

/-- The factors of the product: `e_q` and the positive examples. -/
def factors (q : CQ) (pos : List DataExample) : List DataExample := canonEx q :: pos

/-- The product query `q*`: its canonical example is `e_q × Π E⁺`. -/
def qstar (q : CQ) (pos : List DataExample) : CQ :=
  ⟨prodHead (factors q pos) q.head.length, prodBody (factors q pos)⟩

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : β) (d' : α)
    (h : i < l.length) : (l.map f).getD i d = f (l.getD i d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]
  simp

theorem mem_secAtom {sec : List Fact} {α : Atom} (h : secAtom sec = some α) :
    ∃ f s, sec = f :: s ∧ (∀ g ∈ sec, g.rel = f.rel ∧ g.args.length = f.args.length) ∧
      α = ⟨f.rel, (List.range f.args.length).map (col sec)⟩ := by
  match sec, h with
  | f :: s, h =>
    simp only [secAtom] at h
    split at h
    · next hall =>
      simp only [Option.some.injEq] at h
      refine ⟨f, s, rfl, ?_, h.symm⟩
      intro g hg
      have := List.all_eq_true.mp hall g hg
      simpa using this
    · simp at h

/-- The universal property of the product: a query fitting every factor maps into it. -/
theorem answers_prod {p : CQ} {es : List DataExample} (hne : es ≠ [])
    (hes : ∀ e ∈ es, p.Answers e.facts e.tuple) :
    p.Answers (prodBody es).toFinset (prodHead es p.head.length) := by
  have hes' : ∀ j : Fin es.length, ∃ h : ℕ → ℕ, p.head.map h = es[j].tuple ∧
      ∀ α ∈ p.body, (⟨α.rel, α.args.map h⟩ : Fact) ∈ es[j].facts :=
    fun j => hes _ (List.getElem_mem _)
  choose H hH using hes'
  let g : ℕ → ℕ := fun v => code (List.ofFn fun j => H j v)
  have hmapes : ∀ (f : DataExample → ℕ), es.map f = List.ofFn fun j : Fin es.length => f es[j] := by
    intro f
    conv_lhs => rw [← List.ofFn_getElem (xs := es)]
    rw [List.map_ofFn]
    rfl
  refine ⟨g, ?_, ?_⟩
  · unfold prodHead
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map] at h1
    rw [hmapes]
    simp only [g]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_ofFn]
    rw [← (hH ⟨j, by simpa using hj1⟩).1]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    simp
  · intro α hα
    rw [List.mem_toFinset]
    unfold prodBody
    rw [List.mem_filterMap]
    let sec : List Fact := List.ofFn fun j : Fin es.length => ⟨α.rel, α.args.map (H j)⟩
    refine ⟨sec, ?_, ?_⟩
    · rw [List.mem_sections, List.forall₂_iff_get]
      refine ⟨by simp [sec], ?_⟩
      intro i h1 h2
      simp only [List.get_eq_getElem, sec, List.getElem_ofFn, List.getElem_map, Finset.mem_toList]
      exact (hH ⟨i, by simpa [sec] using h1⟩).2 α hα
    · obtain ⟨e0, rest, hes0⟩ := List.exists_cons_of_ne_nil hne
      have hlen : 0 < es.length := by rw [hes0]; simp
      have hsec : sec = ⟨α.rel, α.args.map (H ⟨0, hlen⟩)⟩ ::
          (List.ofFn fun j : Fin (es.length - 1) =>
            (⟨α.rel, α.args.map (H ⟨j.1 + 1, by omega⟩)⟩ : Fact)) := by
        apply List.ext_getElem (by simp [sec]; omega)
        intro i h1 h2
        cases i with
        | zero => simp [sec]
        | succ i => simp [sec]
      rw [hsec]
      simp only [secAtom]
      rw [if_pos (hc := ?_)]
      · rw [← hsec]
        simp only [Option.some.injEq, List.length_map]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, col, g]
        congr 1
        apply List.ext_getElem (by simp [sec])
        intro j hj1 hj2
        simp only [sec, List.getElem_map, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ (by simpa using h2)]
        simp
      · rw [List.all_eq_true]
        intro gg hgg
        rw [← hsec] at hgg
        simp only [sec, List.mem_ofFn] at hgg
        obtain ⟨j, rfl⟩ := hgg
        simp

/-- The projections of the product: the product query fits each factor. -/
theorem prod_answers {es : List DataExample} {k : ℕ} (hk : ∀ e ∈ es, e.tuple.length = k)
    {j : ℕ} (hj : j < es.length) :
    (⟨prodHead es k, prodBody es⟩ : CQ).Answers es[j].facts es[j].tuple := by
  refine ⟨fun v => (uncode v).getD j 0, ?_, ?_⟩
  · unfold prodHead
    apply List.ext_getElem (by simp [hk _ (List.getElem_mem hj)])
    intro i h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, uncode_code]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ h2]
  · intro α hα
    unfold prodBody at hα
    rw [List.mem_filterMap] at hα
    obtain ⟨sec, hsec, hα⟩ := hα
    obtain ⟨f, s, rfl, hall, rfl⟩ := mem_secAtom hα
    rw [List.mem_sections, List.forall₂_iff_get] at hsec
    obtain ⟨hlen, hmem⟩ := hsec
    have hj' : j < (f :: s).length := by rw [hlen]; simpa using hj
    have hfj := hmem j hj' (by simpa using hj)
    simp only [List.get_eq_getElem, List.getElem_map, Finset.mem_toList] at hfj
    obtain ⟨hr, hl⟩ := hall _ (List.getElem_mem hj')
    have : (⟨f.rel, ((List.range f.args.length).map (col (f :: s))).map
        (fun v => (uncode v).getD j 0)⟩ : Fact) = (f :: s)[j] := by
      cases hh : (f :: s)[j] with
      | mk r a =>
        rw [hh] at hr hl
        simp only at hr hl
        congr 1
        · exact hr.symm
        · apply List.ext_getElem (by simp [hl])
          intro i h1 h2
          simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, col,
            uncode_code]
          rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, hh]
          simp only
          rw [List.getD_eq_getElem _ _ h2]
    rw [this]
    exact hfj

/-! ### Fitting `E⁺ ∪ {e_q}` -/

theorem genCond_iff (q p : CQ) (pos : List DataExample) :
    GenCond q pos p ↔ ∀ e ∈ factors q pos, p.Answers e.facts e.tuple := by
  simp only [GenCond, FitsPos, factors, List.mem_cons, forall_eq_or_imp, contained_iff, canonEx]
  exact and_comm

theorem tuple_length_of_answers {p : CQ} {I : Finset Fact} {a : List ℕ}
    (h : p.Answers I a) : a.length = p.head.length := by
  obtain ⟨g, hg, -⟩ := h
  rw [← hg, List.length_map]

/-- The product query fits `E⁺ ∪ {e_q}` as soon as some query of the arity of `q` does. -/
theorem genCond_qstar {q p : CQ} {pos : List DataExample} (hp : GenCond q pos p)
    (hl : p.head.length = q.head.length) : GenCond q pos (qstar q pos) := by
  rw [genCond_iff] at hp ⊢
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact prod_answers (fun e he => (tuple_length_of_answers (hp e he)).trans hl) hj

/-- The product query is contained in every query fitting `E⁺ ∪ {e_q}`. -/
theorem qstar_contained {q p : CQ} {pos : List DataExample} (hp : GenCond q pos p)
    (hl : p.head.length = q.head.length) : Contained (qstar q pos) p := by
  rw [contained_iff]
  rw [genCond_iff] at hp
  have := answers_prod (by simp [factors]) hp
  rw [hl] at this
  exact this

theorem qstar_safe {q p : CQ} {pos : List DataExample} (hp : GenCond q pos p)
    (hl : p.head.length = q.head.length) (hs : p.Safe) : (qstar q pos).Safe := by
  rw [genCond_iff] at hp
  obtain ⟨g, hg, hb⟩ := answers_prod (by simp [factors]) hp
  rw [hl] at hg
  intro v hv
  change v ∈ prodHead (factors q pos) q.head.length at hv
  rw [← hg] at hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  obtain ⟨α, hα, hu'⟩ := hs u hu
  have := hb α hα
  rw [List.mem_toFinset] at this
  exact ⟨_, this, List.mem_map_of_mem hu'⟩

theorem qstar_inSchema {q : CQ} {pos : List DataExample} {α : Atom}
    (hα : α ∈ (qstar q pos).body) : InSchema q pos α.rel α.args.length := by
  change α ∈ prodBody (factors q pos) at hα
  unfold prodBody at hα
  rw [List.mem_filterMap] at hα
  obtain ⟨sec, hsec, hα⟩ := hα
  obtain ⟨f, s, rfl, hall, rfl⟩ := mem_secAtom hα
  rw [List.mem_sections] at hsec
  have h0 : f ∈ q.body := by
    cases hsec with
    | cons h _ => simpa [factors, canonEx] using h
  show InSchema q pos f.rel ((List.range f.args.length).map (col (f :: s))).length
  exact ⟨f, Or.inl h0, rfl, by simp⟩

theorem qstar_inLanguage {q p : CQ} {pos : List DataExample} (hp : GenCond q pos p)
    (hpl : InLanguage q pos p) : InLanguage q pos (qstar q pos) :=
  ⟨qstar_safe hp hpl.2.1 hpl.1, by simp [qstar, prodHead], fun α hα => qstar_inSchema hα⟩

/-! ### The characterization -/

/-- **Theorem 4.4(1), positive examples**: `q'` is a ⪯^cod-generalization iff it is in the
language, fits `E⁺ ∪ {e_q}`, and is contained in the product query. -/
theorem isCodGeneralization_iff (q q' : CQ) (pos : List DataExample) :
    IsCodGeneralization q pos q' ↔
      InLanguage q pos q' ∧ GenCond q pos q' ∧ Contained q' (qstar q pos) := by
  constructor
  · rintro ⟨hL, hG, hno⟩
    refine ⟨hL, hG, ?_⟩
    have hQG := genCond_qstar hG hL.2.1
    have hQL := qstar_inLanguage hG hL
    have hQc := qstar_contained hG hL.2.1
    have hle : CodLE q (qstar q pos) q' := codLE_of_contained hQG.2 hQc
    by_contra hcon
    apply hno
    refine ⟨qstar q pos, hQL, hQG, hle, fun h => hcon ?_⟩
    exact contained_of_codLE hQG.2 h
  · rintro ⟨hL, hG, hc⟩
    refine ⟨hL, hG, ?_⟩
    rintro ⟨q'', hL'', hG'', hle, hnle⟩
    apply hnle
    exact codLE_of_contained hG.2 (contained_trans hc (qstar_contained hG'' hL''.2.1))

theorem isYes_iff (x : Instance) :
    IsYes x ↔ WellFormed x ∧ InLanguage x.q x.pos x.cand ∧ GenCond x.q x.pos x.cand ∧
      (qstar x.q x.pos).Answers x.cand.body.toFinset x.cand.head := by
  rw [IsYes, isCodGeneralization_iff, contained_iff]

end

end Core
