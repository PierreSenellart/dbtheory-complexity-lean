import Problem

/-!
# Partial results: specialization existence is fitting existence plus a positive check

Checked part of the paper's argument (proof of Theorem 5.17 of the full version): there is an
`⪯^edit-dist`-specialization for a well-formed `(q, E)` iff `q` fits `E⁺` and some CQ of the
query language `L` fits `E`.  This is the combinatorial step; the complexity bounds are not
proved here (see `REPORT.md`).
-/

namespace Problem

open Classical

/-- Minimality: since edit distances are natural numbers, a fitting CQ below `q` yields a
specialization. -/
theorem isSpecialization_exists_of (x : Instance)
    (h : ∃ q', x.InL q' ∧ x.FitsBelow q') : ∃ q', x.IsSpecialization q' := by
  let P : ℕ → Prop := fun n => ∃ q', x.InL q' ∧ x.FitsBelow q' ∧ editDist x.query q' = n
  have hP : ∃ n, P n := by
    obtain ⟨q', h1, h2⟩ := h
    exact ⟨_, q', h1, h2, rfl⟩
  obtain ⟨q', h1, h2, h3⟩ := Nat.find_spec hP
  refine ⟨q', h1, h2, ?_⟩
  rintro ⟨q'', g1, g2, g3, g4⟩
  have hlt : editDist x.query q'' < Nat.find hP := by
    unfold EditLe at g3 g4; omega
  exact Nat.find_min hP hlt ⟨q'', g1, g2, rfl⟩

/-- Renaming of the variables of `r`: answer variables go to those of `q`, the other
variables are shifted by `N`. -/
def σ (qh rh : List ℕ) (N : ℕ) (v : ℕ) : ℕ :=
  if v ∈ rh then qh.getD (rh.idxOf v) 0 else v + N

/-- A bound on all variables of `q`. -/
def bound (q : CQ) : ℕ := (q.head ++ q.body.flatMap Prod.snd).sum + 1

theorem lt_bound_head {q : CQ} {v : ℕ} (hv : v ∈ q.head) : v < bound q := by
  have := List.le_sum_of_mem (List.mem_append_left (q.body.flatMap Prod.snd) hv)
  unfold bound; omega

theorem lt_bound_body {q : CQ} {α : Atom} (hα : α ∈ q.body) {v : ℕ} (hv : v ∈ α.2) :
    v < bound q := by
  have hm : v ∈ q.head ++ q.body.flatMap Prod.snd :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨α, hα, hv⟩)
  have := List.le_sum_of_mem hm
  unfold bound; omega

/-- The conjunction `q ∧ r`, with `r`'s variables renamed apart and its answer variables
identified with those of `q`. -/
def conj (q r : CQ) : CQ :=
  ⟨q.head, q.body ++ r.body.map fun α => (α.1, α.2.map (σ q.head r.head (bound q)))⟩

theorem map_σ_head {qh rh : List ℕ} (N : ℕ) (hn : rh.Nodup) (hl : rh.length = qh.length) :
    rh.map (σ qh rh N) = qh := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, σ, List.getElem_mem, ite_true]
  rw [List.Nodup.idxOf_getElem hn i (by simpa using h1)]
  simp [h2]

theorem answers_mono {q : CQ} {I : Finset Atom} {a : List ℕ} (h : ℕ → ℕ)
    (hh : IsHom q.canonical q.head I a h) {q' : CQ} (hsub : ∀ α ∈ q'.body, α ∈ q.body)
    (hhead : q'.head = q.head) : Answers q' I a :=
  ⟨h, fun f hf => hh.1 f (by simp [CQ.canonical] at hf ⊢; exact hsub f hf), hhead ▸ hh.2⟩

theorem conj_contained (q r : CQ) : Contained (conj q r) q := by
  rintro I a ⟨h, hh⟩
  exact ⟨h, fun f hf => hh.1 f (by simp [CQ.canonical, conj] at hf ⊢; exact Or.inl hf), hh.2⟩

theorem answers_of_answers_conj (q r : CQ) (hn : r.head.Nodup)
    (hl : r.head.length = q.head.length) {I : Finset Atom} {a : List ℕ}
    (h : Answers (conj q r) I a) : Answers r I a := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨h ∘ σ q.head r.head (bound q), fun f hf => ?_, ?_⟩
  · have := h1 (f.1, f.2.map (σ q.head r.head (bound q)))
      (by simp [CQ.canonical, conj] at hf ⊢; exact Or.inr ⟨f.2, hf, rfl⟩)
    simpa [List.map_map] using this
  · rw [← List.map_map, map_σ_head _ hn hl]; exact h2

theorem answers_conj (q r : CQ) (hn : r.head.Nodup) (hl : r.head.length = q.head.length)
    {I : Finset Atom} {a : List ℕ} (hq : Answers q I a) (hr : Answers r I a) :
    Answers (conj q r) I a := by
  obtain ⟨g, g1, g2⟩ := hq
  obtain ⟨k, k1, k2⟩ := hr
  let h : ℕ → ℕ := fun v => if v < bound q then g v else k (v - bound q)
  have hσ : ∀ u, h (σ q.head r.head (bound q) u) = k u := by
    intro u
    by_cases hu : u ∈ r.head
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi' : i < q.head.length := hl ▸ hi
      simp only [h, σ, hu, ite_true, List.Nodup.idxOf_getElem hn i hi,
        List.getD_eq_getElem _ _ hi']
      simp only [show q.head[i] < bound q from lt_bound_head (List.getElem_mem hi'), ite_true]
      have e1 : (q.head.map g)[i]'(by simpa using hi') = a[i]'(by
        rw [← g2]; simpa using hi') := by simp [g2]
      have e2 : (r.head.map k)[i]'(by simpa using hi) = a[i]'(by
        rw [← g2]; simpa using hi') := by simp [k2]
      simp only [List.getElem_map] at e1 e2
      rw [e1, e2]
    · simp [h, σ, hu]
  have hq' : ∀ v ∈ q.head, h v = g v := fun v hv => by simp [h, lt_bound_head hv]
  refine ⟨h, fun f hf => ?_, ?_⟩
  · simp only [CQ.canonical, conj, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
      List.mem_map] at hf
    rcases hf with hf | ⟨β, hβ, rfl⟩
    · have := g1 f (by simpa [CQ.canonical] using hf)
      have e : f.2.map h = f.2.map g :=
        List.map_congr_left fun v hv => by simp [h, lt_bound_body hf hv]
      rw [e]; exact this
    · have := k1 β (by simpa [CQ.canonical] using hβ)
      simpa [List.map_map, Function.comp_def, hσ] using this
  · show q.head.map h = a
    rw [List.map_congr_left hq', g2]

theorem allAtoms_query {x : Instance} {α : Atom} (h : α ∈ x.query.body) : α ∈ x.allAtoms := by
  simp [Instance.allAtoms, h]

/-- The combinatorial core of the proof of Theorem 5.17 (specialization case): a
well-formed `(q, E)` has an `⪯^edit-dist`-specialization iff `q` fits `E⁺` and some CQ of
`L` fits `E`. -/
theorem isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ (∀ e ∈ x.pos, Answers x.query e.facts.toFinset e.tuple) ∧
      ∃ r, x.InL r ∧ Fits r x.pos x.neg := by
  constructor
  · rintro ⟨hw, q', h1, ⟨hf, hc⟩, -⟩
    exact ⟨hw, fun e he => hc _ _ (hf.1 e he), q', h1, hf⟩
  · rintro ⟨hw, hpos, r, hr, hfit⟩
    refine ⟨hw, isSpecialization_exists_of x ⟨conj x.query r, ?_, ?_, conj_contained _ _⟩⟩
    · obtain ⟨hl, hn, -, hs⟩ := hr
      refine ⟨rfl, hw.2.1, fun v hv => ?_, fun α hα => ?_⟩
      · obtain ⟨α, hα, hv⟩ := hw.2.2.1 v hv
        exact ⟨α, by simp [conj, hα], hv⟩
      · simp only [conj, List.mem_append, List.mem_map] at hα
        rcases hα with hα | ⟨β, hβ, rfl⟩
        · exact ⟨α, allAtoms_query hα, rfl, rfl⟩
        · obtain ⟨γ, hγ, e1, e2⟩ := hs β hβ
          exact ⟨γ, hγ, e1, by simpa using e2⟩
    · obtain ⟨hl, hn, -, -⟩ := hr
      exact ⟨fun e he => answers_conj _ _ hn hl (hpos e he) (hfit.1 e he),
        fun e he ha => hfit.2 e he (answers_of_answers_conj _ _ hn hl ha)⟩

end Problem
