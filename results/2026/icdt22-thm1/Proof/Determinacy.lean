import Problem

/-!
# Determinacy for the start/end construction (the core of the proof of Theorem 1)

If the query accepts exactly the words `st · u · en` with `u` over the other symbols, and
every view is contained in the query, then the view determines the query (under any of
the three semantics) iff every word `st · u · en` is accepted by some view automaton.
This is the paper's argument "Proposition 20 implies that {A'ᵢ} ↠ A iff
L(A₁) ∪ … ∪ L(Aₙ) is universal", done directly on Definition 13.
-/

namespace Thm1

open Problem

/-! ### The path database of a word -/

/-- The database consisting of a single path labeled by `w` (one label per edge). -/
def pathDB (w : List ℕ) : Database where
  nodes := Finset.range (w.length + 1)
  edges := Finset.range w.length
  src := id
  tgt := fun e => e + 1
  lbl := fun e => {w.getD e 0}

/-- The empty database. -/
def emptyDB : Database := ⟨∅, ∅, id, id, fun _ => ∅⟩

/-- The steps of the path from `j`, of length `l`. -/
def pathSteps (w : List ℕ) (j l : ℕ) : List (ℕ × Finset ℕ × ℕ) :=
  (List.range' j l).map (fun e => (e, {w.getD e 0}, e + 1))

theorem stepsIn_pathDB (w : List ℕ) :
    ∀ (steps : List (ℕ × Finset ℕ × ℕ)) (x : ℕ), x ≤ w.length → Walk.StepsIn (pathDB w) x steps →
      steps = pathSteps w x steps.length ∧ x + steps.length ≤ w.length
  | [], x, hx, _ => by simp [pathSteps]; omega
  | (e, L, y) :: rest, x, _, h => by
      obtain ⟨he, hs, ht, hl, _hy, hrest⟩ := h
      simp only [pathDB, Finset.mem_range, id] at he hs ht hl
      subst hs ht hl
      obtain ⟨h1, h2⟩ := stepsIn_pathDB w rest (e + 1) (by omega) hrest
      refine ⟨?_, by simp; omega⟩
      simp only [List.length_cons, pathSteps, List.range'_succ, List.map_cons]
      rw [h1]
      simp [pathSteps]

theorem stepsIn_pathSteps (w : List ℕ) :
    ∀ (l x : ℕ), x + l ≤ w.length → Walk.StepsIn (pathDB w) x (pathSteps w x l)
  | 0, x, _ => by simp [pathSteps, Walk.StepsIn]
  | l + 1, x, h => by
      simp only [pathSteps, List.range'_succ, List.map_cons]
      refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
      · simp [pathDB]; omega
      · simp [pathDB]; omega
      · exact stepsIn_pathSteps w l (x + 1) (by omega)

theorem map_range'_getD (w : List ℕ) :
    ∀ (l x : ℕ), x + l ≤ w.length →
      (List.range' x l).map (fun e => w.getD e 0) = (w.drop x).take l
  | 0, x, _ => by simp
  | l + 1, x, h => by
      rw [List.range'_succ, List.map_cons, List.drop_eq_getElem_cons (by omega),
        List.take_succ_cons, map_range'_getD w l (x + 1) (by omega),
        List.getD_eq_getElem _ _ (by omega)]

theorem hasLabel_pathSteps (w : List ℕ) (x : ℕ) :
    ∀ (l : ℕ) (v : List ℕ), (⟨x, pathSteps w x l⟩ : Walk).HasLabel v ↔
      v = (List.range' x l).map (fun e => w.getD e 0) := by
  intro l
  induction l generalizing x with
  | zero => intro v; simp [Walk.HasLabel, pathSteps]
  | succ l ih =>
      intro v
      have := ih (x + 1)
      simp only [Walk.HasLabel, pathSteps] at this ⊢
      rw [List.range'_succ, List.map_cons, List.map_cons]
      cases v with
      | nil => simp
      | cons a v =>
          rw [List.forall₂_cons, this v]
          simp

/-! ### The main lemma -/

section Main

variable {k st en : ℕ} {Q : Automaton}

/-- The letters other than the two markers. -/
def Inner (k st en : ℕ) (a : ℕ) : Prop := a < k ∧ a ≠ st ∧ a ≠ en

theorem answers_sub (X : Semantics) (A : Automaton) (D : Database) :
    answers X A D ⊆ matchSet A D := by
  cases X
  · exact fun _ h => h
  · exact fun _ h => h.1
  · exact fun _ h => h.1

theorem answers_emptyDB (X : Semantics) (A : Automaton) : answers X A emptyDB = ∅ := by
  ext π
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := (answers_sub X A emptyDB h).1.1
  simp [emptyDB] at this

/-- In the path database of `st · u · en`, the only walk whose label has the shape
`st · u' · en` is the full path. -/
theorem walk_eq_full {u : List ℕ} (hne : st ≠ en) (hu : ∀ a ∈ u, Inner k st en a)
    {π : Walk} (hπ : π.IsIn (pathDB (st :: (u ++ [en])))) {v u' : List ℕ}
    (hv : π.HasLabel v) (hv' : v = st :: (u' ++ [en])) :
    π = ⟨0, pathSteps (st :: (u ++ [en])) 0 (u.length + 2)⟩ := by
  set w := st :: (u ++ [en]) with hw
  have hwl : w.length = u.length + 2 := by simp [hw]
  obtain ⟨start, steps⟩ := π
  have hs0 : start ≤ w.length := by
    have := hπ.1; simp only [pathDB, Finset.mem_range] at this; omega
  obtain ⟨h1, h2⟩ := stepsIn_pathDB w steps start hs0 hπ.2

  set l := steps.length
  have hlab : (⟨start, pathSteps w start l⟩ : Walk).HasLabel v := by rw [← h1]; exact hv
  rw [hasLabel_pathSteps, map_range'_getD w l start h2] at hlab
  rw [hlab] at hv'
  -- `st` does not occur after position 0, `en` does not occur before the last position
  have hst_tail : st ∉ w.tail := by
    simp only [hw, List.tail_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h => (hu st h).2.1 rfl, hne⟩
  have hen_init : en ∉ w.dropLast := by
    rw [hw, ← List.cons_append, List.dropLast_concat]
    simp only [List.mem_cons, not_or]
    exact ⟨fun h => hne h.symm, fun h => (hu en h).2.2 rfl⟩
  have hstart : start = 0 := by
    by_contra h0
    have hmem : st ∈ (w.drop start).take l := by rw [hv']; simp
    have : List.Sublist ((w.drop start).take l) w.tail := by
      refine (List.take_sublist _ _).trans ?_
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [← List.drop_tail]
      exact List.drop_sublist _ _
    exact hst_tail (this.subset hmem)
  subst hstart
  have hl : l = u.length + 2 := by
    by_contra hl
    have hlt : l ≤ w.length - 1 := by omega
    have hmem : en ∈ (w.drop 0).take l := by rw [hv']; simp
    have : List.Sublist ((w.drop 0).take l) w.dropLast := by
      rw [List.drop_zero, List.dropLast_eq_take]
      exact (List.take_prefix_take_left hlt).sublist
    exact hen_init (this.subset hmem)
  rw [h1, hl]

theorem hasLabel_full (w : List ℕ) (v : List ℕ) :
    (⟨0, pathSteps w 0 w.length⟩ : Walk).HasLabel v ↔ v = w := by
  rw [hasLabel_pathSteps, map_range'_getD w _ 0 (by omega)]
  simp

variable {V : List Automaton}

theorem matches_mono {A : Automaton} (hA : ∀ w, A.Accepts w → Q.Accepts w) {π : Walk}
    (h : π.Matches A) : π.Matches Q := by
  obtain ⟨w, hw, ha⟩ := h
  exact ⟨w, hw, hA w ha⟩

/-- Under universality, every answer to the query is an answer to some view. -/
theorem answers_view_of_univ (X : Semantics)
    (hQ : ∀ w, Q.Accepts w ↔ ∃ u, w = st :: (u ++ [en]) ∧ ∀ a ∈ u, Inner k st en a)
    (hV : ∀ A ∈ V, ∀ w, A.Accepts w → Q.Accepts w)
    (hU : ∀ u : List ℕ, (∀ a ∈ u, Inner k st en a) → ∃ A ∈ V, A.Accepts (st :: (u ++ [en])))
    (D : Database) (π : Walk) (h : π ∈ answers X Q D) : ∃ A ∈ V, π ∈ answers X A D := by
  have hm := answers_sub X Q D h
  obtain ⟨hin, w, hw, hacc⟩ := hm
  obtain ⟨u, rfl, hu⟩ := (hQ _).1 hacc
  obtain ⟨A, hA, hAacc⟩ := hU u hu
  have hmA : π ∈ matchSet A D := ⟨hin, _, hw, hAacc⟩
  refine ⟨A, hA, ?_⟩
  cases X with
  | walk => exact hmA
  | trail => exact ⟨hmA, h.2⟩
  | short =>
      refine ⟨hmA, fun π' hπ' hs ht => h.2 π' ⟨hπ'.1, matches_mono (hV A hA) hπ'.2⟩ hs ht⟩

theorem answers_sub_of_views (X : Semantics)
    (hQ : ∀ w, Q.Accepts w ↔ ∃ u, w = st :: (u ++ [en]) ∧ ∀ a ∈ u, Inner k st en a)
    (hV : ∀ A ∈ V, ∀ w, A.Accepts w → Q.Accepts w)
    (hU : ∀ u : List ℕ, (∀ a ∈ u, Inner k st en a) → ∃ A ∈ V, A.Accepts (st :: (u ++ [en])))
    (D₁ D₂ : Database) (hviews : ∀ A ∈ V, answers X A D₁ = answers X A D₂) :
    answers X Q D₁ ⊆ answers X Q D₂ := by
  intro π h
  obtain ⟨A, hA, hπA⟩ := answers_view_of_univ X hQ hV hU D₁ π h
  rw [hviews A hA] at hπA
  have hm2 : π ∈ matchSet Q D₂ :=
    ⟨(answers_sub X A D₂ hπA).1, matches_mono (hV A hA) (answers_sub X A D₂ hπA).2⟩
  cases X with
  | walk => exact hm2
  | trail => exact ⟨hm2, hπA.2⟩
  | short =>
      refine ⟨hm2, fun π' hπ' hs ht => ?_⟩
      by_contra hlt
      push Not at hlt
      classical
      have hP : ∃ n, ∃ ρ ∈ matchSet Q D₂, ρ.src = π.src ∧ ρ.tgt = π.tgt ∧ ρ.len = n :=
        ⟨_, π', hπ', hs, ht, rfl⟩
      obtain ⟨ρ, hρ, hρs, hρt, hρl⟩ := Nat.find_spec hP
      have hρans : ρ ∈ answers .short Q D₂ := by
        refine ⟨hρ, fun ρ' hρ' hs' ht' => ?_⟩
        rw [hρl]
        exact Nat.find_min' hP ⟨ρ', hρ', hs'.trans hρs, ht'.trans hρt, rfl⟩
      obtain ⟨A', hA', hρA'⟩ := answers_view_of_univ .short hQ hV hU D₂ ρ hρans
      rw [← hviews A' hA'] at hρA'
      have hm1 : ρ ∈ matchSet Q D₁ :=
        ⟨hρA'.1.1, matches_mono (hV A' hA') hρA'.1.2⟩
      have h1 := h.2 ρ hm1 hρs hρt
      have h2 : Nat.find hP ≤ π'.len := Nat.find_min' hP ⟨π', hπ', hs, ht, rfl⟩
      omega

/-- **The determinacy criterion** behind the proof of Theorem 1. -/
theorem determines_iff (X : Semantics) (hst : st < k) (hen : en < k) (hne : st ≠ en)
    (hQ : ∀ w, Q.Accepts w ↔ ∃ u, w = st :: (u ++ [en]) ∧ ∀ a ∈ u, Inner k st en a)
    (hV : ∀ A ∈ V, ∀ w, A.Accepts w → Q.Accepts w) :
    Determines X k V Q ↔
      ∀ u : List ℕ, (∀ a ∈ u, Inner k st en a) → ∃ A ∈ V, A.Accepts (st :: (u ++ [en])) := by
  constructor
  · intro hD u hu
    by_contra hno
    push Not at hno
    set w := st :: (u ++ [en]) with hw
    have hwl : w.length = u.length + 2 := by simp [w]
    set π0 : Walk := ⟨0, pathSteps w 0 w.length⟩ with hπ0
    have hwf : (pathDB w).WellFormed k := by
      intro e he
      simp only [pathDB, Finset.mem_range] at he ⊢
      refine ⟨by simp; omega, by omega, fun a ha => ?_⟩
      simp only [Finset.mem_singleton] at ha
      subst ha
      rw [List.getD_eq_getElem _ _ he]
      have hmem := List.getElem_mem he
      simp only [w, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h
      · rw [h]; exact hst
      · exact (hu _ h).1
      · rw [h]; exact hen
    have hwf2 : emptyDB.WellFormed k := by intro e he; simp [emptyDB] at he
    have hπ0in : π0.IsIn (pathDB w) :=
      ⟨by simp [pathDB, π0], stepsIn_pathSteps w _ 0 (by omega)⟩
    have huniq : ∀ A : Automaton, (∀ w, A.Accepts w → Q.Accepts w) →
        ∀ π ∈ matchSet A (pathDB w), π = π0 := by
      rintro A hA π ⟨hin, v, hv, hacc⟩
      obtain ⟨u', hu', -⟩ := (hQ v).1 (hA v hacc)
      rw [hπ0, hwl]
      exact walk_eq_full hne hu hin hv hu'
    have hview : ∀ A ∈ V, answers X A (pathDB w) = answers X A emptyDB := by
      intro A hA
      rw [answers_emptyDB]
      ext π
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      have hm := answers_sub X A _ h
      have := huniq A (hV A hA) π hm
      subst this
      obtain ⟨_, v, hv, hacc⟩ := hm
      rw [hasLabel_full] at hv
      exact hno A hA (hv ▸ hacc)
    have hq := hD (pathDB w) emptyDB hwf hwf2 hview
    have hmQ : π0 ∈ matchSet Q (pathDB w) :=
      ⟨hπ0in, w, (hasLabel_full w w).2 rfl, (hQ w).2 ⟨u, rfl, hu⟩⟩
    have hmem : π0 ∈ answers X Q (pathDB w) := by
      cases X with
      | walk => exact hmQ
      | trail =>
          refine ⟨hmQ, ?_⟩
          simp only [Walk.IsTrail, π0, pathSteps, List.map_map]
          have : (Prod.fst ∘ fun e => (e, ({w.getD e 0} : Finset ℕ), e + 1)) = id := rfl
          rw [this, List.map_id]
          exact List.nodup_range'
      | short =>
          refine ⟨hmQ, fun π' hπ' _ _ => ?_⟩
          rw [huniq Q (fun _ h => h) π' hπ']
    rw [hq, answers_emptyDB] at hmem
    exact hmem
  · intro hU D₁ D₂ _ _ hviews
    exact Set.Subset.antisymm (answers_sub_of_views X hQ hV hU D₁ D₂ hviews)
      (answers_sub_of_views X hQ hV hU D₂ D₁ fun A hA => (hviews A hA).symm)

end Main

end Thm1
