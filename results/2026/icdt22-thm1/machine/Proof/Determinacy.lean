import Proof.Automata

/-!
# Determinacy and covering of the query language by the view languages

This is the core of the proof of Theorem 1 in the paper (via Proposition 20): when the query
accepts exactly the words `start · Σ* · end` and every view accepts a subset of these words, the
view determines the query, under each of the three semantics, if and only if every word
`start · u · end` is accepted by some view.
-/

namespace Proof

open Problem

theorem answers_subset_matchSet (X : Semantics) (A : Automaton) (D : Database) :
    answers X A D ⊆ matchSet A D := by
  cases X with
  | walk => exact fun _ h => h
  | trail => exact fun _ h => h.1
  | short => exact fun _ h => h.1

theorem exists_min_len (S : Set Walk) (h : S.Nonempty) :
    ∃ μ ∈ S, ∀ μ' ∈ S, μ.len ≤ μ'.len := by
  classical
  have hex : ∃ n, ∃ μ ∈ S, μ.len = n := by
    obtain ⟨μ, hμ⟩ := h
    exact ⟨_, μ, hμ, rfl⟩
  obtain ⟨μ, hμ, hlen⟩ := Nat.find_spec hex
  refine ⟨μ, hμ, fun μ' hμ' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨μ', hμ', rfl⟩

section Cover

variable {V : List Automaton} {Q : Automaton}

theorem determines_of_cover (X : Semantics) (k : ℕ)
    (hV : ∀ A ∈ V, ∀ w, A.Accepts w → Q.Accepts w)
    (hU : ∀ w, Q.Accepts w → ∃ A ∈ V, A.Accepts w) :
    Determines X k V Q := by
  have mQ : ∀ A ∈ V, ∀ π : Walk, π.Matches A → π.Matches Q := by
    rintro A hA π ⟨w, hw, hacc⟩
    exact ⟨w, hw, hV A hA w hacc⟩
  have mV : ∀ π : Walk, π.Matches Q → ∃ A ∈ V, π.Matches A := by
    rintro π ⟨w, hw, hacc⟩
    obtain ⟨A, hA, hA'⟩ := hU w hacc
    exact ⟨A, hA, w, hw, hA'⟩
  have sub : ∀ D₁ D₂ : Database, (∀ A ∈ V, answers X A D₁ = answers X A D₂) →
      answers X Q D₁ ⊆ answers X Q D₂ := by
    intro D₁ D₂ heq π hπ
    cases X with
    | walk =>
      obtain ⟨A, hA, hmA⟩ := mV π hπ.2
      have : π ∈ answers .walk A D₁ := ⟨hπ.1, hmA⟩
      rw [heq A hA] at this
      exact ⟨this.1, hπ.2⟩
    | trail =>
      obtain ⟨A, hA, hmA⟩ := mV π hπ.1.2
      have : π ∈ answers .trail A D₁ := ⟨⟨hπ.1.1, hmA⟩, hπ.2⟩
      rw [heq A hA] at this
      exact ⟨⟨this.1.1, hπ.1.2⟩, hπ.2⟩
    | short =>
      obtain ⟨⟨hin, hmQ⟩, hmin⟩ := hπ
      obtain ⟨A, hA, hmA⟩ := mV π hmQ
      have : π ∈ answers .short A D₁ :=
        ⟨⟨hin, hmA⟩, fun π' hπ' hs ht => hmin π' ⟨hπ'.1, mQ A hA π' hπ'.2⟩ hs ht⟩
      rw [heq A hA] at this
      refine ⟨⟨this.1.1, hmQ⟩, fun π' hπ' hs ht => ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨A', hA', hmA'⟩ := mV π' hπ'.2
      obtain ⟨μ, ⟨hμ, hμs, hμt⟩, hμmin⟩ := exists_min_len
        {μ | μ ∈ matchSet A' D₂ ∧ μ.src = π.src ∧ μ.tgt = π.tgt}
        ⟨π', ⟨hπ'.1, hmA'⟩, hs, ht⟩
      have hμans : μ ∈ answers .short A' D₂ := ⟨hμ, fun μ' hμ' h1 h2 =>
        hμmin μ' ⟨hμ', h1.trans hμs, h2.trans hμt⟩⟩
      rw [← heq A' hA'] at hμans
      have h1 := hmin μ ⟨hμans.1.1, mQ A' hA' μ hμans.1.2⟩ hμs hμt
      have h2 := hμmin π' ⟨⟨hπ'.1, hmA'⟩, hs, ht⟩
      omega
  intro D₁ D₂ _ _ heq
  exact Set.Subset.antisymm (sub D₁ D₂ heq) (sub D₂ D₁ fun A hA => (heq A hA).symm)

end Cover

/-! ## The counterexample databases -/

section Path

/-- The steps of the path from `x` of length `l` in the path database of `v`. -/
def pathSteps (v : List ℕ) (x : ℕ) : ℕ → List (ℕ × Finset ℕ × ℕ)
  | 0 => []
  | l + 1 => (x, {v.getD x 0}, x + 1) :: pathSteps v (x + 1) l

/-- The path database of the word `v`: vertices `0, …, |v|`, and an edge `e` from `e` to `e+1`
labelled `{v[e]}` for each `e < |v|`. -/
def pathDB (v : List ℕ) : Database :=
  ⟨Finset.range (v.length + 1), Finset.range v.length, id, (· + 1), fun e => {v.getD e 0}⟩

/-- The empty database. -/
def emptyDB : Database := ⟨∅, ∅, id, id, fun _ => ∅⟩

theorem stepsIn_pathDB (v : List ℕ) :
    ∀ (steps : List (ℕ × Finset ℕ × ℕ)) (x : ℕ), x ≤ v.length → Walk.StepsIn (pathDB v) x steps →
      steps = pathSteps v x steps.length ∧ x + steps.length ≤ v.length := by
  intro steps
  induction steps with
  | nil => intro x hx _; exact ⟨rfl, by simpa using hx⟩
  | cons s steps ih =>
    intro x _ h
    obtain ⟨e, L, y⟩ := s
    obtain ⟨he, hsrc, htgt, hlbl, -, hrest⟩ := h
    simp only [pathDB, Finset.mem_range, id] at he hsrc htgt hlbl
    subst hsrc htgt hlbl
    obtain ⟨h1, h2⟩ := ih _ (by omega) hrest
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    simp only [List.length_cons, pathSteps]
    rw [← h1]

theorem stepsIn_pathSteps (v : List ℕ) :
    ∀ (l x : ℕ), x + l ≤ v.length → Walk.StepsIn (pathDB v) x (pathSteps v x l) := by
  intro l
  induction l with
  | zero => intro x _; trivial
  | succ l ih =>
    intro x h
    refine ⟨?_, rfl, rfl, rfl, ?_, ih (x + 1) (by omega)⟩
    · simp [pathDB]; omega
    · simp [pathDB]; omega

theorem lastFrom_pathSteps (v : List ℕ) :
    ∀ (l x : ℕ), Walk.lastFrom x (pathSteps v x l) = x + l := by
  intro l
  induction l with
  | zero => intro x; rfl
  | succ l ih =>
    intro x
    simp only [pathSteps, Walk.lastFrom, ih]
    omega

theorem length_pathSteps (v : List ℕ) :
    ∀ (l x : ℕ), (pathSteps v x l).length = l := by
  intro l
  induction l with
  | zero => intro x; rfl
  | succ l ih => intro x; simp [pathSteps, ih]

theorem forall₂_pathSteps (v : List ℕ) :
    ∀ (l x : ℕ) (w : List ℕ), x + l ≤ v.length →
      (List.Forall₂ (fun a s => a ∈ s.2.1) w (pathSteps v x l) ↔ w = (v.drop x).take l) := by
  intro l
  induction l with
  | zero =>
    intro x w _
    simp [pathSteps]
  | succ l ih =>
    intro x w hl
    have hx : x < v.length := by omega
    have hd : v.drop x = v[x] :: v.drop (x + 1) := by
      rw [List.drop_eq_getElem_cons hx]
    rw [hd]
    cases w with
    | nil => simp [pathSteps, hx]
    | cons a w =>
      simp only [pathSteps, List.forall₂_cons, Finset.mem_singleton, List.take_succ_cons,
        List.cons.injEq, ih (x + 1) w (by omega)]
      simp [List.getD_eq_getElem?_getD, hx]

theorem pathTrans_nodup (v : List ℕ) :
    ∀ (l x : ℕ), ((pathSteps v x l).map Prod.fst).Nodup ∧
      ∀ e ∈ (pathSteps v x l).map Prod.fst, x ≤ e := by
  intro l
  induction l with
  | zero => intro x; simp [pathSteps]
  | succ l ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (x + 1)
    simp only [pathSteps, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun h => by have := h2 x h; omega, h1⟩, ?_⟩
    rintro e (rfl | he)
    · exact le_rfl
    · have := h2 e he; omega

theorem notMem_of_cons (K : ℕ) (u : List ℕ) (hu : ∀ a ∈ u, a < K) : K ∉ u ++ [K + 1] := by
  intro h
  rcases List.mem_append.1 h with h | h
  · exact lt_irrefl _ (hu K h)
  · simp at h

theorem infix_eq (K : ℕ) (u u' : List ℕ) (hu : ∀ a ∈ u, a < K) (s t : List ℕ)
    (h : s ++ (K :: (u' ++ [K + 1])) ++ t = K :: (u ++ [K + 1])) :
    s = [] ∧ t = [] := by
  have hs : s = [] := by
    cases s with
    | nil => rfl
    | cons a s =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd (h.2 ▸ (by simp : K ∈ s ++ (K :: (u' ++ [K + 1])) ++ t))
        (notMem_of_cons K u hu)
  subst hs
  refine ⟨rfl, ?_⟩
  rcases List.eq_nil_or_concat t with ht | ⟨t', z, rfl⟩
  · exact ht
  · exfalso
    have h' : (K :: (u' ++ [K + 1]) ++ t') ++ [z] = (K :: u) ++ [K + 1] := by
      simpa [List.append_assoc] using h
    obtain ⟨h1, -⟩ := List.append_inj' h' rfl
    have : K + 1 ∈ K :: u := by rw [← h1]; simp
    rcases List.mem_cons.1 this with h2 | h2
    · omega
    · have := hu _ h2; omega

theorem not_determines (X : Semantics) (K : ℕ) (V : List Automaton) (Q : Automaton)
    (hQ : ∀ w, Q.Accepts w ↔ ∃ u, (∀ a ∈ u, a < K) ∧ w = K :: (u ++ [K + 1]))
    (hV : ∀ A ∈ V, ∀ w, A.Accepts w → Q.Accepts w)
    (u : List ℕ) (hu : ∀ a ∈ u, a < K) (hnot : ∀ A ∈ V, ¬ A.Accepts (K :: (u ++ [K + 1]))) :
    ¬ Determines X (K + 2) V Q := by
  intro hdet
  set v := K :: (u ++ [K + 1]) with hv
  have hvK : ∀ a ∈ v, a < K + 2 := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · rcases List.mem_append.1 ha with ha | ha
      · have := hu a ha; omega
      · simp at ha; omega
  have wf1 : (pathDB v).WellFormed (K + 2) := by
    intro e he
    simp only [pathDB, Finset.mem_range, id, Finset.mem_singleton] at he ⊢
    refine ⟨by omega, by omega, fun a ha => ?_⟩
    subst ha
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    exact hvK _ (List.getElem_mem he)
  have wf2 : emptyDB.WellFormed (K + 2) := by
    intro e he
    simp [emptyDB] at he
  -- No walk of the empty database.
  have hempty : ∀ (X : Semantics) (A : Automaton), answers X A emptyDB = ∅ := by
    intro X A
    refine Set.eq_empty_of_forall_notMem fun π hπ => ?_
    have := (answers_subset_matchSet X A emptyDB hπ).1.1
    simp [emptyDB] at this
  -- The walks of the path database matching `Q` are the full path.
  have hfull : ∀ π ∈ matchSet Q (pathDB v), π.start = 0 ∧ π.steps = pathSteps v 0 v.length := by
    rintro ⟨x, steps⟩ ⟨⟨hx, hsteps⟩, w, hw, hacc⟩
    simp only [pathDB, Finset.mem_range] at hx
    obtain ⟨h1, h2⟩ := stepsIn_pathDB v steps x (by omega) hsteps
    have hw' : w = (v.drop x).take steps.length := by
      have := hw
      simp only [Walk.HasLabel] at this
      rw [h1] at this
      exact (forall₂_pathSteps v _ x w h2).1 this
    obtain ⟨u', hu', rfl⟩ := (hQ w).1 hacc
    have hsplit : v.take x ++ (v.drop x).take steps.length ++ (v.drop x).drop steps.length = v := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [← hw'] at hsplit
    obtain ⟨hs, ht⟩ := infix_eq K u u' hu _ _ hsplit
    have hx0 : x = 0 := by
      rcases Nat.eq_zero_or_pos x with h | h
      · exact h
      · exfalso
        have : (v.take x).length = x := by rw [List.length_take]; omega
        rw [hs] at this
        simp at this
        omega
    subst hx0
    have hlen : steps.length = v.length := by
      have := congrArg List.length ht
      simp only [List.drop_zero, List.length_drop, List.length_nil] at this
      omega
    refine ⟨rfl, ?_⟩
    rw [h1, hlen]
  -- No walk of the path database matches a view.
  have hviews : ∀ A ∈ V, matchSet A (pathDB v) = ∅ := by
    intro A hA
    refine Set.eq_empty_of_forall_notMem fun π hπ => ?_
    obtain ⟨hx, hsteps⟩ := hfull π ⟨hπ.1, by
      obtain ⟨w, hw, hacc⟩ := hπ.2
      exact ⟨w, hw, hV A hA w hacc⟩⟩
    obtain ⟨w, hw, hacc⟩ := hπ.2
    have : w = v := by
      have h := hw
      simp only [Walk.HasLabel] at h
      rw [hsteps] at h
      rw [(forall₂_pathSteps v _ 0 w (by simp)).1 h]
      simp
    exact hnot A hA (this ▸ hacc)
  -- The full path is an answer to `Q`.
  let π₀ : Walk := ⟨0, pathSteps v 0 v.length⟩
  have hπ₀ : π₀ ∈ matchSet Q (pathDB v) := by
    refine ⟨⟨by simp [pathDB, π₀], stepsIn_pathSteps v _ 0 (by simp)⟩, v, ?_, (hQ v).2 ⟨u, hu, rfl⟩⟩
    simp only [Walk.HasLabel, π₀]
    rw [forall₂_pathSteps v _ 0 v (by simp)]
    simp
  have hans : π₀ ∈ answers X Q (pathDB v) := by
    cases X with
    | walk => exact hπ₀
    | trail => exact ⟨hπ₀, (pathTrans_nodup v _ 0).1⟩
    | short =>
      refine ⟨hπ₀, fun π' hπ' _ _ => ?_⟩
      obtain ⟨_, h2⟩ := hfull π' hπ'
      simp [Walk.len, π₀, h2, length_pathSteps]
  have heq := hdet (pathDB v) emptyDB wf1 wf2 (fun A hA => by
    rw [hempty]
    exact Set.eq_empty_of_subset_empty
      ((answers_subset_matchSet X A _).trans (hviews A hA).subset))
  rw [hempty] at heq
  rw [heq] at hans
  exact hans

/-- **Determinacy for the reduction instances.** The view of the automata `Bs` determines the
query `start · Σ* · end` under `X` if and only if every word over `0, …, K-1` is rejected by
some automaton of `Bs`. -/
theorem determines_iff (X : Semantics) (K : ℕ) (Bs : List CDFA) (hB : ∀ B ∈ Bs, B.Valid K) :
    Determines X (K + 2) (Bs.map (CDFA.view K)) (CDFA.view K CDFA.triv) ↔
      ∀ u : List ℕ, (∀ a ∈ u, a < K) → ∃ B ∈ Bs, B.acc (B.run u) = false := by
  have hQ := CDFA.query_accepts_iff K
  have hV : ∀ A ∈ Bs.map (CDFA.view K), ∀ w, A.Accepts w → (CDFA.view K CDFA.triv).Accepts w := by
    intro A hA w hw
    obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hA
    obtain ⟨u, hu, rfl, -⟩ := (CDFA.view_accepts_iff K B (hB B hB') w).1 hw
    exact (hQ _).2 ⟨u, hu, rfl⟩
  constructor
  · intro hdet u hu
    by_contra hno
    push Not at hno
    refine not_determines X K _ _ hQ hV u hu (fun A hA hacc => ?_) hdet
    obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hA
    obtain ⟨u', -, hw, hacc'⟩ := (CDFA.view_accepts_iff K B (hB B hB') _).1 hacc
    simp only [List.cons.injEq, List.append_cancel_right_eq, true_and] at hw
    subst hw
    exact hno B hB' hacc'
  · intro hU
    refine determines_of_cover X (K + 2) hV fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := (hQ w).1 hw
    obtain ⟨B, hB', hacc⟩ := hU u hu
    exact ⟨_, List.mem_map_of_mem hB', (CDFA.view_accepts_iff K B (hB B hB') _).2 ⟨u, hu, rfl, hacc⟩⟩

end Path

end Proof
