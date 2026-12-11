import Proof.Complete2
import Proof.CRPQ

/-!
# The reduction from runs to the CRPQ problem
-/

namespace Red

open Problem

/-- Remove the transitions on letters outside the alphabet `Fin 8`. -/
def restrict (M : NFAData) : NFAData :=
  ⟨M.trans.filter (fun t => decide (t.2.1 < 8)), M.init, M.final⟩

theorem run_restrict_iff {M : NFAData} {s t : ℕ} {w : List Ltr} :
    Run 8 (restrict M) s w t ↔ Run 8 M s w t := by
  constructor
  · intro h
    simpa using Run.map id (fun s a t h => (List.mem_filter.1 h).1) h
  · intro h
    induction h with
    | nil => exact .nil _
    | @cons s u t a w h1 _ ih =>
      exact .cons (List.mem_filter.2 ⟨h1, by simp [a.isLt]⟩) ih

theorem mem_restrict {M : NFAData} {w : List Ltr} : w ∈ (restrict M).lang 8 ↔ w ∈ M.lang 8 := by
  simp only [mem_lang_iff, run_restrict_iff]
  rfl

theorem lett_restrict (M : NFAData) : Lett 8 (restrict M) := fun t ht => by
  simpa using (List.mem_filter.1 ht).2

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- The query of the reduction. -/
noncomputable def redQ (rl : Rules Γ) (N : ℕ) (ex : List Γ) (γb γh : Γ) : BoolCRPQ :=
  delta 8 (restrict (KN rl N ex γb γh)) ((LsN rl N).map restrict)

theorem fPats_head {rl : Rules Γ} {N : ℕ} {P : List (List ℕ)} (hP : P ∈ fPats rl N) :
    ∃ S rest, P = S :: rest ∧ 7 ∉ S := by
  rw [fPats, List.mem_append, List.mem_append, List.mem_append, List.mem_append,
    List.mem_append, List.mem_append, List.mem_append] at hP
  rcases hP with ((((((hP | hP) | hP) | hP) | hP) | hP) | hP) | hP
  · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[4], _, rfl, by simp⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[4], _, rfl, by simp⟩
  · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[4], _, rfl, by simp⟩
  · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[4], _, rfl, by simp⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[5], _, rfl, by simp⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP; exact ⟨[4], _, rfl, by simp⟩
  · obtain ⟨C, B, rfl, -⟩ := succPats_form (Γ := Γ) hP; exact ⟨[4], _, rfl, by simp⟩
  · rw [List.mem_singleton] at hP; subst hP; exact ⟨[6], [], rfl, by simp⟩

theorem not_mem_FN_of_head {rl : Rules Γ} {N : ℕ} {v : List Ltr}
    (h : ∀ a ∈ v, a = ex) : v ∉ (FN rl N).lang 8 := by
  intro hv
  obtain ⟨P, hP, hm⟩ := mem_FN.1 hv
  obtain ⟨S, rest, rfl, h7⟩ := fPats_head hP
  obtain ⟨a, w, rfl, ha, -⟩ := mt_cons.1 hm
  rw [h a (by simp)] at ha
  exact h7 ha

theorem nil_not_mem_FN {rl : Rules Γ} {N : ℕ} : [] ∉ (FN rl N).lang 8 :=
  not_mem_FN_of_head (by simp)

theorem not_mem_GN_of_head {rl : Rules Γ} {N j : ℕ} {v : List Ltr}
    (h : ∀ a ∈ v, a = ex) : v ∉ (GN rl N j).lang 8 := by
  intro hv
  obtain ⟨q, _, x, cl, cm, cr, cn, z1, z2, _, _, _, _, _, _, he⟩ := mem_GN.1 hv
  have := h hs (by rw [he]; simp [cellW])
  exact absurd this (by decide)

theorem mem_LN {rl : Rules Γ} {N j : ℕ} {v : List Ltr} :
    v ∈ (LN rl N j).lang 8 ↔ v ∈ (GN rl N j).lang 8 ∨ v ∈ (FN rl N).lang 8 ∨
      v = List.replicate (j + 1) ex := by
  rw [LN, mem_unionList]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [mem_chain_iff_mt, mt_replicate]
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (List.eq_replicate_iff.2 ⟨h1, fun a ha => Fin.ext ?_⟩))
      exact List.mem_singleton.1 (h2 a ha)
  · rintro (h | h | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by simp, by simp [ex]⟩)

theorem ex_not_mem_runWord {N : ℕ} {R : ℕ → ℕ → Γ} {T : ℕ} : ex ∉ runWord N R T := by
  intro h
  rw [runWord, rowsW, jn] at h
  simp only [List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with h | ⟨_, ⟨w, ⟨Rr, hRr, rfl⟩, rfl⟩, h⟩
  · rcases letters_rowW (rowBits_runRow N R 0) h with h | h | h | h | h <;>
      exact absurd h (by decide)
  · rw [List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · obtain ⟨t, -, rfl⟩ := hRr
      rcases letters_rowW (rowBits_runRow N R _) h with h | h | h | h | h <;>
        exact absurd h (by decide)

theorem mem_KN {rl : Rules Γ} {N : ℕ} {ex' : List Γ} {γb γh : Γ} {u : List Ltr} :
    u ∈ (KN rl N ex' γb γh).lang 8 ↔ u ∈ (K0N N ex' γb γh (finL rl)).lang 8 ∨ u = [qm] := by
  rw [KN, mem_union, mem_chain_iff_mt]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨a, w, rfl, ha, hw⟩ := mt_cons.1 h
      rw [mt_nil] at hw
      subst hw
      exact Or.inr (by rw [show a = qm from Fin.ext (List.mem_singleton.1 ha)])
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr (mt_cons.2 ⟨qm, [], rfl, by simp [qm], mt_nil.2 rfl⟩)

theorem qm_mem_FN {rl : Rules Γ} {N : ℕ} : [qm] ∈ (FN rl N).lang 8 := by
  rw [mem_FN]
  refine ⟨[[6]], by simp [fPats], mt_cons.2 ⟨qm, [], rfl, by simp [qm], mt_nil.2 rfl⟩⟩

/-- **The reduction is correct**: the query is a yes-instance iff there is no run. -/
theorem isYes_redQ_iff {rl : Rules Γ} {N : ℕ} (hN : 2 ≤ N) {ex' : List Γ} (hex : ex' ≠ [])
    (hex2 : ex'.length ≤ 2 ^ (N - 1)) {γb γh : Γ} :
    IsYes 8 (redQ rl N ex' γb γh) ↔ ¬ ∃ T R, IsRun rl N ex' γb γh T R := by
  have hmemL : ∀ v, (∀ L ∈ (LsN rl N).map restrict, v ∈ L.lang 8) ↔
      ∀ j < N, v ∈ (LN rl N j).lang 8 := by
    intro v
    simp only [LsN, List.map_map, List.mem_map, List.mem_range, Function.comp_apply,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_restrict]
  rw [redQ, isYes_delta_iff]
  rotate_left
  · -- `[] ∉ K`
    rw [mem_restrict, mem_KN]
    rintro (h | h)
    · obtain ⟨R0, Rmid, D, γf, ⟨A, B, C, rfl, _, _⟩, _, _, _, he⟩ := (mem_K0N (by omega)).1 h
      have : rowW (A ++ B ++ (ctr N (2 ^ (N - 1)), γh) :: C) ≠ [] := by
        rw [Ne, rowW_eq_nil]; simp
      obtain ⟨X, hX⟩ := rowW_prefix_rowsW (A ++ B ++ (ctr N (2 ^ (N - 1)), γh) :: C)
        (_ ++ [_])
      rw [← he] at hX
      exact this (List.eq_nil_of_append_eq_nil hX |>.1)
    · simp at h
  · simp [LsN]; omega
  · intro L hL
    simp only [LsN, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hL
    obtain ⟨j, -, rfl⟩ := hL
    rw [mem_restrict, mem_LN]
    rintro (h | h | h)
    · exact not_mem_GN_of_head (by simp) h
    · exact nil_not_mem_FN h
    · simp at h
  · intro L hL
    simp only [LsN, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hL
    obtain ⟨i, -, rfl⟩ := hL
    refine ⟨List.replicate (i + 1) ex, mem_restrict.2 (mem_LN.2 (Or.inr (Or.inr rfl))), ?_⟩
    intro v' hv' hall
    have hex' : ∀ a ∈ v', a = ex := fun a ha => List.eq_of_mem_replicate (hv'.subset ha)
    rw [hmemL] at hall
    have h0 := mem_LN.1 (hall 0 (by omega))
    have h1 := mem_LN.1 (hall 1 (by omega))
    rcases h0 with h0 | h0 | h0
    · exact not_mem_GN_of_head hex' h0
    · exact not_mem_FN_of_head hex' h0
    rcases h1 with h1 | h1 | h1
    · exact not_mem_GN_of_head hex' h1
    · exact not_mem_FN_of_head hex' h1
    · have := congrArg List.length (h0.symm.trans h1); simp at this
  · exact lett_restrict _
  · intro L hL
    simp only [List.mem_map] at hL
    obtain ⟨M, -, rfl⟩ := hL
    exact lett_restrict _
  constructor
  · rintro hall ⟨T, R, hrun⟩
    obtain ⟨v, hv, hvL⟩ := hall (runWord N R T)
      (mem_restrict.2 (mem_KN.2 (Or.inl (runWord_mem_K0N (by omega) hex2 hrun))))
    rw [hmemL] at hvL
    have hvex : ∀ j, v ≠ List.replicate (j + 1) ex := by
      intro j h
      apply ex_not_mem_runWord (N := N) (R := R) (T := T)
      exact hv.subset (by rw [h]; simp)
    by_cases hF : v ∈ (FN rl N).lang 8
    · exact complete_noErr (by omega) hrun v hv (Or.inl hF)
    · refine complete_noErr (by omega) hrun v hv (Or.inr fun j hj => ?_)
      rcases mem_LN.1 (hvL j hj) with h | h | h
      · exact h
      · exact absurd h hF
      · exact absurd h (hvex j)
  · intro hno u hu
    rw [mem_restrict, mem_KN] at hu
    rcases hu with hu | rfl
    · by_contra hcon
      apply hno
      refine sound (by omega) hex hex2 hu fun v hv h => hcon ⟨v, hv, ?_⟩
      rw [hmemL]
      intro j hj
      rcases h with h | h
      · exact mem_LN.2 (Or.inr (Or.inl h))
      · exact mem_LN.2 (Or.inl (h j hj))
    · refine ⟨[qm], List.infix_refl _, ?_⟩
      rw [hmemL]
      intro j hj
      exact mem_LN.2 (Or.inr (Or.inl qm_mem_FN))

end Red
