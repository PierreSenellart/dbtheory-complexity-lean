import Proof.Size

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof
open Problem Spec

variable {q : Instance}

theorem encTerm_const_zero : (encTerm (.const 0)).length = 1 := rfl

theorem len_paths (f : Atom → Atom) (g : Term × Term → List Term) :
    ∀ B : List Atom, (B.flatMap (fun a => (a.args.zip (f a).args).map g)).length ≤
      (B.flatMap Atom.args).length
  | [] => by simp
  | a :: B => by
    have := len_paths f g B
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_zip]
    omega

/-- The polynomial bounding witness lengths. -/
noncomputable def wpoly : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 3

theorem wpoly_eval (n : ℕ) : wpoly.eval n = 100 * (n + 1) ^ 3 := by
  simp [wpoly]

theorem complete (q : Instance) (hq : q ∈ {i | IsYes i}ᶜ) :
    ∃ w, check (q, w) = true ∧ (encW w).length ≤ wpoly.eval (enc q).length := by
  rw [wpoly_eval]
  have hn := one_le_enc (q := q)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hq
  by_cases hwf : q.WellFormed
  swap
  · refine ⟨w0, check_w0 hwf, encW_le _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [w0, encTerm_const_zero, hn]
  rcases unsat_cases hwf hq with ⟨c, c', hne, h⟩ | ⟨e, he, h⟩ | ⟨B, hB, Gt, hGt, hC⟩
  · have hm : Term.const c ∈ posTerms q ∧ Term.const c' ∈ posTerms q := by
      rcases eqv_mem h with h' | h'
      · cases h'; exact (hne rfl).elim
      · exact h'
    have hs := mem_allTerms_of_posTerms hm.1
    have ht := mem_allTerms_of_posTerms hm.2
    refine ⟨_, check_wA hwf hne h, encW_le _ _ (encTerm_le hs) (encTerm_le ht) ?_ ?_ ?_ ?_ ?_
      ?_ ?_⟩ <;> simp [wAB, hn, pathOf_bound hs]
    exact (pathOf_bound hs).2
  · have hs : e.1 ∈ allTerms q := by
      simp only [allTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨e, he, by simp⟩)
    have ht : e.2 ∈ allTerms q := by
      simp only [allTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨e, he, by simp⟩)
    refine ⟨_, check_wB hwf he h, encW_le _ _ (encTerm_le hs) (encTerm_le ht) ?_ ?_ ?_ ?_ ?_
      ?_ ?_⟩ <;> simp [wAB, hn, pathOf_bound hs]
    exact (pathOf_bound hs).2
  · have hC' : ∀ a, ∃ p, a ∈ B → (p ∈ q.posAtoms ∧ p.pred = a.pred ∧
        ∃ hlen : a.args.length = p.args.length,
          ∀ j (hj : j < a.args.length), Eqv q (mapS q Gt (a.args[j])) (p.args[j]'(hlen ▸ hj))) := by
      intro a
      by_cases ha : a ∈ B
      · obtain ⟨p, hp⟩ := hC a ha
        exact ⟨p, fun _ => hp⟩
      · exact ⟨a, fun h => (ha h).elim⟩
    choose f hf using hC'
    have hGt' : ∀ u ∈ B.flatMap Atom.args, Gt u ∈ allTerms q := by
      intro u hu
      rcases hGt u with h | h
      · exact mem_allTerms_of_posTerms h
      · rw [h]
        obtain ⟨a, ha, hu⟩ := List.mem_flatMap.1 hu
        exact mem_allTerms_of_negConj hB ha hu
    refine ⟨_, check_wC hwf hB (fun a ha => (hf a ha)), encW_le _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [wC, encTerm_const_zero, hn]
    · simp [wC, encTerm_const_zero, hn]
    · exact negConj_le hB
    · simpa [wC] using negConj_args_le hB
    · simp only [wC, List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hu'⟩ := List.mem_flatMap.1 hu
      exact ⟨encTerm_le (mem_allTerms_of_negConj hB ha hu'), encTerm_le (hGt' u hu)⟩
    · simp only [wC, List.length_map]
      exact (length_le_encList encAtom B).trans (negConj_le hB)
    · simp only [wC, List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact encAtom_le (hf a ha).1
    · exact (len_paths f _ B).trans (negConj_args_le hB)
    · simp only [wC, List.mem_flatMap, List.mem_map]
      rintro _ ⟨a, ha, xy, hxy, rfl⟩
      apply pathOf_bound
      have hx : xy.1 ∈ a.args := (List.of_mem_zip hxy).1
      have hxm := mem_allTerms_of_negConj hB ha hx
      unfold mapS
      split_ifs
      · exact hxm
      · exact hGt' _ (List.mem_flatMap.2 ⟨a, ha, hx⟩)

theorem compl_mem_NP : {i | IsYes i}ᶜ ∈ NP enc :=
  mem_NP_of_check decW check_poly (fun a b h => check_sound a b h) complete

end Proof
