import Proof.UpperRename

/-!
# Small witnesses
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem card_symmDiff_le (A B : Finset Atom) : (symmDiff A B).card ≤ A.card + B.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le A B)

theorem length_vars_le_mul (L : List Atom) (n : ℕ) (h : ∀ α ∈ L, α.2.length ≤ n) :
    (vars L).length ≤ L.length * n := by
  induction L with
  | nil => simp [vars]
  | cons α L ih =>
    simp only [vars, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := h α (by simp)
    have h2 := ih fun β hβ => h β (by simp [hβ])
    nlinarith

theorem sum_size_le (A : List ℕ) (n : ℕ) (h : ∀ a ∈ A, Nat.size a ≤ n) :
    (A.map Nat.size).sum ≤ A.length * n := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem val_le_encW1 (w : W1) : val w ≤ (encW1 w).length := by
  have h1 := card_symmDiff_le w.1.toFinset (w.2.1.toFinset.image (renameAtom (lookupD w.2.2)))
  have h2 := (Finset.card_image_le (s := w.2.1.toFinset) (f := renameAtom (lookupD w.2.2))).trans
    (List.toFinset_card_le w.2.1)
  have h3 := (List.toFinset_card_le w.1).trans (length_le_encList Spec.encAtom w.1)
  have h4 := length_le_encList Spec.encAtom w.2.1
  simp only [encW1, length_encPair]
  rw [val]
  omega

theorem small_W2 : ∃ p : Polynomial ℕ, ∀ (x : Instance) (w : W1) (C1 D : List Atom),
    Hyp x C1 D → (symmDiff C1.toFinset D.toFinset).card < val w →
    ∃ C1' D', Hyp x C1' D' ∧
      (symmDiff C1'.toFinset D'.toFinset).card = (symmDiff C1.toFinset D.toFinset).card ∧
      (encW2 (C1', D')).length ≤ p.eval (encA1 (x, w)).length := by
  refine ⟨26 * (Polynomial.X + 1) ^ 4, fun x w C1 D hyp hlt => ?_⟩
  classical
  obtain ⟨hlang, hgen, hC1, hcore⟩ := hyp
  set A := qvars x with hA
  set S := (A.map Nat.size).sum with hS
  set B := vars D.dedup with hB
  obtain ⟨σ, hfix, hsmall⟩ := exists_perm_small A B (2 ^ S) (lt_two_pow_sum A)
  set D' := D.dedup.map (renameAtom σ) with hD'
  have hD'fs : D'.toFinset = D.toFinset.image (renameAtom σ) := by
    ext β; simp [D', List.mem_dedup]
  have hC1fs : C1.dedup.toFinset = C1.toFinset := by ext; simp [List.mem_dedup]
  have hans : ∀ v ∈ x.query.answer, σ v = v := fun v hv => hfix v (answer_mem_qvars hv)
  have hans' : x.query.answer.map σ = x.query.answer := by
    conv_rhs => rw [← List.map_id x.query.answer]
    exact List.map_congr_left hans
  have hanssymm : x.query.answer.map σ.symm = x.query.answer := by
    conv_rhs => rw [← List.map_id x.query.answer]
    exact List.map_congr_left fun v hv => by rw [Equiv.symm_apply_eq]; exact (hans v hv).symm
  have hcanon : canonicalFacts (dCQ x D') = D.toFinset.image (renameAtom σ) := by
    rw [← hD'fs]; rfl
  have heq : HomEquiv (dCQ x D) (dCQ x D') := by
    refine ⟨⟨σ, ?_, ?_⟩, ⟨σ.symm, ?_, ?_⟩⟩
    · intro α hα; rw [hcanon]; exact Finset.mem_image_of_mem _ hα
    · exact hans'
    · intro β hβ
      rw [hcanon] at hβ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
      rw [renameAtom_perm_symm]; exact hα
    · exact hanssymm
  refine ⟨C1.dedup, D', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨hlang.1, hlang.2.1, fun v hv => ?_, fun β hβ => ?_⟩
    · obtain ⟨α, hα, hvα⟩ := hlang.2.2.1 v hv
      refine ⟨renameAtom σ α, List.mem_map.mpr ⟨α, List.mem_dedup.mpr hα, rfl⟩, ?_⟩
      simp only [renameAtom_snd, List.mem_map]
      exact ⟨v, hvα, hans v hv⟩
    · simp only [dCQ, D', List.mem_map, List.mem_dedup] at hβ
      obtain ⟨α, hα, rfl⟩ := hβ
      simpa using hlang.2.2.2 α hα
  · exact ⟨(heq.fits_iff _ _).mp hgen.1, (heq.contained_left_iff _).mp hgen.2⟩
  · rw [hC1fs]; exact hC1
  · rw [hD'fs]
    have := isCoreExample_image_perm σ hcore
    rwa [hans'] at this
  · rw [hC1fs, hD'fs]
    exact card_symmDiff_perm_fix σ (fix_core hC1.1 hfix)
  · -- size bound
    set n := (Spec.encInstance x).length with hn
    set N := (encA1 (x, w)).length with hN
    have hNn : N = 2 * n + 1 + (encW1 w).length := by simp [hN, hn, length_encPair]
    have hencx : (Spec.enc x).length = n := rfl
    have hbody : (encList Spec.encAtom x.query.body).length ≤ n :=
      (body_le_encCQ _).trans (query_le_enc x)
    -- the first component
    have hC1sub : ∀ α ∈ C1.dedup, α ∈ x.query.body := fun α hα =>
      List.mem_toFinset.mp (hC1.1 (List.mem_toFinset.mpr (List.mem_dedup.mp hα)))
    have hC1len := encList_sub_le (List.nodup_dedup C1) hC1sub n hbody
    -- the number of atoms of `D'`
    have hD'len : D'.length ≤ N := by
      have h1 : D'.length = D.toFinset.card := by
        rw [hD', List.length_map, ← List.toFinset_card_of_nodup (List.nodup_dedup D)]
        congr 1; ext; simp [List.mem_dedup]
      have h2 : D.toFinset.card ≤ C1.toFinset.card + (symmDiff C1.toFinset D.toFinset).card := by
        refine (Finset.card_le_card fun α hα => ?_).trans (Finset.card_union_le _ _)
        by_cases h : α ∈ C1.toFinset
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hα, h⟩))
      have h3 : C1.toFinset.card ≤ n :=
        (Finset.card_le_card hC1.1).trans ((List.toFinset_card_le _).trans
          ((length_le_encList _ _).trans hbody))
      have h4 := val_le_encW1 w
      omega
    -- arities and symbols
    have hschema : ∀ α ∈ D, Nat.size α.1 ≤ n ∧ α.2.length ≤ n := fun α hα =>
      schema_le_enc (hlang.2.2.2 α hα)
    have hBlen : B.length ≤ N * n := by
      refine (length_vars_le_mul _ n fun α hα => (hschema α (List.mem_dedup.mp hα)).2).trans ?_
      have : D.dedup.length ≤ N := by rw [hD', List.length_map] at hD'len; exact hD'len
      exact Nat.mul_le_mul_right _ this
    have hSle : S ≤ 2 * n * n :=
      (sum_size_le A n fun a ha => size_qvars_le ha).trans
        (Nat.mul_le_mul_right _ (length_qvars_le x))
    set s := 2 * n * n + 1 + N * n + n with hs
    have hatom : ∀ β ∈ D', (Spec.encAtom β).length ≤ (n + 1) * (2 * s + 1) := by
      intro β hβ
      simp only [D', List.mem_map] at hβ
      obtain ⟨α, hα, rfl⟩ := hβ
      have hαD := List.mem_dedup.mp hα
      obtain ⟨h1, h2⟩ := hschema α hαD
      refine (encAtom_le _ s (by simp; omega) fun v hv => ?_).trans ?_
      · simp only [renameAtom_snd, List.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        have huB : u ∈ B := mem_vars.mpr ⟨α, hα, hu⟩
        rcases hsmall u huB with h | h
        · have := size_qvars_le h; omega
        · have := size_lt_two_pow_add h; omega
      · simp only [renameAtom_snd, List.length_map]
        exact Nat.mul_le_mul_right _ (by omega)
    have hD'enc := (encList_le_of_forall _ _ _ hatom).trans
      (Nat.mul_le_mul_right ((2 * ((n + 1) * (2 * s + 1)) + 1)) hD'len)
    simp only [encW2, length_encPair, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hnN : n ≤ N := by omega
    have hs' : s ≤ 3 * (N + 1) ^ 2 := by
      have : n * n ≤ N * N := Nat.mul_le_mul hnN hnN
      have : N * n ≤ N * N := Nat.mul_le_mul_left _ hnN
      nlinarith
    have h1 : (n + 1) * (2 * s + 1) ≤ (N + 1) * (7 * (N + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    have h2 : N * (2 * ((n + 1) * (2 * s + 1)) + 1) ≤ (N + 1) * (15 * (N + 1) ^ 3) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    have h3 : n * (2 * n + 1) ≤ (N + 1) * (2 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

end Upper

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem small_W1 : ∃ p : Polynomial ℕ, ∀ (x : Instance) (w : W1), Good1 x w →
    ∃ w', Good1 x w' ∧ val w' = val w ∧
      (encW1 w').length ≤ p.eval (Spec.encInstance x).length := by
  refine ⟨40 * (Polynomial.X + 1) ^ 4, fun x w hg => ?_⟩
  classical
  obtain ⟨C1, C2, R⟩ := w
  obtain ⟨hC1, hC2, hinj, hmap⟩ := hg
  simp only at hC1 hC2 hinj hmap
  set ρ := lookupD R with hρ
  set dom := vars C2.dedup ++ x.candidate.answer with hdom
  have hdommem : ∀ v, v ∈ dom ↔ v ∈ dom1 x (C1, C2, R) := by
    intro v; simp [hdom, dom1, mem_vars, List.mem_dedup]
  set A := qvars x with hA
  set S := (A.map Nat.size).sum with hS
  set B := dom.map ρ with hB
  obtain ⟨σ, hfix, hsmall⟩ := exists_perm_small A B (2 ^ S) (lt_two_pow_sum A)
  set R' := dom.map (fun v => (v, σ (ρ v))) with hR'def
  have hR' : ∀ v ∈ dom, lookupD R' v = σ (ρ v) := fun v hv => lookupD_map (fun v => σ (ρ v)) hv
  have hdom' : dom1 x (C1.dedup, C2.dedup, R') = dom := rfl
  have hC1fs : C1.dedup.toFinset = C1.toFinset := by ext; simp [List.mem_dedup]
  have hC2fs : C2.dedup.toFinset = C2.toFinset := by ext; simp [List.mem_dedup]
  have hans : ∀ v ∈ x.query.answer, σ v = v := fun v hv => hfix v (answer_mem_qvars hv)
  refine ⟨(C1.dedup, C2.dedup, R'), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only; rw [hC1fs]; exact hC1
  · simp only; rw [hC2fs]; exact hC2
  · intro a ha b hb he
    simp only [Set.mem_setOf_eq, hdom'] at ha hb
    simp only at he
    rw [hR' a ha, hR' b hb] at he
    exact hinj ((hdommem a).mp ha) ((hdommem b).mp hb) (σ.injective he)
  · simp only
    rw [← hmap]
    refine List.map_congr_left fun v hv => ?_
    rw [hR' v (List.mem_append_right _ hv)]
    have : ρ v ∈ x.query.answer := by rw [← hmap]; exact List.mem_map_of_mem hv
    exact hans _ this
  · simp only [val]
    rw [hC1fs, hC2fs]
    have himg : C2.toFinset.image (renameAtom (lookupD R')) =
        (C2.toFinset.image (renameAtom ρ)).image (renameAtom σ) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun α hα => ?_
      rw [Function.comp_apply, renameAtom_renameAtom]
      refine renameAtom_congr fun v hv => ?_
      exact hR' v (List.mem_append_left _ (mem_vars.mpr ⟨α, List.mem_dedup.mpr
        (List.mem_toFinset.mp hα), hv⟩))
    rw [himg]
    exact card_symmDiff_perm_fix σ (fix_core hC1.1 hfix)
  · -- size bound
    set n := (Spec.encInstance x).length with hn
    have hencx : (Spec.enc x).length = n := rfl
    have hqbody : (encList Spec.encAtom x.query.body).length ≤ n :=
      (body_le_encCQ _).trans (query_le_enc x)
    have hcbody : (encList Spec.encAtom x.candidate.body).length ≤ n :=
      (body_le_encCQ _).trans (cand_le_enc x)
    have hcans : (encList encNat x.candidate.answer).length ≤ n :=
      (answer_le_encCQ _).trans (cand_le_enc x)
    have hC1sub : ∀ α ∈ C1.dedup, α ∈ x.query.body := fun α hα =>
      List.mem_toFinset.mp (hC1.1 (List.mem_toFinset.mpr (List.mem_dedup.mp hα)))
    have hC2sub : ∀ α ∈ C2.dedup, α ∈ x.candidate.body := fun α hα =>
      List.mem_toFinset.mp (hC2.1 (List.mem_toFinset.mpr (List.mem_dedup.mp hα)))
    have h1 := encList_sub_le (List.nodup_dedup C1) hC1sub n hqbody
    have h2 := encList_sub_le (List.nodup_dedup C2) hC2sub n hcbody
    have hC2len : C2.dedup.length ≤ n :=
      (length_le_of_nodup_subset (List.nodup_dedup C2) hC2sub).trans
        ((length_le_encList _ _).trans hcbody)
    have hdomlen : dom.length ≤ n * n + n := by
      have h3 := length_vars_le_mul C2.dedup n fun α hα =>
        (arity_le_encAtom α).trans ((elem_le_encList _ (hC2sub α hα)).trans hcbody)
      have h4 := (length_le_encList encNat x.candidate.answer).trans hcans
      have h5 : C2.dedup.length * n ≤ n * n := Nat.mul_le_mul_right _ hC2len
      simp only [hdom, List.length_append]
      omega
    have hSle : S ≤ 2 * n * n :=
      (sum_size_le A n fun a ha => size_qvars_le ha).trans
        (Nat.mul_le_mul_right _ (length_qvars_le x))
    have hentry : ∀ e ∈ R', (encPair encNat encNat e).length ≤ 3 * (n + 1) ^ 2 := by
      intro e he
      simp only [hR'def, List.mem_map] at he
      obtain ⟨v, hv, rfl⟩ := he
      simp only [length_encPair, len_encNat]
      have hv1 : Nat.size v ≤ n := by
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨α, hα, hvα⟩ := mem_vars.mp hv
          exact (size_arg_le_encAtom hvα).trans ((elem_le_encList _ (hC2sub α hα)).trans hcbody)
        · exact (size_le_encListNat hv).trans hcans
      have hv2 : Nat.size (σ (ρ v)) ≤ 2 * n * n + 1 + (n * n + n) + n := by
        rcases hsmall (ρ v) (List.mem_map_of_mem hv) with h | h
        · have := size_qvars_le h; omega
        · have := size_lt_two_pow_add h
          have : B.length = dom.length := List.length_map _
          omega
      nlinarith
    have hR'enc := encList_le_of_forall (encPair encNat encNat) R' _ hentry
    have hR'len : R'.length ≤ n * n + n := by simp only [hR'def, List.length_map]; exact hdomlen
    simp only [encW1, length_encPair, encMap, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have h6 : R'.length * (2 * (3 * (n + 1) ^ 2) + 1) ≤ (n + 1) ^ 2 * (7 * (n + 1) ^ 2) :=
      Nat.mul_le_mul (by nlinarith) (by nlinarith)
    have h7 : n * (2 * n + 1) ≤ (n + 1) * (2 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

end Upper
