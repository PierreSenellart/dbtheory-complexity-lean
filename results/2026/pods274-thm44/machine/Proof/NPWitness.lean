import Proof.NPCommon

/-! # Witnesses of yes-instances, and their size -/

open Problem Turing.MultiTapeTM

namespace Proof

variable (Q : Query)

open scoped Classical in
/-- The value of the variable `v` in the tuple `t` (`0` if there is none). -/
noncomputable def lk (t : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if h : ∃ a, (v, a) ∈ t then Classical.choose h else 0

theorem lk_mem_of_isTupleOver {t : Finset (ℕ × ℕ)} {X : Finset ℕ} (ht : IsTupleOver t X)
    {v : ℕ} (hv : v ∈ X) : (v, lk t v) ∈ t := by
  have hex : ∃ a, (v, a) ∈ t := by
    rw [← ht.1] at hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨p.2, hp⟩
  rw [lk, dif_pos hex]
  exact Classical.choose_spec hex

theorem eq_graphOf_lk {t : Finset (ℕ × ℕ)} {X : Finset ℕ} (ht : IsTupleOver t X) :
    t = graphOf X (lk t) := by
  refine eq_of_subset_of_isTupleOver ht (isTupleOver_graphOf _ _) fun p hp => ?_
  have hp1 : p.1 ∈ X := by rw [← ht.1]; exact Finset.mem_image_of_mem _ hp
  have := ht.2 _ hp _ (lk_mem_of_isTupleOver ht hp1) rfl
  rw [mem_graphOf]
  exact ⟨hp1, by rw [this]⟩

/-- The listed values of the fact encoded by `wd`. -/
noncomputable def valsOf (D : Database) (wd : List Bool) : List ℕ :=
  if h : ∃ f ∈ D, Spec.encFact f = wd then
    if hf : (Classical.choose h).1 < Q.atoms.length then
      (Xs Q ⟨_, hf⟩).map (lk (Classical.choose h).2)
    else []
  else []

theorem wfWord_valsOf {D : Database} (hD : IsDatabaseFor Q D) {wd : List Bool}
    (hwd : wd ∈ sortedWords D) : wfWord Q wd (valsOf Q D wd) = true := by
  have h : ∃ f ∈ D, Spec.encFact f = wd := (mem_sortedWords).1 hwd
  obtain ⟨hfD, hfe⟩ := Classical.choose_spec h
  set f := Classical.choose h
  obtain ⟨hf, ht⟩ := hD f hfD
  have hv : valsOf Q D wd = (Xs Q ⟨_, hf⟩).map (lk f.2) := by
    rw [valsOf, dif_pos h, dif_pos hf]
  simp only [wfWord, List.any_eq_true, decide_eq_true_eq]
  refine ⟨((⟨f.1, hf⟩ : Q.Atom).val, Xs Q ⟨f.1, hf⟩), (mem_atomPairs Q).2 ⟨_, rfl⟩, ?_⟩
  rw [hv]
  simp only [tupOf]
  rw [show (fun v => (v, ((Xs Q ⟨f.1, hf⟩).map (lk f.2)).getD ((Xs Q ⟨f.1, hf⟩).idxOf v) 0)) =
      fun v => (v, (fun v => ((Xs Q ⟨f.1, hf⟩).map (lk f.2)).getD
        ((Xs Q ⟨f.1, hf⟩).idxOf v) 0) v) from rfl,
    factWord_map, toFinset_Xs, ← hfe]
  congr 1
  refine Prod.ext rfl ?_
  simp only
  conv_rhs => rw [eq_graphOf_lk ht]
  exact graphOf_congr fun v hvX => getD_map_idxOf ((mem_Xs Q).2 hvX) _

theorem mem_valsOf {D : Database} (hD : IsDatabaseFor Q D) {wd : List Bool} {u : ℕ}
    (hu : u ∈ valsOf Q D wd) : ∃ f ∈ D, ∃ v, (v, u) ∈ f.2 := by
  unfold valsOf at hu
  split_ifs at hu with h hf
  · obtain ⟨hfD, -⟩ := Classical.choose_spec h
    obtain ⟨v, hvX, rfl⟩ := List.mem_map.1 hu
    obtain ⟨hf', ht⟩ := hD _ hfD
    exact ⟨_, hfD, v, lk_mem_of_isTupleOver ht ((mem_Xs Q).1 hvX)⟩
  · simp at hu
  · simp at hu

theorem length_Xs_le (j : Q.Atom) : (Xs Q j).length ≤ (VL Q).length := by
  simp only [Xs, VL, Finset.length_sort]
  exact Finset.card_le_card (atomVars_subset_vars j)

theorem length_valsOf_le (D : Database) (wd : List Bool) :
    (valsOf Q D wd).length ≤ (VL Q).length := by
  unfold valsOf
  split_ifs
  · rw [List.length_map]; exact length_Xs_le Q _
  · simp
  · simp

/-! ### Lengths of encodings -/

theorem length_encNat_le_of_mem {D : Database} {f : Fact} (hf : f ∈ D) {p : ℕ × ℕ}
    (hp : p ∈ f.2) : (encNat p.2).length ≤ (Spec.encDatabase D).length := by
  rw [Spec.length_encDatabase]
  refine le_trans ?_ (Finset.single_le_sum (f := fun f => 2 * (Spec.encFact f).length + 1)
    (fun _ _ => Nat.zero_le _) hf)
  rw [Spec.length_encFact, Spec.length_encTuple]
  have := Finset.single_le_sum
    (f := fun p : ℕ × ℕ => 2 * (2 * (encNat p.1).length + 1 + (encNat p.2).length) + 1)
    (fun _ _ => Nat.zero_le _) hp
  omega

theorem card_le_length_encDatabase (D : Database) : D.card ≤ (Spec.encDatabase D).length := by
  rw [Spec.length_encDatabase, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ => by omega

theorem length_encDatabase_le_enc (I : Instance) :
    (Spec.encDatabase I.D).length + (Spec.encDatabase I.Dr).length ≤ (Spec.enc I).length := by
  rw [Spec.length_enc]; omega

/-- The number of satisfying assignments over a subset of `D₀` is at most `|D₀| ^ |at(Q)|`. -/
theorem ncard_satisfying_le {D' D₀ : Database} (h : D' ⊆ D₀) :
    {w | IsSatisfyingAssignment Q D' w}.ncard ≤ D₀.card ^ Q.atoms.length := by
  classical
  have hfin := finite_satisfying Q D'
  have hpi : (Fintype.piFinset (fun _ : Q.Atom => D₀)).card = D₀.card ^ Q.atoms.length := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hpi, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  refine Finset.card_le_card_of_injOn (fun w (i : Q.Atom) => ((i : ℕ), restrict w (Q.atomVars i)))
    ?_ ?_
  · intro w hw
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hw
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i => h (hw.2 i)
  · intro w hw w' hw' heq
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hw hw'
    refine eq_of_subset_of_isTupleOver hw.1 hw'.1 fun p hp => ?_
    have hp1 : p.1 ∈ Q.vars := by rw [← hw.1.1]; exact Finset.mem_image_of_mem _ hp
    obtain ⟨i, hi⟩ := mem_vars.1 hp1
    have := congrFun heq i
    simp only [Prod.mk.injEq, true_and] at this
    have hpr : p ∈ restrict w (Q.atomVars i) := Finset.mem_filter.2 ⟨hp, hi⟩
    rw [this] at hpr
    exact (Finset.mem_filter.1 hpr).1

end Proof
