import Proof.Membership

/-!
# Well-formedness in polynomial time, and the membership of the problem in `PSPACE`
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard Cslib.Complexity

/-! ### Well-formedness -/

theorem clockCond_wf_iff (γ : ClockCond) : γ.WellFormed ↔ ∀ a ∈ γ.atoms, a.2.2.2 ≠ 0 := by
  induction γ with
  | top => simp [ClockCond.WellFormed, ClockCond.atoms]
  | atom z op num den => simp [ClockCond.WellFormed, ClockCond.atoms]
  | and a b iha ihb | or a b iha ihb =>
    simp only [ClockCond.WellFormed, ClockCond.atoms, List.mem_append, iha, ihb]
    constructor
    · rintro ⟨h1, h2⟩ x (hx | hx)
      · exact h1 x hx
      · exact h2 x hx
    · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩

theorem pred_wf_iff (P : Pred) : P.WellFormed ↔ ∀ a ∈ P.attrs, a.2.2.2 ≠ 0 := by
  induction P with
  | top | typeIs _ => simp [Pred.WellFormed, Pred.attrs]
  | attr A op num den => simp [Pred.WellFormed, Pred.attrs]
  | inter a b iha ihb =>
    simp only [Pred.WellFormed, Pred.attrs, List.mem_append, iha, ihb]
    constructor
    · rintro ⟨h1, h2⟩ x (hx | hx)
      · exact h1 x hx
      · exact h2 x hx
    · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  | compl a ih => simpa [Pred.WellFormed, Pred.attrs] using ih

theorem clocks_sub_iff (γ : ClockCond) (N : ℕ) :
    γ.clocks ⊆ Finset.range N ↔ ∀ a ∈ γ.atoms, a.1 < N := by
  constructor
  · intro h a ha; simpa using h (atoms_clocks a ha)
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := mem_clocks_of hz
    simpa using h a ha

theorem sub_range_iff (s : Finset ℕ) (N : ℕ) :
    s ⊆ Finset.range N ↔ (s.sort (· ≤ ·)).all (fun x => decide (x < N)) = true := by
  simp [List.all_eq_true, Finset.subset_iff]

/-- The well-formedness test of a transition. -/
def wfTrans (T : Instance) (τ : Transition) : Bool :=
  decide (τ.src < T.numStates) && decide (τ.dst < T.numStates) &&
    (τ.labels.sort (· ≤ ·)).all (fun x => decide (x < T.numVars)) &&
    (τ.resets.sort (· ≤ ·)).all (fun x => decide (x < T.numClocks)) &&
    ((ctoks τ.guard).flatMap ctokAtoms).all
      (fun a => decide (a.1 < T.numClocks) && decide (a.2.2.2 ≠ 0)) &&
    ((ptoks τ.pred).flatMap ptokAttrs).all (fun a => decide (a.2.2.2 ≠ 0))

/-- The well-formedness test. -/
def wfB (T : Instance) : Bool :=
  decide (T.init < T.numStates) && (T.final.sort (· ≤ ·)).all (fun x => decide (x < T.numStates)) &&
    T.trans.all (wfTrans T)

theorem wfB_iff (T : Instance) : wfB T = true ↔ T.WellFormed := by
  unfold wfB Instance.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Finset.mem_sort]
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun τ _ => ?_))
  unfold wfTrans
  simp only [Bool.and_eq_true, decide_eq_true_eq, atoms_ctoks, attrs_ptoks, List.all_eq_true,
    Finset.mem_sort, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [clockCond_wf_iff, pred_wf_iff, clocks_sub_iff]
  simp only [Finset.subset_iff, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, fun a ha => (h5 a ha).1, fun a ha => (h5 a ha).2, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun a ha => ⟨h5 a ha, h6 a ha⟩⟩, h7⟩

theorem p_wfTrans : ComputableInPolyTime (fun p : Instance × Transition => wfTrans p.1 p.2)
    (encPair encInstance encTransition) encBool := by
  unfold wfTrans
  have hT : ComputableInPolyTime (fun p : Instance × Transition => p.1)
      (encPair encInstance encTransition) encInstance := ComputableInPolyTime.fst _ _
  have hns : ComputableInPolyTime (fun p : Instance × Transition => p.1.numStates)
      (encPair encInstance encTransition) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hnv : ComputableInPolyTime (fun p : Instance × Transition => p.1.numVars)
      (encPair encInstance encTransition) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hnc : ComputableInPolyTime (fun p : Instance × Transition => p.1.numClocks)
      (encPair encInstance encTransition) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hsrc : ComputableInPolyTime (fun p : Instance × Transition => p.2.src)
      (encPair encInstance encTransition) encNat := by fun_prop
  have hdst : ComputableInPolyTime (fun p : Instance × Transition => p.2.dst)
      (encPair encInstance encTransition) encNat := by fun_prop
  have hlab : ComputableInPolyTime (fun p : Instance × Transition => p.2.labels.sort (· ≤ ·))
      (encPair encInstance encTransition) (encList encNat) :=
    (show ComputableInPolyTime (fun p : Instance × Transition => p.2.labels)
      (encPair encInstance encTransition) encFinsetNat by fun_prop).of_enc_eq fun _ => rfl
  have hres : ComputableInPolyTime (fun p : Instance × Transition => p.2.resets.sort (· ≤ ·))
      (encPair encInstance encTransition) (encList encNat) :=
    (show ComputableInPolyTime (fun p : Instance × Transition => p.2.resets)
      (encPair encInstance encTransition) encFinsetNat by fun_prop).of_enc_eq fun _ => rfl
  have b1 := ComputableInPolyTime.binary_lt' hsrc hns
  have b2 := ComputableInPolyTime.binary_lt' hdst hns
  have b3 : ComputableInPolyTime (fun p : Instance × Transition =>
      (p.2.labels.sort (· ≤ ·)).all (fun x => decide (x < p.1.numVars)))
      (encPair encInstance encTransition) encBool :=
    ComputableInPolyTime.allWithInput hlab (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _) (hnv.comp (ComputableInPolyTime.fst _ _)))
  have b4 : ComputableInPolyTime (fun p : Instance × Transition =>
      (p.2.resets.sort (· ≤ ·)).all (fun x => decide (x < p.1.numClocks)))
      (encPair encInstance encTransition) encBool :=
    ComputableInPolyTime.allWithInput hres (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _) (hnc.comp (ComputableInPolyTime.fst _ _)))
  have b5 : ComputableInPolyTime (fun p : Instance × Transition =>
      ((ctoks p.2.guard).flatMap ctokAtoms).all
        (fun a => decide (a.1 < p.1.numClocks) && decide (a.2.2.2 ≠ 0)))
      (encPair encInstance encTransition) encBool := by
    apply ComputableInPolyTime.allWithInput p_guardAtoms
    have h1 : ComputableInPolyTime (fun q : (Instance × Transition) × (ℕ × Cmp × ℕ × ℕ) =>
        decide (q.2.1 < q.1.1.numClocks)) (encPair (encPair encInstance encTransition) encAtom)
        encBool := ComputableInPolyTime.binary_lt' (by fun_prop)
          (hnc.comp (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime (fun q : (Instance × Transition) × (ℕ × Cmp × ℕ × ℕ) =>
        decide (q.2.2.2.2 ≠ 0)) (encPair (encPair encInstance encTransition) encAtom)
        encBool := cnot (ComputableInPolyTime.decide_eq' (by fun_prop)
          (ComputableInPolyTime.const _))
    exact cand h1 h2
  have b6 : ComputableInPolyTime (fun p : Instance × Transition =>
      ((ptoks p.2.pred).flatMap ptokAttrs).all (fun a => decide (a.2.2.2 ≠ 0)))
      (encPair encInstance encTransition) encBool := by
    apply ComputableInPolyTime.allWithInput p_predAttrs
    exact cnot (ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const _))
  exact cand (cand (cand (cand (cand b1 b2) b3) b4) b5) b6

theorem p_wfB : ComputableInPolyTime wfB encInstance encBool := by
  unfold wfB
  have hns : ComputableInPolyTime (fun T : Instance => T.numStates) encInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hinit : ComputableInPolyTime (fun T : Instance => T.init) encInstance encNat := by fun_prop
  have hfin : ComputableInPolyTime (fun T : Instance => T.final.sort (· ≤ ·)) encInstance
      (encList encNat) :=
    (show ComputableInPolyTime (fun T : Instance => T.final) encInstance encFinsetNat by
      fun_prop).of_enc_eq fun _ => rfl
  have b1 := ComputableInPolyTime.binary_lt' hinit hns
  have b2 : ComputableInPolyTime (fun T : Instance =>
      (T.final.sort (· ≤ ·)).all (fun x => decide (x < T.numStates))) encInstance encBool :=
    ComputableInPolyTime.allWithInput hfin (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _) (hns.comp (ComputableInPolyTime.fst _ _)))
  have b3 := ComputableInPolyTime.allWithInput p_trans p_wfTrans
  exact cand (cand b1 b2) b3

theorem wf_mem_PSPACE : {T : Instance | T.WellFormed} ∈ PSPACE Spec.enc := by
  apply P_subset_PSPACE
  refine ⟨wfB, ?_, fun T => (wfB_iff T).symm⟩
  rw [enc_eq_encInstance]; exact p_wfB

/-! ### Membership -/

theorem isYes_mem_PSPACE : {T | IsYes T} ∈ PSPACE Spec.enc := by
  obtain ⟨p, hp⟩ := exists_poly_rounds
  have h := inter_mem_PSPACE wf_mem_PSPACE (compl_mem_PSPACE (gameSet_mem_PSPACE p))
  convert h using 1
  ext T
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, IsYes]
  constructor
  · rintro ⟨hT, hs⟩
    exact ⟨hT, fun hg => (not_sync_iff_jreach T).mpr ((mem_gameSet_iff hp hT).mp hg) hs⟩
  · rintro ⟨hT, hg⟩
    refine ⟨hT, ?_⟩
    by_contra hs
    exact hg ((mem_gameSet_iff hp hT).mpr ((not_sync_iff_jreach T).mp hs))

end Memb
