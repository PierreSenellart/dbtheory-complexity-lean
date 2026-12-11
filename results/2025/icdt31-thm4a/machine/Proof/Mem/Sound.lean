import Proof.Mem.Complete
import Proof.Mem.Walk

/-! # From a lasso to a countermodel -/

namespace Proof.Mem
open Problem

variable {q : Query} {I : Instance}

section Walk

variable (f : ℤ → List Bool) (hf : ∀ t, Step q I (f t) (f (t + 1)))
include hf

theorem overlap_step (t : ℤ) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * K q) (a : ℕ × List ℕ) :
    atomBit q I (f (t + 1)) b a = atomBit q I (f t) (b + 1) a := by
  unfold atomBit
  by_cases ha : (GA q I).idxOf a < m q I
  · simp only [ha, decide_true, Bool.true_and]
    have := (hf t).2.2
    unfold edge at this
    simp only [Bool.and_eq_true] at this
    exact (overlapOK_iff q I _ _).1 this.1.1.1.2 b _ hb1 hb2 ha
  · simp [ha]

theorem window_up (a : ℕ × List ℕ) : ∀ d : ℕ, d ≤ K q → ∀ t,
    atomBit q I (f t) (K q + 1 + d) a = atomBit q I (f (t + d)) (K q + 1) a := by
  intro d
  induction d with
  | zero => intro _ t; simp
  | succ d ih =>
    intro hd t
    rw [show K q + 1 + (d + 1) = (K q + 1 + d) + 1 by ring, ← overlap_step f hf t (by omega) (by omega),
      ih (by omega)]
    congr 2; push_cast; ring

theorem window_down (a : ℕ × List ℕ) : ∀ d : ℕ, d ≤ K q → ∀ t,
    atomBit q I (f t) (K q + 1 - d) a = atomBit q I (f (t - d)) (K q + 1) a := by
  intro d
  induction d with
  | zero => intro _ t; simp
  | succ d ih =>
    intro hd t
    have := overlap_step f hf (t - 1) (b := K q - d) (by omega) (by omega) a
    rw [show t - 1 + 1 = t by ring, show K q - d + 1 = K q + 1 - d by omega] at this
    rw [show K q + 1 - (d + 1) = K q - d by omega, this, ih (by omega)]
    congr 2; push_cast; ring

theorem summary_step (t : ℤ) (a : ℕ × List ℕ) :
    ((atomBit q I (f t) 0 a = true ∨ atomBit q I (f t) 1 a = true) →
      atomBit q I (f (t + 1)) 0 a = true) ∧
    ((atomBit q I (f (t + 1)) (2 * K q + 1) a = true ∨
      atomBit q I (f (t + 1)) (2 * K q + 2) a = true) →
      atomBit q I (f t) (2 * K q + 2) a = true) := by
  simp only [atomBit, Bool.and_eq_true, decide_eq_true_eq]
  have := (hf t).2.2
  unfold edge at this
  simp only [Bool.and_eq_true] at this
  have hs := (summaryOK_iff q I _ _).1 this.1.1.2
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, (hs _ h1).1 (Or.inl h2)⟩
    · exact ⟨h1, (hs _ h1).1 (Or.inr h2)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, (hs _ h1).2 (Or.inl h2)⟩
    · exact ⟨h1, (hs _ h1).2 (Or.inr h2)⟩

theorem past_mono (a : ℕ × List ℕ) {s s' : ℤ} (hss : s ≤ s')
    (h : atomBit q I (f s) 0 a = true) : atomBit q I (f s') 0 a = true := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s' = s + n := ⟨(s' - s).toNat, by omega⟩
  clear hss
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := (summary_step f hf (s + n) a).1 (Or.inl ih)
    rwa [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring]

theorem fut_mono (a : ℕ × List ℕ) {s s' : ℤ} (hss : s ≤ s')
    (h : atomBit q I (f s') (2 * K q + 2) a = true) : atomBit q I (f s) (2 * K q + 2) a = true := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s' = s + n := ⟨(s' - s).toNat, by omega⟩
  clear hss
  induction n generalizing s with
  | zero => simpa using h
  | succ n ih =>
    refine (summary_step f hf s a).2 (Or.inr (ih (s := s + 1) ?_))
    rwa [show s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Every atom at a time of block `b` has its bit in block `b`. -/
theorem atomBit_of_inBlock (a : ℕ × List ℕ) (t : ℤ) {b : ℕ} (hb : b ≤ 2 * K q + 2) {t' : ℤ}
    (hbl : inBlock (K q) t b t') (h : atomBit q I (f t') (K q + 1) a = true) :
    atomBit q I (f t) b a = true := by
  unfold inBlock at hbl
  rcases hbl with ⟨rfl, ht⟩ | ⟨hb1, hb2, rfl⟩ | ⟨hb1, ht⟩
  · -- the past
    have h1 := window_down f hf a (K q) le_rfl (t' + K q)
    rw [show t' + K q - K q = t' by ring, show K q + 1 - K q = 1 by omega] at h1
    rw [← h1] at h
    have h2 := (summary_step f hf (t' + K q) a).1 (Or.inr h)
    exact past_mono f hf a (by omega) h2
  · by_cases hle : K q + 1 ≤ b
    · have h1 := window_up f hf a (b - (K q + 1)) (by omega) t
      rw [show K q + 1 + (b - (K q + 1)) = b by omega] at h1
      rw [h1]
      convert h using 3
      push_cast [hle]; ring
    · have h1 := window_down f hf a (K q + 1 - b) (by omega) t
      rw [show K q + 1 - (K q + 1 - b) = b by omega] at h1
      rw [h1]
      convert h using 3
      omega
  · have hb' : b = 2 * K q + 2 := by omega
    subst hb'
    have h1 := window_up f hf a (K q) le_rfl (t' - K q)
    rw [show t' - K q + K q = t' by ring, show K q + 1 + K q = 2 * K q + 1 by ring] at h1
    rw [← h1] at h
    have h2 := (summary_step f hf (t' - K q - 1) a).2 (Or.inl (by
      rwa [show t' - K q - 1 + 1 = t' - K q by ring]))
    exact fut_mono f hf a (by omega) h2

end Walk

/-- The model read off a walk. -/
def wmodel (q : Query) (I : Instance) (f : ℤ → List Bool) (t : ℤ) (R : ℕ) (args : List ℕ) : Prop :=
  (R, args) ∈ GA q I ∧ atomBit q I (f t) (K q + 1) (R, args) = true

theorem isModel_wmodel (hq : q.WellFormed) (f : ℤ → List Bool)
    (hf : ∀ t, Step q I (f t) (f (t + 1))) (hal : ∀ t, Aligned q I (code q I (f t)) t) :
    IsModel q I (wmodel q I f) := by
  refine ⟨fun t R args h => ?_, fun r hr t ν hν hbody => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (mem_GA q I _).1 h.1
    refine ⟨h1, ?_, fun d hd => (mem_dom I d).1 (h3 d hd)⟩
    rw [h2]; exact hasArity_of_mem_idb q hq h1
  · set vs := r.vars.dedup
    set tup := vs.map ν
    have htup : tup ∈ tuples (dom I) vs.length := by
      rw [mem_tuples]
      refine ⟨by simp [tup], fun x hx => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact (mem_dom I _).2 (hν v (List.mem_dedup.1 hv))
    have hasg : ∀ v ∈ r.vars, asg vs tup v = ν v := by
      intro v hv
      have hv' : v ∈ vs := List.mem_dedup.2 hv
      unfold asg
      rw [List.getD_eq_getElem _ _ (by simpa [tup] using List.idxOf_lt_length_iff.2 hv')]
      simp [tup, List.getElem_idxOf]
    have hmapb : ∀ lit ∈ r.body, lit.atom.args.map (asg vs tup) = lit.atom.args.map ν :=
      fun lit hl => List.map_congr_left fun x hx => hasg x (mem_vars_body hl hx)
    have hmaph : r.head.args.map (asg vs tup) = r.head.args.map ν :=
      List.map_congr_left fun x hx => hasg x (mem_vars_head hx)
    have hok := (hf t).2.2
    unfold edge at hok
    simp only [Bool.and_eq_true] at hok
    have hrule := List.all_eq_true.1 (List.all_eq_true.1 hok.1.2 r hr) tup htup
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hrule
    have hidb : r.head.rel ∈ q.idb := List.mem_map.2 ⟨r, hr, rfl⟩
    rcases hrule with hrule | hrule
    · exfalso
      rw [Bool.eq_false_iff] at hrule
      apply hrule
      rw [List.all_eq_true]
      intro lit hl
      have hoff := off_le_K q hr hl
      have hs := hbody lit hl
      rw [evalOps_iff, sem_blocks hoff] at hs
      obtain ⟨b, hb1, hb2, t', hbl, hH⟩ := hs
      unfold litEval
      simp only
      rw [hmapb lit hl]
      split_ifs with hR
      · rw [idbEval_iff]
        rcases hH with ⟨-, hE⟩ | ⟨hn, -⟩
        · exact ⟨b, hb1, hb2, atomBit_of_inBlock f hf _ t ((hb2.trans (hi_le hoff))) hbl hE.2⟩
        · exact absurd hR hn
      · rw [edbEval_iff q I (hal t) (lo_le_hi hoff) (hi_le hoff)]
        rcases hH with ⟨hn, -⟩ | ⟨-, hF⟩
        · exact absurd hn hR
        · exact ⟨b, hb1, hb2, t', hbl, hF⟩
    · rw [hmaph] at hrule
      refine Or.inl ⟨hidb, ?_, hrule⟩
      rw [mem_GA]
      refine ⟨hidb, ?_, fun x hx => ?_⟩
      · simp only [List.length_map]
        exact (arity_eq q hq ⟨r.head, by
          simp only [Query.atoms, List.mem_flatMap]; exact ⟨r, hr, by simp⟩, rfl, rfl⟩).symm
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        exact (mem_dom I _).2 (hν v (mem_vars_head hv))

/-- **Soundness**: a lasso gives a countermodel. -/
theorem not_certain_of_lasso (hq : q.WellFormed) (h1 : I.start ≤ I.time)
    (h2 : I.time ≤ I.start + I.slices.length - 1) (h : Lasso q I) : ¬ CertainAnswer q I := by
  obtain ⟨a, b, c, e, ha, hb, hac, hca, hab, hbe, heb⟩ := h
  have hS : ∀ x y, Step q I x y →
      (code q I y = code q I x + 1 ∧ code q I x < L q I + 1) ∨
      (code q I x = 0 ∧ code q I y = 0) ∨
      (code q I x = L q I + 1 ∧ code q I y = L q I + 1) := by
    intro x y hxy
    have := hxy.2.2
    unfold edge codeOK at this
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this.1.1.1.1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := biwalk (Step q I) (code q I) (L q I + 1) (by omega) hS ha hb hac
    hca hab hbe heb
  set T0 : ℤ := I.start - K q - 1
  let f : ℤ → List Bool := fun t => g (t - T0)
  have hf : ∀ t, Step q I (f t) (f (t + 1)) := fun t => by
    have := hg (t - T0); simp only [f]; rwa [show t + 1 - T0 = t - T0 + 1 by ring]
  have hal : ∀ t, Aligned q I (code q I (f t)) t := by
    intro t
    unfold Aligned
    by_cases ht1 : t - T0 ≤ 0
    · exact Or.inl ⟨hg1 _ ht1, by omega⟩
    by_cases ht2 : L q I + 1 ≤ t - T0
    · refine Or.inr (Or.inr ⟨hg3 _ ht2, ?_⟩)
      unfold L at ht2; omega
    · have := hg2 (t - T0).toNat (by omega)
      rw [show (((t - T0).toNat : ℕ) : ℤ) = t - T0 by omega] at this
      refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> simp only [f] <;> rw [this] <;> omega
  intro hcert
  have hE := hcert _ (isModel_wmodel hq f hf hal)
  -- the goal fails at `ℓ`
  have hok := (hf I.time).2.2
  unfold edge at hok
  simp only [Bool.and_eq_true] at hok
  have hgoal := hok.2
  unfold goalOK at hgoal
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_eq_false_iff_ne] at hgoal
  have hcode : code q I (f I.time) = goalCode q I := by
    rw [goalCode_eq q I h1 h2]
    have := hal I.time
    unfold Aligned L at this
    omega
  rcases hgoal with hgoal | hgoal
  · exact hgoal hcode
  · rw [hE.2] at hgoal; cases hgoal

theorem lasso_iff (hq : q.WellFormed) (h1 : I.start ≤ I.time)
    (h2 : I.time ≤ I.start + I.slices.length - 1) : Lasso q I ↔ ¬ CertainAnswer q I :=
  ⟨not_certain_of_lasso hq h1 h2, lasso_of_not_certain q hq I h1 h2⟩

end Proof.Mem
