import Proof.GlueR
import Proof.WalkFO

/-!
# Soundness of the walk

An accepting walk on a well-formed structure gives a bad path of the decoded
timed CEA.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

/-! ### Guards are integral at the scale of the walk -/

include h in
theorem gint_treeG (ρ : wB.Assignment A) (hc : ConstOK h ρ) (k : Fin (CP A).card) :
    GInt (cD ρ) (cM ρ) (treeG A k) := by
  by_cases ha : Kd .cAnd (el A k)
  · rw [treeG_and h k ha]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl ha))
    exact ⟨gint_treeG ρ hc (lc h k), gint_treeG ρ hc (rc h k)⟩
  by_cases ho : Kd .cOr (el A k)
  · rw [treeG_or h k ho]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr ho))
    exact ⟨gint_treeG ρ hc (lc h k), gint_treeG ρ hc (rc h k)⟩
  by_cases ht : Kd .cAtom (el A k)
  · rw [treeG_atom k ht]
    set n := el A k
    have hk : pos h n = k := pos_el h k
    have hQ : (0 : ℚ) < cQ ρ := by exact_mod_cast hc.Qpos
    have d1 := hc.den n (Or.inr ht)
    have d2 := hc.num n (Or.inr ht)
    rw [hk] at d1 d2
    have e := const_div (num := numOf (CP A) sNumBit k) d1 hc.Qpos
    rw [d2] at e
    have hmod := hc.mod n ht
    obtain ⟨m, hm⟩ : 2 ^ nA A ∣ cC ρ n := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨m, ?_, ?_⟩
    · rw [e]
      simp only [cD]
      rw [hm]
      have : (cQ ρ : ℚ) ≠ 0 := hQ.ne'
      push_cast
      field_simp
    · have hle : cC ρ n ≤ cMG ρ :=
        Finset.le_sup (f := cC ρ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      have : m ≤ cM ρ := by
        simp only [cM]
        rw [hm] at hle
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      exact_mod_cast this
  · rw [treeG_other k (by tauto)]; trivial
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

include h in
theorem guardsInt (ρ : wB.Assignment A) (hc : ConstOK h ρ) :
    GuardsInt (TA A) (cD ρ) (cM ρ) := by
  intro τ hτ
  obtain ⟨t, -, rfl⟩ := (mem_trans_iff h τ).mp hτ
  exact gint_treeG h ρ hc _

/-! ### Constants are preserved by the steps -/

theorem copy_consts {ρ σ : wB.Assignment A} (hcp : CopySem ρ σ) :
    cQ σ = cQ ρ ∧ (∀ a, cq σ a = cq ρ a) ∧ (∀ a, cC σ a = cC ρ a) := by
  obtain ⟨h1, h2, h3, -⟩ := hcp
  have e1 : σ .QB = ρ .QB := funext fun x => propext (h1 x)
  have e2 : σ .QA = ρ .QA := funext fun x => propext (h2 x)
  have e3 : σ .CA = ρ .CA := funext fun x => propext (h3 x)
  refine ⟨?_, fun a => ?_, fun a => ?_⟩
  · have : N0 σ .QB = N0 ρ .QB := by funext p; simp only [N0, e1]
    simp only [cQ, this]
  · have : N1 σ .QA a = N1 ρ .QA a := by funext p; simp only [N1, e2]
    simp only [cq, this]
  · have : N1 σ .CA a = N1 ρ .CA a := by funext p; simp only [N1, e3]
    simp only [cC, this]

include h in
theorem constOK_copy {ρ σ : wB.Assignment A} (hcp : CopySem ρ σ) (hc : ConstOK h ρ) :
    ConstOK h σ := by
  obtain ⟨e1, e2, e3⟩ := copy_consts hcp
  exact ⟨e1 ▸ hc.Qpos, fun a ha => by rw [e2, e1]; exact hc.den a ha,
    fun a ha => by rw [e2, e3]; exact hc.num a ha, fun a ha => by rw [e3]; exact hc.mod a ha⟩

theorem cM_copy {ρ σ : wB.Assignment A} (hcp : CopySem ρ σ) : cM σ = cM ρ ∧ cD σ = cD ρ := by
  obtain ⟨e1, -, e3⟩ := copy_consts hcp
  have : cMG σ = cMG ρ := by simp only [cMG]; congr 1; funext a; exact e3 a
  exact ⟨by simp only [cM, this], by simp only [cD, e1]⟩

/-! ### Prefixes of grid paths -/

/-- The step conditions of a bad path, at index `k`. -/
def StepOK (T : Instance) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition)
    (e : ℕ → Event) (d : ℕ → ℚ) (k : ℕ) : Prop :=
  τ k ∈ T.trans ∧ τ' k ∈ T.trans ∧ (τ k).src = p k ∧ (τ' k).src = p' k ∧
  (τ k).labels = (τ' k).labels ∧ (e k).Valid ∧ Pred.Sat (e k) (τ k).pred ∧
  Pred.Sat (e k) (τ' k).pred ∧ 0 < d k ∧ ClockCond.Sat ((ν k).add (d k)) (τ k).guard ∧
  ClockCond.Sat ((ν k).add (d k)) (τ' k).guard

/-- The transition conditions of a grid path, at index `k`. -/
def TransOK (D M : ℚ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition)
    (d : ℕ → ℚ) (k : ℕ) : Prop :=
  (τ k).resets = (τ' k).resets ∧ (τ k).dst = p (k + 1) ∧ (τ' k).dst = p' (k + 1) ∧
  RegEq D M (Valuation.reset (τ k).resets ((ν k).add (d k))) (ν (k + 1))

/-- A prefix of a grid path, of length `k`. -/
def Prefix (T : Instance) (D M : ℚ) (k : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation)
    (τ τ' : ℕ → Transition) (e : ℕ → Event) (d : ℕ → ℚ) : Prop :=
  p 0 = T.init ∧ p' 0 = T.init ∧ ν 0 = Valuation.empty ∧
  ∀ i < k, StepOK T p p' ν τ τ' e d i ∧ TransOK D M p p' ν τ τ' d i

theorem grid_of_prefix {T : Instance} {D M : ℚ} {m : ℕ} {p p' : ℕ → ℕ} {ν : ℕ → Valuation}
    {τ τ' : ℕ → Transition} {e : ℕ → Event} {d : ℕ → ℚ}
    (hp : Prefix T D M m p p' ν τ τ' e d) (hs : StepOK T p p' ν τ τ' e d m)
    (hne : (τ m).resets ≠ (τ' m).resets) : GridPath0 T D M := by
  obtain ⟨h0, h0', hν, hall⟩ := hp
  refine ⟨m, p, p', ν, τ, τ', e, d, h0, h0', hν, fun k hk => ?_, fun k hk => (hall k hk).2, hne⟩
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact (hall k hk).1
  · exact hs

/-! ### The invariant of the walk -/

/-- A state reached from `ρ0` encodes the end of a prefix of a grid path. -/
def Good (ρ0 ρ : wB.Assignment A) : Prop :=
  ConstOK h ρ ∧ cD ρ = cD ρ0 ∧ cM ρ = cM ρ0 ∧ cQ ρ = cQ ρ0 ∧ (∀ x, ¬ V1 ρ .BD x) ∧
  ∃ (k : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition) (e : ℕ → Event)
    (d : ℕ → ℚ), Prefix (TA A) (cD ρ0) (cM ρ0) k p p' ν τ τ' e d ∧ ν k = encV ρ (cQ ρ) ∧
    (∀ q, V1 ρ .ST q ↔ (pos h q).val = p k) ∧ (∀ q, V1 ρ .ST2 q ↔ (pos h q).val = p' k)

theorem good_init (ρ0 : wB.Assignment A) (hi : InitSem ρ0) (hc : ConstSem ρ0) :
    Good h ρ0 ρ0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hinit : ∀ q, V1 ρ0 .ST q ↔ (pos h q).val = (TA A).init := by
    intro q
    rw [h1, init_eq h]
    constructor
    · intro hq; rw [(initE_spec h).2 q hq]
    · intro e; rw [pos_injective h (Fin.ext e)]; exact (initE_spec h).1
  have hinit' : ∀ q, V1 ρ0 .ST2 q ↔ (pos h q).val = (TA A).init := by
    intro q
    rw [h2, init_eq h]
    constructor
    · intro hq; rw [(initE_spec h).2 q hq]
    · intro e; rw [pos_injective h (Fin.ext e)]; exact (initE_spec h).1
  refine ⟨constOK_of h ρ0 hc, rfl, rfl, rfl, h4, 0, fun _ => (TA A).init, fun _ => (TA A).init,
    fun _ => Valuation.empty, fun _ => ⟨0, .top, .top, ∅, ∅, 0⟩, fun _ => ⟨0, .top, .top, ∅, ∅, 0⟩,
    fun _ => ⟨0, fun _ => none⟩,
    fun _ => 1, ⟨rfl, rfl, rfl, fun i hi => absurd hi (by omega)⟩, ?_, hinit, hinit'⟩
  funext z
  simp only [encV, Valuation.empty]
  split_ifs with hz hd
  · exact absurd hd (h3 _)
  · rfl
  · rfl

include h in
theorem pn_root {t g : A} (hg : R2 sPRoot t g) : IsPN g := ((h.binary t g).2.2.2.2.1 hg).2
include h in
theorem gn_root {t g : A} (hg : R2 sGRoot t g) : IsGN g := ((h.binary t g).2.2.2.2.2.1 hg).2

theorem trE_src {P : A → Prop} {t : A} (ht : Kd .trans t) {p : ℕ}
    (hst : ∀ q, P q ↔ (pos h q).val = p) (hsrc : ∀ q, R2 sSrc t q → P q) :
    (trE h t).src = p := by
  obtain ⟨hs, -⟩ := h.fields t ht
  exact (hst _).mp (hsrc _ (uq_spec hs).1)

theorem trE_labels {t t' : A} (hlab : ∀ x, R2 sLabel t x ↔ R2 sLabel t' x) :
    (trE h t).labels = (trE h t').labels := by
  simp only [trE]
  congr 1
  ext y
  simp [hlab]

theorem trE_resets {t t' : A} (hres : ∀ x, R2 sReset t x ↔ R2 sReset t' x) :
    (trE h t).resets = (trE h t').resets := by
  simp only [trE]
  congr 1
  ext y
  simp [hres]

theorem trE_resets_ne {t t' : A} (hd : ResetsDiff t t') : (trE h t).resets ≠ (trE h t').resets := by
  obtain ⟨z, hz⟩ := hd
  intro e
  have := mem_resets h t z
  rw [e, mem_resets h] at this
  exact hz this.symm

theorem trE_pred_sat {ρ σ : wB.Assignment A} (hc : ConstOK h ρ) (hE : EventSem σ)
    (hP : PredSem ρ σ) {t : A} (ht : Kd .trans t) (hpr : ∀ r, R2 sPRoot t r → V1 σ .PT r) :
    Pred.Sat (evOf h ρ σ) (trE h t).pred := by
  obtain ⟨-, -, hp, -⟩ := h.fields t ht
  have hr := (uq_spec hp).1
  have := pred_tree h ρ σ hc hE hP (pos h (uq sPRoot t)) (by rw [el_pos]; exact pn_root h hr)
  rw [el_pos] at this
  exact this.mp (hpr _ hr)

theorem trE_guard_sat {ρ σ : wB.Assignment A} (hc : ConstOK h ρ)
    (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (hG : GuardSem ρ σ) {t : A} (ht : Kd .trans t)
    (hgr : ∀ g, R2 sGRoot t g → V1 σ .GT g ∧ V1 σ .GD g) :
    ClockCond.Sat (delV ρ σ) (trE h t).guard := by
  obtain ⟨-, -, -, hg⟩ := h.fields t ht
  have hr := (uq_spec hg).1
  have := guard_tree h ρ σ hc hsum hG (pos h (uq sGRoot t)) (by rw [el_pos]; exact gn_root h hr)
  rw [el_pos] at this
  obtain ⟨h1, h2⟩ := hgr _ hr
  exact ⟨this.2.mp h2, this.1.mp h1⟩

include h in
theorem sum_of (ρ σ : wB.Assignment A) (hsum : SumSem ρ σ) :
    ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL) := by
  intro w hw
  obtain ⟨a1, a2, a3, a4⟩ := hsum w hw
  exact add_sem h _ _ _ _ a1 a2 a3 a4

theorem good_step {ρ0 ρ σ : wB.Assignment A} (hg : Good h ρ0 ρ) (hs : StepSem ρ σ) :
    Good h ρ0 σ ∨ GridPath0 (TA A) (cD ρ0) (cM ρ0) := by
  obtain ⟨hcp, ⟨pd, hpd⟩, hsum, hE, hP, hG, t, t', hT⟩ := hs
  obtain ⟨hc, hD, hM, hQ, -, k, p, p', ν, τ, τ', e, d, hpre, hνk, hst, hst2⟩ := hg
  obtain ⟨htt, htt', hsrc, hsrc', hlab, hpr, hpr', hgr, hgr', hupd⟩ := hT
  have hsumN := sum_of h ρ σ hsum
  have hQpos := hc.Qpos
  set dk : ℚ := (num3 (N0 σ .DL) : ℚ) / cQ ρ
  have hdk : 0 < dk := by
    have : 0 < num3 (N0 σ .DL) := by
      rcases Nat.eq_zero_or_pos (num3 (N0 σ .DL)) with h0 | h0
      · exact absurd hpd ((nz_iff h _).mpr h0 pd)
      · exact h0
    positivity
  -- the extended sequences
  let τN : ℕ → Transition := fun i => if i < k then τ i else trE h t
  let τN' : ℕ → Transition := fun i => if i < k then τ' i else trE h t'
  let eN : ℕ → Event := fun i => if i < k then e i else evOf h ρ σ
  let dN : ℕ → ℚ := fun i => if i < k then d i else dk
  have hdelV : (ν k).add dk = delV ρ σ := by rw [hνk]; rfl
  have hstep : StepOK (TA A) p p' ν τN τN' eN dN k := by
    simp only [StepOK, τN, τN', eN, dN, lt_irrefl, if_false]
    refine ⟨(mem_trans_iff h _).mpr ⟨t, htt, rfl⟩, (mem_trans_iff h _).mpr ⟨t', htt', rfl⟩,
      trE_src h htt hst hsrc, trE_src h htt' hst2 hsrc', trE_labels h hlab, evOf_valid h ρ σ,
      trE_pred_sat h hc hE hP htt hpr, trE_pred_sat h hc hE hP htt' hpr', hdk, ?_, ?_⟩
    · rw [hdelV]; exact trE_guard_sat h hc hsumN hG htt hgr
    · rw [hdelV]; exact trE_guard_sat h hc hsumN hG htt' hgr'
  have hpreN : Prefix (TA A) (cD ρ0) (cM ρ0) k p p' ν τN τN' eN dN := by
    obtain ⟨a, b, c, hall⟩ := hpre
    refine ⟨a, b, c, fun i hi => ?_⟩
    obtain ⟨s1, s2⟩ := hall i hi
    simp only [StepOK, TransOK, τN, τN', eN, dN, hi, if_true] at s1 s2 ⊢
    exact ⟨s1, s2⟩
  rcases hupd with ⟨hdiff, -⟩ | ⟨hndiff, hnbd, hU⟩
  · right
    refine grid_of_prefix hpreN hstep ?_
    simp only [τN, τN', lt_irrefl, if_false]
    exact trE_resets_ne h hdiff
  · left
    obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
    obtain ⟨hQs, -, -⟩ := copy_consts hcp
    obtain ⟨hMs, hDs⟩ := cM_copy hcp
    have hres : ∀ x, R2 sReset t x ↔ R2 sReset t' x := by
      intro x; by_contra hx; exact hndiff ⟨x, hx⟩
    have hds := (h.fields t htt).2.1
    have hds' := (h.fields t' htt').2.1
    let pN : ℕ → ℕ := fun i => if i ≤ k then p i else (pos h (uq sDst t)).val
    let pN' : ℕ → ℕ := fun i => if i ≤ k then p' i else (pos h (uq sDst t')).val
    let νN : ℕ → Valuation := fun i => if i ≤ k then ν i else encV σ (cQ σ)
    have hreg := region_sound h ρ σ hc t hsumN hU3 hU4
    refine ⟨constOK_copy h hcp hc, hDs.trans hD, hMs.trans hM, hQs.trans hQ, hnbd,
      k + 1, pN, pN', νN, τN, τN', eN, dN, ?_, by simp [νN], ?_, ?_⟩
    · obtain ⟨a, b, c, hall⟩ := hpreN
      refine ⟨by simp [pN, a], by simp [pN', b], by simp [νN, c], fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
      · obtain ⟨s1, s2⟩ := hall i hi
        simp only [StepOK, TransOK, pN, pN', νN, hi.le, show i + 1 ≤ k by omega,
          if_true] at s1 s2 ⊢
        exact ⟨s1, s2⟩
      · refine ⟨?_, ?_⟩
        · simp only [StepOK, pN, pN', νN, le_refl, if_true] at hstep ⊢
          exact hstep
        · simp only [TransOK, τN, τN', dN, pN, pN', νN, lt_irrefl, if_false, le_refl, if_true,
            show ¬ (i + 1 ≤ i) by omega]
          refine ⟨trE_resets h hres, rfl, rfl, ?_⟩
          rw [hdelV, ← hD, ← hM, hQs]
          exact hreg
    · intro q
      simp only [pN, show ¬ (k + 1 ≤ k) by omega, if_false]
      rw [hU1 q]
      constructor
      · intro hq; rw [(uq_spec hds).2 q hq]
      · intro e; rw [pos_injective h (Fin.ext e)]; exact (uq_spec hds).1
    · intro q
      simp only [pN', show ¬ (k + 1 ≤ k) by omega, if_false]
      rw [hU2 q]
      constructor
      · intro hq; rw [(uq_spec hds').2 q hq]
      · intro e; rw [pos_injective h (Fin.ext e)]; exact (uq_spec hds').1

theorem good_reach {ρ0 : wB.Assignment A} [LinearOrder A] (hi : InitSem ρ0) (hc : ConstSem ρ0)
    {ρ : wB.Assignment A} (hr : wSpec.Reach ρ0 ρ) :
    Good h ρ0 ρ ∨ GridPath0 (TA A) (cD ρ0) (cM ρ0) := by
  induction hr with
  | refl => exact Or.inl (good_init h ρ0 hi hc)
  | @tail b c _ hbc ih =>
    rcases ih with hg | hd
    · exact good_step h hg ((wSpec_step b c).mp hbc)
    · exact Or.inr hd

theorem sound_main [LinearOrder A] (hacc : wSpec.Accepts A) (hwf : A ⊨ wfSentence) :
    ¬ HasSynchronousResets (TA A) := by
  obtain ⟨ρ0, σ, hsrc, htgt, hreach⟩ := hacc
  have hsrc := (wSpec_src (A := A) ρ0).mp hsrc
  have htgt := (wSpec_tgt (A := A) σ).mp htgt
  have h := wfP_iff.mp hwf
  obtain ⟨-, hi, hc⟩ := hsrc.resolve_left (not_not.mpr hwf)
  obtain ⟨x, hx⟩ := htgt.resolve_left (not_not.mpr hwf)
  have hgrid : GridPath0 (TA A) (cD ρ0) (cM ρ0) := by
    rcases good_reach h hi hc hreach with hg | hd
    · exact absurd hx (hg.2.2.2.2.1 x)
    · exact hd
  have hok := constOK_of h ρ0 hc
  have hD : 0 < cD ρ0 := by
    simp only [cD]; have := hok.Qpos; positivity
  apply not_sync_of_bad
  refine bad_of_grid0 hD (Finset.range (nA A)) (fun τ hτ z hz => ?_) (guardsInt h ρ0 hok) hgrid
  obtain ⟨t, -, rfl⟩ := (mem_trans_iff h τ).mp hτ
  exact Finset.mem_range.mpr (resets_lt h t hz)

end Proof
