import Proof.HSound
import Proof.HRank

/-!
# Hardness: an accepting computation gives a bad path

Runs of the output automaton are built step by step (`RunTo`); reaching the
accepting control, the two gadget transitions finish a bad path.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

/-! ### Run prefixes -/

/-- A run prefix of length `j` ending at the control `u` with valuation `V`. -/
def RunTo (j : ℕ) (u : OU A) (V : Valuation) : Prop :=
  ∃ (p : ℕ → ℕ) (ν : ℕ → Valuation) (τ : ℕ → Transition) (δ : ℕ → ℚ),
    p 0 = (TA (OU A)).init ∧ ν 0 = Valuation.empty ∧
    (∀ k < j, τ k ∈ (TA (OU A)).trans ∧ (τ k).src = p k ∧ (τ k).dst = p (k + 1) ∧ 0 < δ k ∧
      ClockCond.Sat ((ν k).add (δ k)) (τ k).guard ∧
      ν (k + 1) = Valuation.reset (τ k).resets ((ν k).add (δ k))) ∧
    p j = (pos (hO A) u).val ∧ ν j = V

/-- Reachable pairs of a control and a valuation. -/
def RReach (u : OU A) (V : Valuation) : Prop := ∃ j, RunTo j u V

theorem rreach_init : RReach (eInit : OU A) Valuation.empty := by
  refine ⟨0, fun _ => (TA (OU A)).init, fun _ => Valuation.empty, fun _ => ⟨0, .top, .top, ∅, ∅, 0⟩,
    fun _ => 1, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), ?_, rfl⟩
  show (TA (OU A)).init = _
  rw [init_eq (hO A), initE_eq]

theorem trE_mem (t : OU A) (k : TK) (hk : t.1.1 = .tr k) : trE (hO A) t ∈ (TA (OU A)).trans :=
  (mem_trans_iff (hO A) _).mpr ⟨t, by rw [ou_kind, hk]; rfl, rfl⟩

/-- Extending a run prefix by one transition. -/
theorem rreach_step {u : OU A} {V : Valuation} (hr : RReach u V) (t : OU A) (k : TK)
    (hk : t.1.1 = .tr k) (hs : SrcR k t.1.2 u.1.1 u.1.2) (u' : OU A)
    (hd : DstR k t.1.2 u'.1.1 u'.1.2) {δ : ℚ} (hδ : 0 < δ)
    (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    RReach u' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨j, p, ν, τ, δs, hp0, hν0, hall, hpj, hνj⟩ := hr
  refine ⟨j + 1, fun i => if i ≤ j then p i else (pos (hO A) u').val,
    fun i => if i ≤ j then ν i else Valuation.reset (trE (hO A) t).resets (V.add δ),
    fun i => if i < j then τ i else trE (hO A) t, fun i => if i < j then δs i else δ,
    by simp [hp0], by simp [hν0], fun i hi => ?_, by simp, by simp⟩
  by_cases hij : i < j
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall i hij
    simp only [hij, if_true, show i ≤ j by omega, show i + 1 ≤ j by omega]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have e : i = j := by omega
    subst e
    simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ (i + 1 ≤ i) by omega]
    refine ⟨trE_mem t k hk, ?_, (dst_iff t k hk u').mpr hd, hδ, ?_, ?_⟩
    · rw [hpj]; exact (src_iff t k hk u).mpr hs
    · rw [hνj]; exact hg
    · rw [hνj]

/-! ### The gadget -/

theorem pred_sat (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (e : Event) :
    Pred.Sat e (trE (hO A) t).pred := by
  have hu := (uq_spec (pRoot_uniq t k hk)).1
  rw [ou_pRoot] at hu
  obtain ⟨k', -, h2, -⟩ := hu
  have : (trE (hO A) t).pred = .top := by
    simp only [trE]
    apply treeP_other
    rw [el_pos, ou_kind, ou_kind, ou_kind, ou_kind, h2]
    simp [kindT]
  rw [this]; trivial

/-- The gadget transitions. -/
noncomputable def eG (k : TK) (hk : k = .g1 ∨ k = .g2) (hw : MWF A) : OU A :=
  mkO (.tr k) (mt A) ⟨hw, by rcases hk with rfl | rfl <;> exact allMin_amin⟩

theorem labels_g (k : TK) (hk : k = .g1 ∨ k = .g2) (hw : MWF A) :
    (trE (hO A) (eG k hk hw)).labels = ∅ := by
  ext n
  simp only [Finset.notMem_empty, iff_false]
  intro hn
  obtain ⟨y, -, hy⟩ := (label_iff _ n).mp hn
  rw [ou_label] at hy
  obtain ⟨k', h1, h2, h3, -⟩ := hy
  have e : HT.tr k = HT.tr k' := h1
  cases e
  rcases hk with rfl | rfl
  · exact h2 rfl
  · exact h3 rfl

theorem bad_of_acc (hw : MWF A) {u : OU A} (hu : u.1.1 = .idx .acc) {V : Valuation}
    (hr : RReach u V) : BadPath (TA (OU A)) := by
  obtain ⟨j, p, ν, τ, δs, hp0, hν0, hall, hpj, hνj⟩ := hr
  have h1 : (.g1 : TK) = .g1 ∨ (.g1 : TK) = .g2 := Or.inl rfl
  have h2 : (.g2 : TK) = .g1 ∨ (.g2 : TK) = .g2 := Or.inr rfl
  set t1 := eG .g1 h1 hw
  set t2 := eG .g2 h2 hw
  have hk1 : t1.1.1 = .tr .g1 := rfl
  have hk2 : t2.1.1 = .tr .g2 := rfl
  have hum : AllMin u.1.2 := by have := u.2; rw [hu] at this; exact this
  have hsrc : ∀ (t : OU A) (k : TK) (hk : t.1.1 = .tr k), (k = .g1 ∨ k = .g2) →
      (trE (hO A) t).src = p j := by
    intro t k hk hg
    rw [hpj, src_iff t k hk u]
    rcases hg with rfl | rfl <;> exact ⟨hu, hum⟩
  obtain ⟨fp, a0, hf⟩ := exists_first (posn_ex hw)
  have hres : (trE (hO A) t1).resets ≠ (trE (hO A) t2).resets := by
    intro e
    have hm : (pos (hO A) (eW fp a0 hf.1)).val ∈ (trE (hO A) t2).resets := by
      rw [reset_iff t2 .g2 hk2, eW_1, eW_2]
      exact ⟨rfl, by simpa using hf, tail2_tup _ _⟩
    rw [← e, reset_iff t1 .g1 hk1] at hm
    exact hm
  let ev : Event := ⟨0, fun _ => none⟩
  refine ⟨j, p, p, ν, fun i => if i < j then τ i else trE (hO A) t1,
    fun i => if i < j then τ i else trE (hO A) t2, fun _ => ev,
    fun i => if i < j then δs i else 1, hp0, hp0, hν0, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have hev : ev.Valid := by simp [Event.Valid, ev]
    by_cases hij : i < j
    · obtain ⟨m1, m2, -, m4, m5, -⟩ := hall i hij
      obtain ⟨tt, htt, et⟩ := (mem_trans_iff (hO A) _).mp m1
      obtain ⟨kk, hkk⟩ := trans_kind tt htt
      simp only [hij, if_true]
      refine ⟨m1, m1, m2, m2, trivial, hev, ?_, ?_, m4, m5, m5⟩ <;>
        (rw [et]; exact pred_sat tt kk hkk ev)
    · have e : i = j := by omega
      subst e
      simp only [lt_irrefl, if_false]
      refine ⟨trE_mem t1 _ hk1, trE_mem t2 _ hk2, hsrc t1 _ hk1 h1, hsrc t2 _ hk2 h2, ?_, hev,
        pred_sat t1 _ hk1 ev, pred_sat t2 _ hk2 ev, one_pos, guard_sat_ntm t1 _ hk1 rfl _,
        guard_sat_ntm t2 _ hk2 rfl _⟩
      rw [labels_g, labels_g]
  · obtain ⟨-, -, m3, -, -, m6⟩ := hall i hi
    simp only [hi, if_true]
    exact ⟨trivial, m3, m3, m6⟩
  · simp only [lt_irrefl, if_false]
    exact hres

/-! ### Clock values -/

/-- The timing clock of a slot. -/
noncomputable abbrev wN (p a : A) (hp : TMPosn p) : ℕ := (pos (hO A) (eW p a hp)).val
/-- The bit clock of a slot. -/
noncomputable abbrev zN (p a : A) (hp : TMPosn p) : ℕ := (pos (hO A) (eZ p a hp)).val

/-- The clocks of a slot hold the values of a sweep at the slot of rank `i`,
and their agreement is `B`. -/
def ClkOK (V : Valuation) (i : ℕ) (p a : A) (hp : TMPosn p) (B : Prop) : Prop :=
  V (wN p a hp) = some (CW (nSl A) i (rk p a)) ∧
    ∃ v, V (zN p a hp) = some v ∧ CW (nSl A) i (rk p a) ≤ v ∧ (v = CW (nSl A) i (rk p a) ↔ B)

/-- The clocks of a slot agree (not visited yet in the first sweep). -/
def FreshOK (V : Valuation) (p a : A) (hp : TMPosn p) : Prop :=
  ∃ v, 0 ≤ v ∧ V (wN p a hp) = some v ∧ V (zN p a hp) = some v

theorem val_w (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (V : Valuation) (δ : ℚ) (p a : A)
    (hp : TMPosn p) :
    Valuation.reset (trE (hO A) t).resets (V.add δ) (wN p a hp) =
      if RW k t.1.2 p a then some 0 else (V (wN p a hp)).map (· + δ) := by
  have ew := reset_iff t k hk (eW p a hp)
  rw [eW_1, eW_2] at ew
  simp only [Valuation.reset, Valuation.add]
  by_cases h : RW k t.1.2 p a
  · rw [if_pos (ew.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (ew.mp h')), if_neg h]

theorem val_z (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (V : Valuation) (δ : ℚ) (p a : A)
    (hp : TMPosn p) :
    Valuation.reset (trE (hO A) t).resets (V.add δ) (zN p a hp) =
      if RZ k t.1.2 p a then some 0 else (V (zN p a hp)).map (· + δ) := by
  have ez := reset_iff t k hk (eZ p a hp)
  rw [eZ_1, eZ_2] at ez
  simp only [Valuation.reset, Valuation.add]
  by_cases h : RZ k t.1.2 p a
  · rw [if_pos (ez.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (ez.mp h')), if_neg h]

section Clk

variable (t : OU A) (k : TK) (hk : t.1.1 = .tr k) {V : Valuation} {p a : A} {hp : TMPosn p}

include hk

theorem clk_keep {i : ℕ} {B : Prop} (hc : ClkOK V i p a hp B) (hi : i < nSl A)
    (hne : rk p a ≠ i) (hw : ¬ RW k t.1.2 p a) (hz : ¬ RZ k t.1.2 p a) :
    ClkOK (Valuation.reset (trE (hO A) t).resets (V.add (1 / nSl A))) ((i + 1) % nSl A) p a hp B := by
  obtain ⟨h1, v, h2, h3, h4⟩ := hc
  have e := CW_succ (rk_lt (a := a) hp) hi hne
  refine ⟨?_, v + 1 / nSl A, ?_, ?_, ?_⟩
  · rw [val_w t k hk, if_neg hw, h1, e]; rfl
  · rw [val_z t k hk, if_neg hz, h2]; rfl
  · rw [e]; linarith
  · rw [e, add_left_inj]; exact h4

theorem clk_cur {i : ℕ} {v : ℚ} (hzv : V (zN p a hp) = some v) (hv : 0 ≤ v) (hi : i < nSl A)
    (hr : rk p a = i) (hw : RW k t.1.2 p a) :
    ClkOK (Valuation.reset (trE (hO A) t).resets (V.add (1 / nSl A))) ((i + 1) % nSl A) p a hp
      (RZ k t.1.2 p a) := by
  have e : CW (nSl A) ((i + 1) % nSl A) (rk p a) = 0 := by rw [hr]; exact CW_self hi
  have hN : (0 : ℚ) < 1 / nSl A := by
    have : 0 < nSl A := by omega
    positivity
  rw [ClkOK, e, val_w t k hk, if_pos hw, val_z t k hk]
  refine ⟨rfl, ?_⟩
  by_cases hz : RZ k t.1.2 p a
  · rw [if_pos hz]; exact ⟨0, rfl, le_rfl, by simp [hz]⟩
  · rw [if_neg hz, hzv]
    refine ⟨v + 1 / nSl A, rfl, by linarith, ?_⟩
    simp only [hz, iff_false]; intro h; linarith

theorem fresh_keep {δ : ℚ} (hδ : 0 < δ) (hf : FreshOK V p a hp) (hw : ¬ RW k t.1.2 p a)
    (hz : ¬ RZ k t.1.2 p a) :
    FreshOK (Valuation.reset (trE (hO A) t).resets (V.add δ)) p a hp := by
  obtain ⟨v, h0, h1, h2⟩ := hf
  refine ⟨v + δ, by linarith, ?_, ?_⟩
  · rw [val_w t k hk, if_neg hw, h1]; rfl
  · rw [val_z t k hk, if_neg hz, h2]; rfl

theorem fresh_reset {δ : ℚ} (hw : RW k t.1.2 p a) (hz : RZ k t.1.2 p a) :
    FreshOK (Valuation.reset (trE (hO A) t).resets (V.add δ)) p a hp := by
  refine ⟨0, le_rfl, ?_, ?_⟩
  · rw [val_w t k hk, if_pos hw]
  · rw [val_z t k hk, if_pos hz]

theorem guard_main (htm : isTM k = true) (hs : SlotOf k t.1.2 p a) {i : ℕ} {B : Prop}
    (hc : ClkOK V i p a hp B) (hr : rk p a = i) (hi : i < nSl A) (hb : bit1 k = true ↔ B) :
    ClockCond.Sat (V.add (1 / nSl A)) (trE (hO A) t).guard := by
  obtain ⟨h1, v, h2, h3, h4⟩ := hc
  rw [hr] at h1 h3 h4
  have e := CW_cur hi
  rw [guard_sat_tm t k hk htm _ p a hp hs]
  refine ⟨?_, v + 1 / nSl A, ?_, ?_⟩
  · simp only [Valuation.add]; rw [h1, Option.map_some, e]
  · simp only [Valuation.add]; rw [h2]; rfl
  · by_cases hb' : bit1 k = true
    · rw [if_pos hb', h4.mpr (hb.mp hb'), e]
    · rw [if_neg hb']
      have : v ≠ CW (nSl A) i i := fun h => hb' (hb.mpr (h4.mp h))
      have := lt_of_le_of_ne h3 (Ne.symm this)
      linarith

end Clk

theorem clk_congr {V : Valuation} {i : ℕ} {p a : A} {hp : TMPosn p} {B B' : Prop}
    (hc : ClkOK V i p a hp B) (hB : B ↔ B') : ClkOK V i p a hp B' := by
  obtain ⟨h1, v, h2, h3, h4⟩ := hc
  exact ⟨h1, v, h2, h3, h4.trans hB⟩

end Proof
