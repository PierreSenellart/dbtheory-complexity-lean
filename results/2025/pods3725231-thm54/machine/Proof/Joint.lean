import Proof.Runs

/-!
# Synchronous resets through joint runs

Two runs with the same outputs reset the same clocks until the first position where their resets
differ, so up to that position they share their valuations. `T` fails to have synchronous resets
exactly when a joint configuration (two states and one valuation) is reachable from which two
transitions with the same labels and different resets are enabled by a common event.
-/

namespace Memb

open Problem Hard

structure JConf where
  p : ℕ
  p' : ℕ
  ν : Valuation

/-- A joint step: two transitions with the same labels and resets, read by a common event after a
common positive delay. -/
def JStep (T : Instance) (c d : JConf) : Prop :=
  ∃ τ ∈ T.trans, ∃ τ' ∈ T.trans, ∃ (e : Event) (δ : ℚ), e.Valid ∧ 0 < δ ∧
    τ.src = c.p ∧ τ'.src = c.p' ∧ τ.labels = τ'.labels ∧ τ.resets = τ'.resets ∧
    Pred.Sat e τ.pred ∧ Pred.Sat e τ'.pred ∧
    ClockCond.Sat (c.ν.add δ) τ.guard ∧ ClockCond.Sat (c.ν.add δ) τ'.guard ∧
    d = ⟨τ.dst, τ'.dst, Valuation.reset τ.resets (c.ν.add δ)⟩

/-- Two enabled transitions with the same labels and different resets. -/
def JBad (T : Instance) (c : JConf) : Prop :=
  ∃ τ ∈ T.trans, ∃ τ' ∈ T.trans, ∃ (e : Event) (δ : ℚ), e.Valid ∧ 0 < δ ∧
    τ.src = c.p ∧ τ'.src = c.p' ∧ τ.labels = τ'.labels ∧ τ.resets ≠ τ'.resets ∧
    Pred.Sat e τ.pred ∧ Pred.Sat e τ'.pred ∧
    ClockCond.Sat (c.ν.add δ) τ.guard ∧ ClockCond.Sat (c.ν.add δ) τ'.guard

def jinit (T : Instance) : JConf := ⟨T.init, T.init, Valuation.empty⟩

def JReach (T : Instance) : Prop :=
  ∃ c, Relation.ReflTransGen (JStep T) (jinit T) c ∧ JBad T c

theorem δt_pos {S : TimedStream} (hS : S.Valid) {i l : ℕ} (hi : 1 ≤ i) (hil : i < l)
    (hl : l ≤ S.n) : 0 < S.δt l := by
  unfold TimedStream.δt
  rw [if_neg (by omega)]
  have := hS.2 (l - 1) (by omega) (by omega)
  rw [show l - 1 + 1 = l by omega] at this
  linarith

theorem jreach_of_not_sync {T : Instance} (h : ¬ HasSynchronousResets T) : JReach T := by
  classical
  simp only [HasSynchronousResets, not_forall] at h
  obtain ⟨S, hS, i, j, p, p', ν, ν', τ, τ', hr, hr', hlab, k, hik, hkj, hres⟩ := h
  obtain ⟨hi, hij, hjn, hp0, hν0, hrun⟩ := hr
  obtain ⟨_, _, _, hp0', hν0', hrun'⟩ := hr'
  have hex : ∃ k, i ≤ k ∧ k ≤ j ∧ (τ k).resets ≠ (τ' k).resets := ⟨k, hik, hkj, hres⟩
  let k₀ := Nat.find hex
  obtain ⟨hk₀i, hk₀j, hk₀r⟩ := Nat.find_spec hex
  have hbefore : ∀ l, i ≤ l → l < k₀ → (τ l).resets = (τ' l).resets := by
    intro l hl1 hl2
    by_contra hne
    exact Nat.find_min hex hl2 ⟨hl1, by omega, hne⟩
  have hνeq : ∀ l, i ≤ l → l ≤ k₀ → ν l = ν' l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; rw [hν0, hν0']
    | succ l hl ih =>
      intro hl2
      rw [(hrun l hl (by omega)).2.2.2.2.2, (hrun' l hl (by omega)).2.2.2.2.2, ih (by omega),
        hbefore l hl (by omega)]
  -- the delay used for the joint step at position `l`
  let δ : ℕ → ℚ := fun l => if l = i then 1 else S.δt l
  have hδpos : ∀ l, i ≤ l → l ≤ j → 0 < δ l := by
    intro l hl1 hl2
    simp only [δ]
    split_ifs with h
    · norm_num
    · exact δt_pos hS hi (by omega) (by omega)
  have hδadd : ∀ l, i ≤ l → l ≤ k₀ → (ν l).add (δ l) = (ν l).add (S.δt l) := by
    intro l hl1 _
    simp only [δ]
    split_ifs with h
    · subst h; rw [hν0]; simp
    · rfl
  have hreach : ∀ l, i ≤ l → l ≤ k₀ →
      Relation.ReflTransGen (JStep T) (jinit T) ⟨p l, p' l, ν l⟩ := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; rw [hp0, hp0', hν0]; exact Relation.ReflTransGen.refl
    | succ l hl ih =>
      intro hl2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrun l hl (by omega)
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hrun' l hl (by omega)
      refine (ih (by omega)).tail ⟨τ l, h1, τ' l, h1', S.e l, δ l,
        (hS.1 l (by omega) (by omega)).1, hδpos l hl (by omega), h2, h2',
        hlab l hl (by omega), hbefore l hl (by omega), h4, h4', ?_, ?_, ?_⟩
      · rw [hδadd l hl (by omega)]; exact h5
      · rw [hδadd l hl (by omega), hνeq l hl (by omega)]; exact h5'
      · rw [hδadd l hl (by omega), ← h6, h3, h3']
  obtain ⟨h1, h2, -, h4, h5, -⟩ := hrun k₀ hk₀i hk₀j
  obtain ⟨h1', h2', -, h4', h5', -⟩ := hrun' k₀ hk₀i hk₀j
  refine ⟨_, hreach k₀ hk₀i le_rfl, τ k₀, h1, τ' k₀, h1', S.e k₀, δ k₀,
    (hS.1 k₀ (by omega) (by omega)).1, hδpos k₀ hk₀i hk₀j, h2, h2',
    hlab k₀ hk₀i hk₀j, hk₀r, h4, h4', ?_, ?_⟩
  · rw [hδadd k₀ hk₀i le_rfl]; exact h5
  · rw [hδadd k₀ hk₀i le_rfl, hνeq k₀ hk₀i le_rfl]; exact h5'

/-! ### From joint runs to two runs -/

/-- The stream extended by one event, at time `t n + δ`. -/
def extS (S : TimedStream) (e₀ : Event) (δ₀ : ℚ) : TimedStream :=
  ⟨S.n + 1, Function.update S.e (S.n + 1) e₀, Function.update S.t (S.n + 1) (S.t S.n + δ₀)⟩

theorem extS_δt_old (S : TimedStream) (e₀ : Event) (δ₀ : ℚ) (k : ℕ) (hk : k ≤ S.n) :
    (extS S e₀ δ₀).δt k = S.δt k := by
  simp only [TimedStream.δt, extS]
  split_ifs with h
  · rw [Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem extS_e_old (S : TimedStream) (e₀ : Event) (δ₀ : ℚ) (k : ℕ) (hk : k ≤ S.n) :
    (extS S e₀ δ₀).e k = S.e k := by
  simp only [extS]; rw [Function.update_of_ne (by omega)]

theorem extS_e_new (S : TimedStream) (e₀ : Event) (δ₀ : ℚ) :
    (extS S e₀ δ₀).e (S.n + 1) = e₀ := by
  simp only [extS, Function.update_self]

theorem extS_δt_new (S : TimedStream) (e₀ : Event) (δ₀ : ℚ) (h0 : S.t 0 = 0) :
    (extS S e₀ δ₀).δt (S.n + 1) = δ₀ := by
  simp only [TimedStream.δt, extS, Function.update_self]
  split_ifs with h
  · have : S.n = 0 := by omega
    simp [this, h0]
  · rw [show S.n + 1 - 1 = S.n by omega, Function.update_of_ne (by omega)]; ring

/-- The data of a joint run of `S.n` steps ending in `c`, with times starting at `0`. -/
def JData (T : Instance) (c : JConf) (S : TimedStream) (p p' : ℕ → ℕ) (ν : ℕ → Valuation)
    (τ τ' : ℕ → Transition) : Prop :=
  S.t 0 = 0 ∧ (∀ k, 1 ≤ k → k ≤ S.n → (S.e k).Valid ∧ 0 ≤ S.t k ∧ S.t (k - 1) < S.t k) ∧
  p 1 = T.init ∧ p' 1 = T.init ∧ ν 1 = Valuation.empty ∧
  (∀ k, 1 ≤ k → k ≤ S.n →
    τ k ∈ T.trans ∧ τ' k ∈ T.trans ∧ (τ k).src = p k ∧ (τ' k).src = p' k ∧
    (τ k).dst = p (k + 1) ∧ (τ' k).dst = p' (k + 1) ∧
    Pred.Sat (S.e k) (τ k).pred ∧ Pred.Sat (S.e k) (τ' k).pred ∧
    ClockCond.Sat ((ν k).add (S.δt k)) (τ k).guard ∧
    ClockCond.Sat ((ν k).add (S.δt k)) (τ' k).guard ∧
    ν (k + 1) = Valuation.reset (τ k).resets ((ν k).add (S.δt k)) ∧
    (τ k).labels = (τ' k).labels ∧ (τ k).resets = (τ' k).resets) ∧
  p (S.n + 1) = c.p ∧ p' (S.n + 1) = c.p' ∧ ν (S.n + 1) = c.ν

theorem extS_valid {S : TimedStream} (hS : ∀ k, 1 ≤ k → k ≤ S.n →
    (S.e k).Valid ∧ 0 ≤ S.t k ∧ S.t (k - 1) < S.t k) (h0 : S.t 0 = 0)
    {e₀ : Event} {δ₀ : ℚ} (he : e₀.Valid) (hδ : 0 < δ₀) :
    ∀ k, 1 ≤ k → k ≤ (extS S e₀ δ₀).n → ((extS S e₀ δ₀).e k).Valid ∧ 0 ≤ (extS S e₀ δ₀).t k ∧
      (extS S e₀ δ₀).t (k - 1) < (extS S e₀ δ₀).t k := by
  intro k hk1 hk2
  simp only [extS] at hk2 ⊢
  by_cases hk : k = S.n + 1
  · subst hk
    simp only [Function.update_self, Nat.add_sub_cancel]
    rw [Function.update_of_ne (by omega)]
    have : 0 ≤ S.t S.n := by
      rcases Nat.eq_zero_or_pos S.n with h | h
      · rw [h, h0]
      · exact (hS S.n h le_rfl).2.1
    exact ⟨he, by linarith, by linarith⟩
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, Function.update_of_ne (by omega)]
    exact hS k hk1 (by omega)

theorem extS_valid' {S : TimedStream} (hS : ∀ k, 1 ≤ k → k ≤ S.n →
    (S.e k).Valid ∧ 0 ≤ S.t k ∧ S.t (k - 1) < S.t k) : S.Valid := by
  refine ⟨fun k hk1 hk2 => ⟨(hS k hk1 hk2).1, (hS k hk1 hk2).2.1⟩, fun k hk1 hk2 => ?_⟩
  have := (hS (k + 1) (by omega) (by omega)).2.2
  simpa using this

theorem jdata_of_reach {T : Instance} {c : JConf}
    (h : Relation.ReflTransGen (JStep T) (jinit T) c) :
    ∃ S p p' ν τ τ', JData T c S p p' ν τ τ' := by
  induction h with
  | refl =>
    exact ⟨⟨0, fun _ => ev0, fun _ => 0⟩, fun _ => T.init, fun _ => T.init,
      fun _ => Valuation.empty, fun _ => ⟨0, .top, .top, ∅, ∅, 0⟩,
      fun _ => ⟨0, .top, .top, ∅, ∅, 0⟩, rfl, fun k h1 h2 => absurd h2 (by simp; omega),
      rfl, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega), rfl, rfl, rfl⟩
  | @tail b c' _ hstep ih =>
    obtain ⟨S, p, p', ν, τ, τ', h0, hval, hp1, hp1', hν1, hrun, hpn, hpn', hνn⟩ := ih
    obtain ⟨τ₀, hτ₀, τ₀', hτ₀', e₀, δ₀, he₀, hδ₀, hs, hs', hl, hr, hP, hP', hg, hg', rfl⟩ := hstep
    refine ⟨extS S e₀ δ₀, Function.update p (S.n + 2) τ₀.dst,
      Function.update p' (S.n + 2) τ₀'.dst,
      Function.update ν (S.n + 2) (Valuation.reset τ₀.resets (b.ν.add δ₀)),
      Function.update τ (S.n + 1) τ₀, Function.update τ' (S.n + 1) τ₀', ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · simp only [extS]; rw [Function.update_of_ne (by omega)]; exact h0
    · exact extS_valid hval h0 he₀ hδ₀
    · rw [Function.update_of_ne (by omega)]; exact hp1
    · rw [Function.update_of_ne (by omega)]; exact hp1'
    · rw [Function.update_of_ne (by omega)]; exact hν1
    · intro k hk1 hk2
      simp only [extS] at hk2
      by_cases hk : k = S.n + 1
      · subst hk
        rw [extS_δt_new S e₀ δ₀ h0, extS_e_new]
        simp only [Function.update_self, Function.update_apply,
          show S.n + 1 + 1 = S.n + 2 by omega, show S.n + 1 ≠ S.n + 2 by omega, if_true,
          if_false, hpn, hpn', hνn]
        refine ⟨hτ₀, hτ₀', hs, hs', ?_, ?_, hP, hP', hg, hg', ?_, hl, hr⟩ <;> first | trivial | rfl
      · have hkn : k ≤ S.n := by omega
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hrun k hk1 hkn
        rw [extS_δt_old S e₀ δ₀ k hkn, extS_e_old S e₀ δ₀ k hkn]
        simp only [Function.update_apply, hk, show k ≠ S.n + 2 by omega,
          show k + 1 ≠ S.n + 2 by omega, if_false]
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
    · simp only [extS, Function.update_self]
    · simp only [extS, Function.update_self]
    · simp only [extS, Function.update_self]

theorem not_sync_of_jreach {T : Instance} (h : JReach T) : ¬ HasSynchronousResets T := by
  obtain ⟨c, hc, τA, hA, τB, hB, e₀, δ₀, he₀, hδ₀, hs, hs', hl, hr, hP, hP', hg, hg'⟩ := h
  obtain ⟨S, p, p', ν, τ, τ', h0, hval, hp1, hp1', hν1, hrun, hpn, hpn', hνn⟩ := jdata_of_reach hc
  intro hsync
  let S' := extS S e₀ δ₀
  have hS' : S'.Valid := extS_valid' (extS_valid hval h0 he₀ hδ₀)
  have run : ∀ (σ : ℕ → Transition) (q : ℕ → ℕ) (τX : Transition), τX ∈ T.trans →
      τX.src = q (S.n + 1) → Pred.Sat e₀ τX.pred →
      ClockCond.Sat (c.ν.add δ₀) τX.guard → q 1 = T.init →
      (∀ k, 1 ≤ k → k ≤ S.n → σ k ∈ T.trans ∧ (σ k).src = q k ∧ (σ k).dst = q (k + 1) ∧
        Pred.Sat (S.e k) (σ k).pred ∧ ClockCond.Sat ((ν k).add (S.δt k)) (σ k).guard ∧
        ν (k + 1) = Valuation.reset (σ k).resets ((ν k).add (S.δt k))) →
      ν (S.n + 1) = c.ν →
      IsRun T S' 1 (S.n + 1) (Function.update q (S.n + 2) τX.dst)
        (Function.update ν (S.n + 2) (Valuation.reset τX.resets (c.ν.add δ₀)))
        (Function.update σ (S.n + 1) τX) := by
    intro σ q τX hX hXs hXP hXg hq1 hσ hνc
    refine ⟨le_rfl, by omega, le_rfl, ?_, ?_, fun k hk1 hk2 => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hq1
    · rw [Function.update_of_ne (by omega)]; exact hν1
    · by_cases hk : k = S.n + 1
      · subst hk
        rw [extS_δt_new S e₀ δ₀ h0, extS_e_new]
        simp only [Function.update_self, Function.update_apply,
          show S.n + 1 + 1 = S.n + 2 by omega, show S.n + 1 ≠ S.n + 2 by omega,
          if_false, hνc]
        refine ⟨hX, hXs, ?_, hXP, hXg, ?_⟩ <;> first | trivial | rfl
      · have hkn : k ≤ S.n := by omega
        obtain ⟨a1, a2, a3, a4, a5, hν'⟩ := hσ k hk1 hkn
        rw [extS_δt_old S e₀ δ₀ k hkn, extS_e_old S e₀ δ₀ k hkn]
        simp only [Function.update_apply, hk, show k ≠ S.n + 2 by omega,
          show k + 1 ≠ S.n + 2 by omega, if_false]
        exact ⟨a1, a2, a3, a4, a5, hν'⟩
  have r1 := run τ p τA hA (by rw [hpn]; exact hs) hP hg hp1 (fun k hk1 hk2 =>
    let h := hrun k hk1 hk2; ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩) hνn
  have r2 := run τ' p' τB hB (by rw [hpn']; exact hs') hP' hg' hp1' (fun k hk1 hk2 =>
    let h := hrun k hk1 hk2; ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h.2.2.2.2.2.2.2.2.2.2.1⟩) hνn
  have hlab : ∀ k, 1 ≤ k → k ≤ S.n + 1 →
      (Function.update τ (S.n + 1) τA k).labels = (Function.update τ' (S.n + 1) τB k).labels := by
    intro k hk1 hk2
    by_cases hk : k = S.n + 1
    · subst hk; simp only [Function.update_self]; exact hl
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact (hrun k hk1 (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
  have := hsync S' hS' 1 (S.n + 1) _ _ _ _ _ _ r1 r2 hlab (S.n + 1) (by omega) le_rfl
  simp only [Function.update_self] at this
  exact hr this

theorem not_sync_iff_jreach (T : Instance) : ¬ HasSynchronousResets T ↔ JReach T :=
  ⟨jreach_of_not_sync, not_sync_of_jreach⟩

end Memb
