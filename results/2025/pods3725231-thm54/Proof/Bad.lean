import Problem

/-!
# Failing synchronous resets, as a single path

A timed CEA fails to have synchronous resets iff there are two runs from the
initial state, with a common clock valuation, that agree on their outputs and
resets for `m` steps and then take, on the same event and after the same delay,
two transitions with the same output and different resets.
-/

namespace Proof

open Problem

/-- The empty valuation is unchanged by a delay. -/
@[simp] theorem empty_add (t : ℚ) : Valuation.empty.add t = Valuation.empty := by
  funext z; simp [Valuation.add, Valuation.empty]

/-- A bad path of length `m + 1`. -/
def BadPath (T : Instance) : Prop :=
  ∃ (m : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition) (e : ℕ → Event)
    (δ : ℕ → ℚ),
    p 0 = T.init ∧ p' 0 = T.init ∧ ν 0 = Valuation.empty ∧
    (∀ k ≤ m, τ k ∈ T.trans ∧ τ' k ∈ T.trans ∧ (τ k).src = p k ∧ (τ' k).src = p' k ∧
      (τ k).labels = (τ' k).labels ∧ (e k).Valid ∧ Pred.Sat (e k) (τ k).pred ∧
      Pred.Sat (e k) (τ' k).pred ∧ 0 < δ k ∧
      ClockCond.Sat ((ν k).add (δ k)) (τ k).guard ∧
      ClockCond.Sat ((ν k).add (δ k)) (τ' k).guard) ∧
    (∀ k < m, (τ k).resets = (τ' k).resets ∧ (τ k).dst = p (k + 1) ∧
      (τ' k).dst = p' (k + 1) ∧ ν (k + 1) = Valuation.reset (τ k).resets ((ν k).add (δ k))) ∧
    (τ m).resets ≠ (τ' m).resets

/-- The timestamps of the stream built from the delays of a bad path. -/
def stamps (δ : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => stamps δ k + δ k

theorem stamps_pos (δ : ℕ → ℚ) (hδ : ∀ k, 0 < δ k) : ∀ k, 0 ≤ stamps δ k
  | 0 => le_rfl
  | k + 1 => by simp only [stamps]; have := stamps_pos δ hδ k; have := hδ k; linarith

theorem not_sync_of_bad {T : Instance} (hb : BadPath T) : ¬ HasSynchronousResets T := by
  obtain ⟨m, p, p', ν, τ, τ', e, δ, hp0, hp'0, hν0, hall, hlt, hm⟩ := hb
  -- make the delays positive everywhere
  let δ' : ℕ → ℚ := fun k => if k ≤ m then δ k else 1
  have hδ' : ∀ k, 0 < δ' k := by
    intro k; simp only [δ']; split_ifs with hk
    · exact (hall k hk).2.2.2.2.2.2.2.2.1
    · norm_num
  let S : TimedStream := ⟨m + 1, fun k => e (k - 1), fun k => stamps δ' k⟩
  have hδt : ∀ k, 1 ≤ k → S.δt k = δ' (k - 1) := by
    intro k hk
    simp only [TimedStream.δt, S]
    split_ifs with h1
    · subst h1; simp [stamps]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
      simp [stamps]
  have hS : S.Valid := by
    refine ⟨fun k hk1 hk2 => ⟨?_, stamps_pos δ' hδ' k⟩, fun k hk1 hk2 => ?_⟩
    · exact (hall (k - 1) (by simp only [S] at hk2; omega)).2.2.2.2.2.1
    · simp only [S]
      show stamps δ' k < stamps δ' k + δ' k
      linarith [hδ' k]
  -- the two runs, shifted by one position
  let ν₁ : ℕ → Valuation := fun k =>
    if k ≤ m + 1 then ν (k - 1)
    else Valuation.reset (τ m).resets ((ν m).add (δ m))
  let ν₂ : ℕ → Valuation := fun k =>
    if k ≤ m + 1 then ν (k - 1)
    else Valuation.reset (τ' m).resets ((ν m).add (δ m))
  intro hsync
  have hrun : ∀ (τx : ℕ → Transition) (px : ℕ → ℕ) (νx : ℕ → Valuation),
      px 0 = T.init →
      (∀ k ≤ m, τx k ∈ T.trans ∧ (τx k).src = px k ∧ Pred.Sat (e k) (τx k).pred ∧
        ClockCond.Sat ((ν k).add (δ k)) (τx k).guard) →
      (∀ k < m, (τx k).dst = px (k + 1)) →
      (∀ k < m, (τx k).resets = (τ k).resets) →
      (∀ k, k ≤ m + 1 → νx k = ν (k - 1)) →
      νx (m + 2) = Valuation.reset (τx m).resets ((ν m).add (δ m)) →
      IsRun T S 1 (m + 1) (fun k => if k ≤ m + 1 then px (k - 1) else (τx m).dst) νx
        (fun k => τx (k - 1)) := by
    intro τx px νx hpx hk hd hres hν1 hν2
    refine ⟨le_rfl, by omega, le_rfl, by simp [hpx], by rw [hν1 1 (by omega)]; simpa using hν0,
      fun k hk1 hk2 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j ≤ m := by omega
    obtain ⟨h1, h2, h3, h4⟩ := hk j hj
    simp only [Nat.add_sub_cancel]
    have hdt : S.δt (j + 1) = δ j := by
      rw [hδt _ (by omega)]; simp [δ', hj]
    refine ⟨h1, by simp [h2, show j + 1 ≤ m + 1 by omega], ?_, ?_, ?_, ?_⟩
    · rcases lt_or_eq_of_le hj with hj' | rfl
      · simp [hd j hj', show j + 1 + 1 ≤ m + 1 by omega]
      · simp
    · simpa [S] using h3
    · rw [hν1 _ (by omega), hdt]; simpa using h4
    · rw [hdt, hν1 (j + 1) (by omega)]
      rcases lt_or_eq_of_le hj with hj' | rfl
      · rw [hν1 _ (by omega), hres j hj']
        simpa using (hlt j hj').2.2.2
      · simpa using hν2
  have r1 := hrun τ p ν₁ hp0
    (fun k hk => ⟨(hall k hk).1, (hall k hk).2.2.1, (hall k hk).2.2.2.2.2.2.1,
      (hall k hk).2.2.2.2.2.2.2.2.2.1⟩)
    (fun k hk => (hlt k hk).2.1) (fun k hk => rfl) (fun k hk => by simp [ν₁, hk])
    (by simp [ν₁])
  have r2 := hrun τ' p' ν₂ hp'0
    (fun k hk => ⟨(hall k hk).2.1, (hall k hk).2.2.2.1, (hall k hk).2.2.2.2.2.2.2.1,
      (hall k hk).2.2.2.2.2.2.2.2.2.2⟩)
    (fun k hk => (hlt k hk).2.2.1) (fun k hk => ((hlt k hk).1).symm)
    (fun k hk => by simp [ν₂, hk])
    (by simp [ν₂])
  have := hsync S hS 1 (m + 1) _ _ _ _ _ _ r1 r2 (fun k hk1 hk2 => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa using (hall j (by omega)).2.2.2.2.1) (m + 1) (by omega) le_rfl
  exact hm (by simpa using this)

theorem bad_of_not_sync {T : Instance} (hn : ¬ HasSynchronousResets T) : BadPath T := by
  simp only [HasSynchronousResets, not_forall] at hn
  obtain ⟨S, hS, i, j, p, p', ν, ν', τ, τ', h1, h2, hL, k, hik, hkj, hne⟩ := hn
  classical
  have hex : ∃ k, i ≤ k ∧ k ≤ j ∧ (τ k).resets ≠ (τ' k).resets := ⟨k, hik, hkj, hne⟩
  let k0 := Nat.find hex
  obtain ⟨hk0i, hk0j, hk0⟩ := Nat.find_spec hex
  have hmin : ∀ k, i ≤ k → k < k0 → (τ k).resets = (τ' k).resets := by
    intro k hk1 hk2
    by_contra hc
    exact Nat.find_min hex hk2 ⟨hk1, by omega, hc⟩
  obtain ⟨hi1, -, hjn, hp0, hν0, hr⟩ := h1
  obtain ⟨-, -, -, hp'0, hν'0, hr'⟩ := h2
  -- the two valuations agree up to `k0`
  have hνeq : ∀ n, i + n ≤ k0 → ν (i + n) = ν' (i + n) := by
    intro n
    induction n with
    | zero => intro _; simp [hν0, hν'0]
    | succ n ih =>
      intro hn
      have e1 := (hr (i + n) (by omega) (by omega)).2.2.2.2.2
      have e2 := (hr' (i + n) (by omega) (by omega)).2.2.2.2.2
      rw [← add_assoc, e1, e2, ih (by omega), hmin (i + n) (by omega) (by omega)]
  refine ⟨k0 - i, fun n => p (i + n), fun n => p' (i + n), fun n => ν (i + n),
    fun n => τ (i + n), fun n => τ' (i + n), fun n => S.e (i + n),
    fun n => if n = 0 then 1 else S.δt (i + n), by simp [hp0], by simp [hp'0], by simp [hν0],
    fun n hn => ?_, fun n hn => ?_, ?_⟩
  rotate_left 2
  · show (τ (i + (k0 - i))).resets ≠ (τ' (i + (k0 - i))).resets
    rwa [show i + (k0 - i) = k0 by omega]
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hr (i + n) (by omega) (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr' (i + n) (by omega) (by omega)
    have hdpos : 0 < (if n = 0 then (1 : ℚ) else S.δt (i + n)) := by
      split_ifs with hn0
      · norm_num
      · simp only [TimedStream.δt, show i + n ≠ 1 by omega, if_false]
        have := hS.2 (i + n - 1) (by omega) (by omega)
        rw [show i + n - 1 + 1 = i + n by omega] at this
        linarith
    have hguard : ∀ γ, ClockCond.Sat ((ν (i + n)).add (S.δt (i + n))) γ →
        ClockCond.Sat ((ν (i + n)).add (if n = 0 then 1 else S.δt (i + n))) γ := by
      intro γ hγ
      split_ifs with hn0
      · subst hn0; simpa [hν0] using hγ
      · exact hγ
    refine ⟨a1, b1, a2, b2, hL _ (by omega) (by omega), (hS.1 _ (by omega) (by omega)).1, a4, b4,
      hdpos, hguard _ a5, hguard _ ?_⟩
    rw [hνeq n (by omega)]; exact b5
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hr (i + n) (by omega) (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr' (i + n) (by omega) (by omega)
    refine ⟨hmin _ (by omega) (by omega), by rw [a3]; rfl, by rw [b3]; rfl, ?_⟩
    show ν (i + (n + 1)) = Valuation.reset (τ (i + n)).resets
      ((ν (i + n)).add (if n = 0 then 1 else S.δt (i + n)))
    rw [← add_assoc, a6]
    split_ifs with hn0
    · subst hn0; simp [hν0]
    · rfl

theorem not_sync_iff (T : Instance) : ¬ HasSynchronousResets T ↔ BadPath T :=
  ⟨bad_of_not_sync, not_sync_of_bad⟩

end Proof
