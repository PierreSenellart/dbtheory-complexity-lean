import Problem

/-!
# Generic facts about runs and synchronous resets
-/

namespace Hard

open Problem

@[simp] theorem Valuation.empty_add (t : ℚ) : Valuation.empty.add t = Valuation.empty := by
  funext z; simp [Valuation.add, Valuation.empty]

@[simp] theorem Valuation.add_apply (ν : Valuation) (t : ℚ) (z : ℕ) :
    ν.add t z = (ν z).map (· + t) := rfl

@[simp] theorem Valuation.reset_apply (Z : Finset ℕ) (ν : Valuation) (z : ℕ) :
    Valuation.reset Z ν z = if z ∈ Z then some 0 else ν z := rfl

@[simp] theorem Valuation.empty_apply (z : ℕ) : Valuation.empty z = none := rfl

/-- `q` is reached by some run (over some valid stream). -/
def Reaches (T : Instance) (q : ℕ) : Prop :=
  ∃ (S : TimedStream) (i j : ℕ) (p : ℕ → ℕ) (ν : ℕ → Valuation) (τ : ℕ → Transition),
    S.Valid ∧ IsRun T S i j p ν τ ∧ p (j + 1) = q

/-- A canonical valid event. -/
def ev0 : Event := ⟨0, fun _ => none⟩

theorem ev0_valid : ev0.Valid := by
  simp [Event.Valid, ev0]

/-- If two transitions with the same labels, true guards and predicates, and different resets
loop at `q`, then reaching `q` breaks synchronous resets. -/
theorem not_sync_of_reaches {T : Instance} {q : ℕ} {τA τB : Transition}
    (hA : τA ∈ T.trans) (hB : τB ∈ T.trans) (hAs : τA.src = q) (hBs : τB.src = q)
    (hAd : τA.dst = q) (hBd : τB.dst = q) (hAp : τA.pred = .top) (hBp : τB.pred = .top)
    (hAg : τA.guard = .top) (hBg : τB.guard = .top) (hL : τA.labels = τB.labels)
    (hR : τA.resets ≠ τB.resets) (hreach : Reaches T q) : ¬ HasSynchronousResets T := by
  obtain ⟨S, i, j, p, ν, τ, hS, ⟨hi, hij, hjn, hp0, hν0, hrun⟩, hq⟩ := hreach
  intro hsync
  let S' : TimedStream := ⟨j + 1, fun k => if k = j + 1 then ev0 else S.e k,
    fun k => if k = j + 1 then S.t j + 1 else S.t k⟩
  have hS' : S'.Valid := by
    obtain ⟨h1, h2⟩ := hS
    refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
    · simp only [S'] at hk2
      by_cases hk : k = j + 1
      · subst hk
        simp only [S', ite_true]
        exact ⟨ev0_valid, by linarith [(h1 j (by omega) hjn).2]⟩
      · simp only [S', hk, ite_false]
        exact h1 k hk1 (by omega)
    · simp only [S'] at hk2
      simp only [S', show k ≠ j + 1 by omega, ite_false]
      by_cases hk : k + 1 = j + 1
      · simp only [hk, ite_true]
        have : k = j := by omega
        subst this; linarith
      · simp only [hk, ite_false]
        exact h2 k hk1 (by omega)
  have hδ : ∀ k, k ≤ j → S'.δt k = S.δt k := by
    intro k hk
    simp only [TimedStream.δt, S']
    split_ifs <;> first | rfl | omega
  let τ₁ : ℕ → Transition := fun k => if k = j + 1 then τA else τ k
  let τ₂ : ℕ → Transition := fun k => if k = j + 1 then τB else τ k
  let p' : ℕ → ℕ := fun k => if k = j + 2 then q else p k
  let ν₁ : ℕ → Valuation := fun k =>
    if k = j + 2 then Valuation.reset τA.resets ((ν (j + 1)).add (S'.δt (j + 1))) else ν k
  let ν₂ : ℕ → Valuation := fun k =>
    if k = j + 2 then Valuation.reset τB.resets ((ν (j + 1)).add (S'.δt (j + 1))) else ν k
  have run (τ' : ℕ → Transition) (ν' : ℕ → Valuation) (τX : Transition)
      (hX : τX ∈ T.trans) (hXs : τX.src = q) (hXd : τX.dst = q) (hXp : τX.pred = .top)
      (hXg : τX.guard = .top)
      (hτ' : τ' = fun k => if k = j + 1 then τX else τ k)
      (hν' : ν' = fun k => if k = j + 2 then
        Valuation.reset τX.resets ((ν (j + 1)).add (S'.δt (j + 1))) else ν k) :
      IsRun T S' i (j + 1) p' ν' τ' := by
    subst hτ' hν'
    refine ⟨hi, by omega, le_rfl, ?_, ?_, ?_⟩
    · simp only [p', show i ≠ j + 2 by omega, ite_false]; exact hp0
    · simp only [show i ≠ j + 2 by omega, ite_false]; exact hν0
    · intro k hk1 hk2
      by_cases hk : k = j + 1
      · subst hk
        simp only [ite_true, p', show j + 1 ≠ j + 2 by omega, ite_false, hq]
        refine ⟨hX, hXs, hXd, by rw [hXp]; trivial, ?_, trivial⟩
        rw [hXg]; exact ⟨by simp [ClockCond.clocks], trivial⟩
      · have hkj : k ≤ j := by omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrun k hk1 hkj
        simp only [hk, ite_false, p', show k ≠ j + 2 by omega, show k + 1 ≠ j + 2 by omega,
          hδ k hkj]
        refine ⟨h1, h2, h3, ?_, h5, h6⟩
        simp only [S', show k ≠ j + 1 by omega, ite_false]; exact h4
  have r1 := run τ₁ ν₁ τA hA hAs hAd hAp hAg rfl rfl
  have r2 := run τ₂ ν₂ τB hB hBs hBd hBp hBg rfl rfl
  have hlab : ∀ k, i ≤ k → k ≤ j + 1 → (τ₁ k).labels = (τ₂ k).labels := by
    intro k _ _
    simp only [τ₁, τ₂]
    split_ifs
    · exact hL
    · rfl
  have := hsync S' hS' i (j + 1) p' p' ν₁ ν₂ τ₁ τ₂ r1 r2 hlab (j + 1) (by omega) le_rfl
  simp only [τ₁, τ₂, ite_true] at this
  exact hR this

/-- If any two transitions with equal labels and different resets start at `q`, and `q` is not
the initial state, then failing synchronous resets means reaching `q`. -/
theorem reaches_of_not_sync {T : Instance} {q : ℕ} (hinit : T.init ≠ q)
    (huniq : ∀ τ ∈ T.trans, ∀ τ' ∈ T.trans, τ.labels = τ'.labels → τ.resets ≠ τ'.resets →
      τ.src = q)
    (h : ¬ HasSynchronousResets T) : Reaches T q := by
  simp only [HasSynchronousResets, not_forall] at h
  obtain ⟨S, hS, i, j, p, p', ν, ν', τ, τ', hr, hr', hlab, k, hik, hkj, hres⟩ := h
  obtain ⟨hi, hij, hjn, hp0, hν0, hrun⟩ := hr
  obtain ⟨_, _, _, _, _, hrun'⟩ := hr'
  obtain ⟨h1, h2, -⟩ := hrun k hik hkj
  obtain ⟨h1', -⟩ := hrun' k hik hkj
  have hsrc := huniq _ h1 _ h1' (hlab k hik hkj) hres
  rw [h2] at hsrc
  have hki : k ≠ i := by
    rintro rfl; exact hinit (hp0 ▸ hsrc)
  refine ⟨S, i, k - 1, p, ν, τ, hS, ⟨hi, by omega, by omega, hp0, hν0, fun l hl1 hl2 =>
    hrun l hl1 (by omega)⟩, ?_⟩
  rw [show k - 1 + 1 = k by omega]; exact hsrc

end Hard
