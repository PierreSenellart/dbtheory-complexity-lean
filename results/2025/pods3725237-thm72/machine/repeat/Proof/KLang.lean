import Proof.RunEnc

/-!
# The automaton `K`: initial configuration and acceptance
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- Letters allowed in the initial configuration, besides its head cell. -/
def pX : Pred k Q := fun s => IsBit s ∨ s = .content blank0

/-- Letters allowed after the initial configuration. -/
def pY : Pred k Q := fun s => IsBit s ∨ IsContent s ∨ IsHeader s

theorem matchK_iff (M : MultiTapeTM k Bool Q) (hN : 0 < N) (f : ℕ → Ltr k Q) (q : ℕ) :
    MatchSteps f 0 pFalse (kSteps M N) q ↔
      f 0 = .start ∧ ∃ j₁ j₂ j₃, 1 ≤ j₁ ∧ (∀ i, 1 ≤ i → i < j₁ → pX (f i)) ∧
        f j₁ = .content blank1 ∧ (∀ o < N - 1, f (j₁ + 1 + o) = .bit false) ∧
        f (j₁ + N) = .bit true ∧ j₁ + N + 1 ≤ j₂ ∧ (∀ i, j₁ + N + 1 ≤ i → i < j₂ → pX (f i)) ∧
        f j₂ = .header (h0 M) ∧ j₂ + 1 ≤ j₃ ∧ (∀ i, j₂ + 1 ≤ i → i < j₃ → pY (f i)) ∧
        IsAcc (f j₃) ∧ q = j₃ + 1 := by
  unfold kSteps
  simp only [List.cons_append, List.nil_append, List.append_assoc, matchSteps_cons_pFalse]
  simp only [MatchSteps, matchSteps_fixedS_append, matchSteps_cons_pFalse, matchF_replicate,
    List.length_replicate, pFalse]
  have e : ∀ j₁, j₁ + 1 + (N - 1) = j₁ + N := fun _ => by omega
  simp only [e, Nat.zero_add]
  constructor
  · rintro ⟨h0', j₁, hj₁, hX₁, hb1, hzeros, j', hj', hF, hone, j₂, hj₂, hX₂, hh0, j₃, hj₃, hY,
      hacc, hq, hnil⟩
    have : j' = j₁ + N := by
      by_contra hc
      exact hF (j₁ + N) le_rfl (by omega)
    subst this
    refine ⟨h0', j₁, j₂, j₃, hj₁, hX₁, hb1, hzeros, hone, hj₂, hX₂, hh0, hj₃, hY, hacc, ?_⟩
    by_contra hc
    exact hnil (j₃ + 1) le_rfl (by omega)
  · rintro ⟨h0', j₁, j₂, j₃, hj₁, hX₁, hb1, hzeros, hone, hj₂, hX₂, hh0, hj₃, hY, hacc, rfl⟩
    exact ⟨h0', j₁, hj₁, hX₁, hb1, hzeros, j₁ + N, le_rfl, fun i h1 h2 => by omega, hone, j₂, hj₂,
      hX₂, hh0, j₃, hj₃, hY, hacc, le_rfl, fun i h1 h2 => by omega⟩

theorem testBit_Z {o : ℕ} : (Z N).testBit o = decide (o = N - 1) := by
  unfold Z; rw [testBit_two_pow]

theorem Z_lt_S (hN : 0 < N) : Z N < S N := by
  rw [S_eq_two_Z hN]; unfold Z; have := Nat.two_pow_pos (N - 1); omega

/-- Letters of configuration `0` before the header are those of `pX`, except at cell `Z`. -/
theorem pX_config0 (E : Enc k Q) (hc0 : ∀ v < S N, E.cont 0 v = if v = Z N then blank1 else blank0)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i < hpos N 0) (hne : i ≠ cpos N 0 (Z N)) : pX (wfSym N E i) := by
  rcases isInner_of_mem_config E (t := 0) (by simpa using h1) h2 with hb | hc
  · exact Or.inl hb
  · obtain ⟨t, v, hv, rfl⟩ := (isContent_wfSym E i).mp hc
    have ht : t = 0 := by
      by_contra ht
      have := hpos_le_start (N := N) (show 0 < t by omega)
      have := start_le_cpos (N := N) t v
      omega
    subst ht
    right
    rw [wfSym_cpos N E 0 v hv, hc0 v hv, if_neg (fun h => hne (by rw [h]))]

/-- **`K` accepts the encoding of an accepting computation.** -/
theorem matchK_wf (M : MultiTapeTM k Bool Q) (hN : 0 < N) (E : Enc k Q)
    (hc0 : ∀ v < S N, E.cont 0 v = if v = Z N then blank1 else blank0) (hh0 : E.hdr 0 = h0 M)
    (hacc : (E.hdr E.T).state = none ∧ (E.hdr E.T).out = .one true) :
    MatchSteps (wfSym N E) 0 pFalse (kSteps M N) (wfLen N E) := by
  have hZ := Z_lt_S hN
  have hT : 0 < E.T := by
    by_contra h
    have : E.T = 0 := by omega
    rw [this, hh0] at hacc
    simp [h0] at hacc
  rw [matchK_iff M hN]
  refine ⟨wfSym_zero N E, cpos N 0 (Z N), hpos N 0, hpos N E.T, by unfold cpos; omega,
    fun i h1 h2 => pX_config0 E hc0 h1 (lt_trans h2 (cpos_lt_hpos hZ)) (by omega), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wfSym_cpos N E 0 _ hZ, hc0 _ hZ, if_pos rfl]
  · intro o ho
    rw [wfSym_bpos N E 0 _ o hZ (by omega), testBit_Z]
    simp; omega
  · rw [show cpos N 0 (Z N) + N = cpos N 0 (Z N) + 1 + (N - 1) by omega,
      wfSym_bpos N E 0 _ _ hZ (by omega), testBit_Z]
    simp
  · exact cpos_succ_le N 0 _ hZ
  · intro i h1 h2
    exact pX_config0 E hc0 (by omega) h2 (by omega)
  · rw [wfSym_hpos, hh0]
  · exact (hpos_lt_of_lt hT)
  · intro i h1 h2
    have hne : wfSym N E i ≠ .start := fun h => by
      rw [wfSym_eq_start] at h
      omega
    revert hne
    cases wfSym N E i <;> simp [pY, IsBit, IsContent, IsHeader]
  · rw [wfSym_hpos]
    exact ⟨E.hdr E.T, rfl, hacc.1, hacc.2⟩
  · unfold hpos wfLen; ring

end PartB
