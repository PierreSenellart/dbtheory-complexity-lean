import Proof.Parse

/-!
# Parsing, continued: whole configurations and the whole word
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

variable {M : MultiTapeTM k Bool Q} {x : List Bool} {w : List (Ltr k Q)}

local notation "g" => at' w

/-- A configuration starting after a delimiter. -/
theorem ParseHyp.config (H : ParseHyp M x N w) {d : ℕ} (hd : IsDelim (g d))
    (hdn : d + 1 < w.length) :
    (∀ v < S N, IsContent (g (d + 1 + v * (N + 1))) ∧ d + 1 + v * (N + 1) < w.length ∧
      ∀ o < N, g (d + 1 + v * (N + 1) + 1 + o) = .bit (v.testBit o)) ∧
    IsHeader (g (d + 1 + S N * (N + 1))) ∧ d + 1 + S N * (N + 1) < w.length := by
  have main : ∀ v < S N, IsContent (g (d + 1 + v * (N + 1))) ∧ d + 1 + v * (N + 1) < w.length ∧
      ∀ o < N, g (d + 1 + v * (N + 1) + 1 + o) = .bit (v.testBit o) := by
    intro v
    induction v with
    | zero =>
      intro _
      obtain ⟨hc, hb⟩ := H.first_block hd hdn
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ⟨hc, hdn, hb⟩
    | succ v ih =>
      intro hv
      obtain ⟨hc, hlt, hb⟩ := ih (by omega)
      obtain ⟨hc', hlt', hb'⟩ := H.next_block hv hc hlt hb
      have e : d + 1 + (v + 1) * (N + 1) = d + 1 + v * (N + 1) + N + 1 := by ring
      rw [e]
      exact ⟨hc', hlt', hb'⟩
  refine ⟨main, ?_⟩
  have hS := S_pos N
  obtain ⟨hc, hlt, hb⟩ := main (S N - 1) (by omega)
  obtain ⟨-, hlt', hnext⟩ := H.block hc hlt
  have e : d + 1 + (S N - 1) * (N + 1) + N + 1 = d + 1 + S N * (N + 1) := by
    have : (S N - 1) * (N + 1) + (N + 1) = S N * (N + 1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  rw [e] at hlt' hnext
  refine ⟨?_, hlt'⟩
  rcases hnext with h | h
  · exfalso
    apply H.noFixed (fOv_mem M x) (p := d + 1 + (S N - 1) * (N + 1)) (by simp; omega)
    simp only [matchF_append, matchF_singleton, matchF_replicate, List.length_append,
      List.length_singleton, List.length_replicate]
    refine ⟨⟨hc, fun o ho => ?_⟩, ?_⟩
    · rw [hb o ho]
      unfold S
      rw [testBit_two_pow_sub_one_lt ho]
    · rwa [show d + 1 + (S N - 1) * (N + 1) + (1 + N) = d + 1 + S N * (N + 1) by omega]
  · exact h

theorem ParseHyp.delims (H : ParseHyp M x N w) :
    ∀ t, t * ℓ N ≤ w.length - 1 → IsDelim (g (t * ℓ N)) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.zero_mul, H.K'.1]
    left; trivial
  | succ t ih =>
    intro ht
    have hℓ := ℓ_pos N
    have h1 : t * ℓ N + 1 < w.length := by
      have : (t + 1) * ℓ N = t * ℓ N + ℓ N := by ring
      have := H.len
      omega
    have e1 : (t + 1) * ℓ N = t * ℓ N + ℓ N := by ring
    obtain ⟨-, hh, -⟩ := H.config (ih (by omega)) h1
    rw [show (t + 1) * ℓ N = t * ℓ N + 1 + S N * (N + 1) by unfold ℓ; ring]
    exact Or.inr hh

theorem ParseHyp.next_delim (H : ParseHyp M x N w) {t : ℕ} (ht : t * ℓ N < w.length - 1) :
    (t + 1) * ℓ N ≤ w.length - 1 := by
  obtain ⟨-, -, hlt⟩ := H.config (H.delims t ht.le) (by omega)
  rw [show (t + 1) * ℓ N = t * ℓ N + 1 + S N * (N + 1) by unfold ℓ; ring]
  omega

theorem ParseHyp.exists_T (H : ParseHyp M x N w) : ∃ T, w.length = 1 + (T + 1) * ℓ N := by
  have hℓ := ℓ_pos N
  have hlen := H.len
  set t₀ := (w.length - 1) / ℓ N
  have h1 : t₀ * ℓ N ≤ w.length - 1 := Nat.div_mul_le_self _ _
  have h2 : t₀ * ℓ N = w.length - 1 := by
    by_contra hc
    have := H.next_delim (t := t₀) (by omega)
    have : t₀ + 1 ≤ (w.length - 1) / ℓ N := (Nat.le_div_iff_mul_le hℓ).mpr this
    omega
  have ht₀ : 0 < t₀ := by
    rcases Nat.eq_zero_or_pos t₀ with h | h
    · rw [h] at h2; omega
    · exact h
  exact ⟨t₀ - 1, by rw [show t₀ - 1 + 1 = t₀ by omega]; omega⟩

/-- The encoded sequence read off a parsed word. -/
noncomputable def parsedEnc (M : MultiTapeTM k Bool Q) (N : ℕ) (w : List (Ltr k Q)) (T : ℕ) :
    Enc k Q :=
  ⟨T, fun t v => contentOf (at' w (cpos N t v)), fun t => hdrOf (h0 M) (at' w (hpos N t))⟩

theorem ParseHyp.eq_wfWord (H : ParseHyp M x N w) {T : ℕ} (hT : w.length = 1 + (T + 1) * ℓ N) :
    w = wfWord N (parsedEnc M N w T) := by
  set E := parsedEnc M N w T
  have hℓ := ℓ_pos N
  -- configurations `t ≤ T` are well formed
  have hcfg : ∀ t ≤ T, t * ℓ N < w.length - 1 := by
    intro t ht
    have : t * ℓ N ≤ T * ℓ N := Nat.mul_le_mul_right _ ht
    have : (T + 1) * ℓ N = T * ℓ N + ℓ N := by ring
    omega
  have hcfg' := fun t ht => H.config (H.delims t (hcfg t ht).le) (by have := hcfg t ht; omega)
  have tle : ∀ t r, t * ℓ N + 1 + r < w.length → t ≤ T := by
    intro t r h
    by_contra hc
    have : (T + 1) * ℓ N ≤ t * ℓ N := Nat.mul_le_mul_right _ (by omega)
    omega
  apply List.ext_getElem
  · rw [length_wfWord, hT]; rfl
  · intro i h1 h2
    rw [getElem_wfWord, ← at'_eq h1]
    rcases pos_cases N i with rfl | ⟨t, rfl⟩ | ⟨t, v, hv, rfl⟩ | ⟨t, v, o, hv, ho, rfl⟩
    · rw [wfSym_zero, H.K'.1]
    · have ht : t ≤ T := tle t (S N * (N + 1)) (by rw [hpos_eq] at h1; omega)
      obtain ⟨-, hh, -⟩ := hcfg' t ht
      rw [show t * ℓ N + 1 + S N * (N + 1) = hpos N t by rw [hpos_eq]] at hh
      rw [wfSym_hpos]
      exact header_hdrOf _ hh
    · have ht : t ≤ T := tle t (v * (N + 1)) (by unfold cpos at h1; omega)
      obtain ⟨hc, -, -⟩ := (hcfg' t ht).1 v hv
      rw [show t * ℓ N + 1 + v * (N + 1) = cpos N t v from rfl] at hc
      rw [wfSym_cpos N E t v hv]
      exact content_contentOf hc
    · have ht : t ≤ T := tle t (v * (N + 1) + 1 + o) (by unfold cpos at h1; omega)
      obtain ⟨-, -, hb⟩ := (hcfg' t ht).1 v hv
      rw [wfSym_bpos N E t v o hv ho]
      exact hb o ho

/-- **Parsing.** -/
theorem ParseHyp.parse (H : ParseHyp M x N w) :
    ∃ E : Enc k Q, w = wfWord N E ∧
      (∀ v < S N, E.cont 0 v = if v = Z N then blank1 else blank0) ∧ E.hdr 0 = h0 M ∧
      (E.hdr E.T).state = none ∧ (E.hdr E.T).out = .one true := by
  obtain ⟨T, hT⟩ := H.exists_T
  have hw := H.eq_wfWord hT
  set E := parsedEnc M N w T
  have hN := H.pos
  have hZ := Z_lt_S hN
  have hg : ∀ i < w.length, g i = wfSym N E i := by
    intro i hi
    rw [at'_eq hi]
    conv_lhs => rw [show w[i] = (wfWord N E)[i]'(by rw [← hw]; exact hi) by congr 1]
    rw [getElem_wfWord]
  obtain ⟨-, j₁, j₂, j₃, hj₁, hX₁, hb1, hz, hone, hj₂, hX₂, hh0, hj₃, hY, hacc, hlen⟩ := H.K'
  -- the header of time `0` is at `j₂`
  have hj₂0 : j₂ = hpos N 0 ∧ E.hdr 0 = h0 M := by
    rw [hg _ (by omega)] at hh0
    obtain ⟨t₂, rfl, he⟩ := (wfSym_eq_header E _ _).mp hh0
    have : hpos N t₂ = hpos N 0 := by
      refine first_header E (t := 0) (p := 1) (by simp) (by unfold hpos; have := ℓ_pos N; simp; omega)
        (by omega) (fun i hi1 hi2 => ?_) (by rw [wfSym_hpos]; trivial)
      rw [← hg i (by omega)]
      by_cases a1 : i < j₁
      · rcases hX₁ i hi1 a1 with h | h
        · exact Or.inl h
        · rw [h]; exact Or.inr trivial
      by_cases a2 : i = j₁
      · rw [a2, hb1]; exact Or.inr trivial
      by_cases a3 : i < j₁ + N
      · have := hz (i - j₁ - 1) (by omega)
        rw [show j₁ + 1 + (i - j₁ - 1) = i by omega] at this
        rw [this]; exact Or.inl trivial
      by_cases a4 : i = j₁ + N
      · rw [a4, hone]; exact Or.inl trivial
      · rcases hX₂ i (by omega) hi2 with h | h
        · exact Or.inl h
        · rw [h]; exact Or.inr trivial
    have := hpos_inj N this
    subst this
    exact ⟨rfl, he.symm⟩
  obtain ⟨hj₂e, hh⟩ := hj₂0
  refine ⟨E, hw, ?_, hh, ?_⟩
  · -- the initial contents
    have hb1' := hb1
    rw [hg _ (by omega)] at hb1'
    obtain ⟨t₁, vz, hvz, hj₁e, hblank⟩ := (wfSym_eq_content E _ _).mp hb1'
    have ht₁ : t₁ = 0 := by
      by_contra h
      have := hpos_le_start (N := N) (show 0 < t₁ by omega)
      have := start_le_cpos (N := N) t₁ vz
      omega
    subst ht₁
    have hvzZ : vz = Z N := by
      apply eq_of_testBit_lt (N := N) hvz hZ
      intro o ho
      rw [testBit_Z]
      by_cases hoN : o = N - 1
      · subst hoN
        have := hone
        rw [hg _ (by omega), show j₁ + N = cpos N 0 vz + 1 + (N - 1) by omega,
          wfSym_bpos N E 0 vz _ hvz ho] at this
        simp only [Ltr.bit.injEq] at this
        rw [this]; simp
      · have := hz o (by omega)
        rw [hg _ (by omega), hj₁e, wfSym_bpos N E 0 vz _ hvz ho] at this
        simp only [Ltr.bit.injEq] at this
        rw [this]; simp [hoN]
    subst hvzZ
    intro v hv
    split_ifs with hvZ
    · subst hvZ; exact hblank.symm
    · have hne : cpos N 0 v ≠ j₁ := by
        intro he
        exact hvZ (cpos_inj N hv hvz (he.trans hj₁e)).2
      have hcv : g (cpos N 0 v) = .content (E.cont 0 v) := by
        rw [hg _ (by have := cpos_lt_hpos (N := N) (t := 0) hv; omega), wfSym_cpos N E 0 v hv]
      have hX : pX (g (cpos N 0 v)) := by
        by_cases hlt : cpos N 0 v < j₁
        · exact hX₁ _ (by unfold cpos; omega) hlt
        · have hgt : Z N < v := by
            by_contra hc
            have : v < Z N := by omega
            have : cpos N 0 v < cpos N 0 (Z N) := by
              unfold cpos
              have := Nat.mul_lt_mul_of_pos_right this (show 0 < N + 1 by omega)
              omega
            omega
          have : cpos N 0 (Z N) + N + 1 ≤ cpos N 0 v := by
            rw [cpos_add_succ]; unfold cpos
            have := Nat.mul_le_mul_right (N + 1) (show Z N + 1 ≤ v by omega)
            omega
          exact hX₂ _ (by omega) (by rw [hj₂e]; exact cpos_lt_hpos hv)
      rw [hcv] at hX
      rcases hX with h | h
      · exact h.elim
      · exact Ltr.content.inj h
  · -- acceptance
    rw [hg _ (by omega)] at hacc
    have e : (T + 1) * ℓ N = T * ℓ N + 1 + S N * (N + 1) := by unfold ℓ; ring
    have hj₃' : j₃ = hpos N T := by rw [hpos_eq]; omega
    rw [hj₃', wfSym_hpos] at hacc
    obtain ⟨h, he, hs, ho⟩ := hacc
    cases he
    exact ⟨hs, ho⟩

end PartB
