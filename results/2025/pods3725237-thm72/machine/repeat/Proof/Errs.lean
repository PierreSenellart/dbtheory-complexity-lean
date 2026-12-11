import Proof.NoStruct

/-!
# Read errors and header errors in well-formed words
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- The left neighbour of cell `v` at time `t` (none at the left end). -/
def Lof (E : Enc k Q) (t v : ℕ) : Option (Content k) :=
  if v = 0 then none else some (E.cont t (v - 1))

/-- The right neighbour of cell `v` at time `t` (none at the right end). -/
def Rof (N : ℕ) (E : Enc k Q) (t v : ℕ) : Option (Content k) :=
  if v + 1 = S N then none else some (E.cont t (v + 1))

/-- Consistency of the symbols read declared in the headers. -/
def LC1 (N : ℕ) (E : Enc k Q) : Prop :=
  ∀ t ≤ E.T, ∀ v < S N, ∀ i, (E.cont t v i).2 = true → (E.hdr t).reads i = (E.cont t v i).1

/-- Consistency of consecutive headers. -/
def LC2 (M : MultiTapeTM k Bool Q) (x : List Bool) (E : Enc k Q) : Prop :=
  ∀ t < E.T, ((E.hdr (t + 1)).state, (E.hdr (t + 1)).ip, (E.hdr (t + 1)).out) =
    hstep M x (E.hdr t)

/-- Consistency of consecutive cell contents. -/
def LC3 (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ) (E : Enc k Q) : Prop :=
  ∀ t < E.T, ∀ v < S N,
    E.cont (t + 1) v = upd M x (E.hdr t) (Lof E t v) (E.cont t v) (Rof N E t v)

theorem hpos_lt_wfLen_iff (E : Enc k Q) (t : ℕ) : hpos N t < wfLen N E ↔ t ≤ E.T := by
  unfold hpos wfLen
  constructor
  · intro h
    by_contra hc
    have : (E.T + 1 + 1) * ℓ N ≤ (t + 1) * ℓ N := Nat.mul_le_mul_right _ (by omega)
    have : (E.T + 1 + 1) * ℓ N = (E.T + 1) * ℓ N + ℓ N := by ring
    have := ℓ_pos N
    omega
  · intro h
    have : (t + 1) * ℓ N ≤ (E.T + 1) * ℓ N := Nat.mul_le_mul_right _ (by omega)
    omega

theorem mem_allHdrs {n : ℕ} {h : Hdr k Q} : h ∈ allHdrs k Q n ↔ h.ip < n + 2 := by
  simp only [allHdrs, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨ip, hip, c, -, rfl⟩
    exact hip
  · intro hh
    refine ⟨h.ip, hh, h.core, by simp [allCores], ?_⟩
    rfl

section Read

variable (E : Enc k Q)

local notation "f" => wfSym N E

theorem readErr_iff (i : Fin k) (σ : Option Bool) :
    (∃ p q, q ≤ wfLen N E ∧ MatchSteps f p pFalse (fRead i σ) q) ↔
      ∃ t ≤ E.T, ∃ v < S N, (E.cont t v i).2 = true ∧ (E.cont t v i).1 = σ ∧
        (E.hdr t).reads i ≠ σ := by
  constructor
  · rintro ⟨p, q, hq, hm⟩
    simp only [fRead, matchSteps_cons_pFalse, MatchSteps, pFalse] at hm
    obtain ⟨⟨c, hc, hc1, hc2⟩, j, hj, hin, ⟨h, hh, hh'⟩, hjq, -⟩ := hm
    obtain ⟨t, v, hv, rfl, rfl⟩ := (wfSym_eq_content E p c).mp hc
    have hjt : j = hpos N t := first_header E (t := t) (p := cpos N t v + 1)
      (by have := start_le_cpos (N := N) t v; omega) (by have := cpos_lt_hpos (N := N) (t := t) hv; omega)
      hj hin (by rw [hh]; trivial)
    subst hjt
    obtain ⟨t', ht', rfl⟩ := (wfSym_eq_header E _ h).mp hh
    have := hpos_inj N ht'
    subst this
    refine ⟨t, (hpos_lt_wfLen_iff (N := N) E t).mp (by omega), v, hv, hc1, hc2, hh'⟩
  · rintro ⟨t, ht, v, hv, h1, h2, h3⟩
    refine ⟨cpos N t v, hpos N t + 1, by have := (hpos_lt_wfLen_iff (N := N) E t).mpr ht; omega, ?_⟩
    simp only [fRead, matchSteps_cons_pFalse, MatchSteps, pFalse]
    refine ⟨⟨E.cont t v, wfSym_cpos N E t v hv, h1, h2⟩, hpos N t,
      by have := cpos_lt_hpos (N := N) (t := t) hv; omega, fun i hi1 hi2 => ?_,
      ⟨E.hdr t, wfSym_hpos N E t, h3⟩, le_rfl, fun _ _ _ => by omega⟩
    exact isInner_of_mem_config E (t := t) (by have := start_le_cpos (N := N) t v; omega) hi2

end Read

section Hdr

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (E : Enc k Q)

local notation "f" => wfSym N E

theorem hdrErr_iff :
    (∃ h ∈ allHdrs k Q x.length, ∃ p q, q ≤ wfLen N E ∧ MatchSteps f p pFalse (fHdr M x h) q) ↔
      ∃ t < E.T, (E.hdr t).ip < x.length + 2 ∧
        ((E.hdr (t + 1)).state, (E.hdr (t + 1)).ip, (E.hdr (t + 1)).out) ≠ hstep M x (E.hdr t) := by
  constructor
  · rintro ⟨h, hvalid, p, q, hq, hm⟩
    simp only [fHdr, matchSteps_cons_pFalse, MatchSteps, pFalse] at hm
    obtain ⟨hp, j, hj, hin, ⟨h', hh, hh'⟩, hjq, -⟩ := hm
    obtain ⟨t, rfl, rfl⟩ := (wfSym_eq_header E p h).mp hp
    have hjt : j = hpos N (t + 1) := first_header E (t := t + 1) (p := hpos N t + 1)
      (by rw [hpos_succ]; exact start_le_cpos _ _)
      (by rw [hpos_succ]; exact (cpos_lt_hpos (S_pos N)).le) hj hin (by rw [hh]; trivial)
    subst hjt
    obtain ⟨t', ht', rfl⟩ := (wfSym_eq_header E _ h').mp hh
    have := hpos_inj N ht'
    subst this
    refine ⟨t, ?_, (mem_allHdrs.mp hvalid), hh'⟩
    have := (hpos_lt_wfLen_iff (N := N) E (t + 1)).mp (by omega)
    omega
  · rintro ⟨t, ht, hvalid, hne⟩
    refine ⟨E.hdr t, mem_allHdrs.mpr hvalid, hpos N t, hpos N (t + 1) + 1,
      by have := (hpos_lt_wfLen_iff (N := N) E (t + 1)).mpr ht; omega, ?_⟩
    simp only [fHdr, matchSteps_cons_pFalse, MatchSteps, pFalse]
    refine ⟨wfSym_hpos N E t, hpos N (t + 1),
      by have := hpos_lt_of_lt (N := N) (show t < t + 1 by omega); omega, fun i hi1 hi2 => ?_,
      ⟨E.hdr (t + 1), wfSym_hpos N E (t + 1), hne⟩, le_rfl, fun _ _ _ => by omega⟩
    refine isInner_of_mem_config E (t := t + 1) ?_ hi2
    have := hpos_succ (N := N) t
    have := start_le_cpos (N := N) (t + 1) 0
    omega

end Hdr

end PartB
