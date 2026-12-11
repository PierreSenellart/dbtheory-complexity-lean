import Proof.Errs

/-!
# Cell-update errors in well-formed words

A factor lies in every `G j` (`j < N`) exactly when it goes from cell `v` at time `t` (with its
left neighbour) to cell `v` at time `t + 1`, and the latter is not the update of the former.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- Start of the factor for cell `v` at time `t`: its left neighbour, or the delimiter. -/
def gp (N t v : ℕ) : ℕ := if v = 0 then t * ℓ N else cpos N t (v - 1)

/-- End of the factor for cell `v'` at time `t + 1`. -/
def gq (N t v' : ℕ) : ℕ := cpos N (t + 1) v' + N + 1

def leftPs (N : ℕ) (L : Option (Content k)) : List (Pred k Q) :=
  match L with
  | some cl => [fun (s : Ltr k Q) => s = .content cl] ++ List.replicate N IsBit
  | none => [IsDelim]

def bitPs (N j : ℕ) (β : Bool) : List (Pred k Q) :=
  List.replicate j IsBit ++ [fun s => s = .bit β] ++ List.replicate (N - 1 - j) IsBit

theorem fixedS_append (a b : List (Pred k Q)) : fixedS (a ++ b) = fixedS a ++ fixedS b :=
  List.map_append

theorem gSteps_eq (M : MultiTapeTM k Bool Q) (x : List Bool) (j : ℕ) (β : Bool)
    (L : Option (Content k)) (cv : Content k) (R : Option (Content k)) (h : Hdr k Q) :
    gSteps M x N j β L cv R h =
      fixedS (leftPs N L ++ [fun s => s = .content cv] ++ bitPs N j β) ++
        (rightS h R ++ fixedS ([fun s => ∃ c' : Content k, s = .content c' ∧
          c' ≠ upd M x h L cv R] ++ bitPs N j β)) := by
  unfold gSteps
  rw [fixedS_append, fixedS_append, fixedS_append]
  cases L <;> simp [leftS, leftPs, bitsS, bitPs, fixedS]

theorem length_bitPs {j : ℕ} (hj : j < N) (β : Bool) : (bitPs (k := k) (Q := Q) N j β).length = N := by
  simp [bitPs]; omega

theorem length_leftPs (L : Option (Content k)) :
    (leftPs (Q := Q) N L).length = if L.isSome then N + 1 else 1 := by
  cases L <;> simp [leftPs]

theorem matchF_bitPs (f : ℕ → Ltr k Q) {j : ℕ} (hj : j < N) (β : Bool) (a : ℕ) :
    MatchF f a (bitPs N j β) ↔
      (∀ o < N, IsBit (f (a + o))) ∧ f (a + j) = .bit β := by
  simp only [bitPs, matchF_append, matchF_replicate, matchF_singleton, List.length_append,
    List.length_replicate, List.length_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun o ho => ?_, h2⟩
    rcases lt_trichotomy o j with hlt | rfl | hgt
    · exact h1 o hlt
    · rw [h2]; trivial
    · have := h3 (o - j - 1) (by omega)
      rwa [show a + (j + 1) + (o - j - 1) = a + o by omega] at this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun o ho => h1 o (by omega), h2⟩, fun o ho => ?_⟩
    have := h1 (j + 1 + o) (by omega)
    rwa [show a + (j + 1 + o) = a + (j + 1) + o by omega] at this

section G

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (E : Enc k Q)

local notation "f" => wfSym N E

/-- A content reached from just after header `t` through inner letters is in configuration
`t + 1`. -/
theorem content_after_header {t j : ℕ} (hj : hpos N t + 1 ≤ j)
    (hin : ∀ i, hpos N t + 1 ≤ i → i < j → IsInner (f i)) (hc : IsContent (f j)) :
    ∃ v', v' < S N ∧ j = cpos N (t + 1) v' := by
  obtain ⟨t₃, v', hv', rfl⟩ := (isContent_wfSym E j).mp hc
  refine ⟨v', hv', ?_⟩
  rcases lt_trichotomy t₃ (t + 1) with h | rfl | h
  · exfalso
    have h1 := cpos_lt_hpos (N := N) (t := t₃) hv'
    have h2 : hpos N t₃ ≤ hpos N t := by
      rcases Nat.eq_or_lt_of_le (show t₃ ≤ t by omega) with e | e
      · rw [e]
      · exact (hpos_lt_of_lt e).le
    omega
  · rfl
  · exfalso
    have h1 := hpos_le_start (N := N) h
    have h2 := start_le_cpos (N := N) t₃ v'
    have := hin (hpos N (t + 1)) (by have := hpos_lt_of_lt (N := N) (show t < t + 1 by omega); omega)
      (by omega)
    rw [wfSym_hpos] at this
    rcases this with h | h <;> exact h.elim

theorem gmatch_sound {p q j : ℕ} (hjN : j < N) (hq : q ≤ wfLen N E) {β : Bool}
    {L : Option (Content k)} {cv : Content k} {R : Option (Content k)} {h : Hdr k Q}
    (hm : MatchSteps f p pFalse (gSteps M x N j β L cv R h) q) :
    ∃ t v v', t < E.T ∧ v < S N ∧ v' < S N ∧ p = gp N t v ∧ q = gq N t v' ∧
      v.testBit j = β ∧ v'.testBit j = β ∧ L = Lof E t v ∧ cv = E.cont t v ∧ R = Rof N E t v ∧
      h = E.hdr t ∧ E.cont (t + 1) v' ≠ upd M x h L cv R := by
  rw [gSteps_eq, matchSteps_fixedS_append] at hm
  obtain ⟨hleft, hright⟩ := hm
  rw [matchF_append, matchF_append, matchF_singleton, matchF_bitPs f hjN] at hleft
  obtain ⟨⟨hL, hcv⟩, -, hbit⟩ := hleft
  -- the cell `v` at time `t`, and the left part
  obtain ⟨t, v, hv, hpv, hLv, hpg, hcvv⟩ : ∃ t v, v < S N ∧
      p + (leftPs (Q := Q) N L).length = cpos N t v ∧
      L = Lof E t v ∧ p = gp N t v ∧ cv = E.cont t v := by
    cases L with
    | none =>
      simp only [leftPs, matchF_singleton, List.length_singleton] at hL hcv ⊢
      obtain ⟨t, ht⟩ := delim_succ ((isDelim_wfSym E p).mp hL)
      obtain ⟨t₂, v₂, hv₂, he, rfl⟩ := (wfSym_eq_content E _ cv).mp hcv
      obtain ⟨rfl, rfl⟩ := cpos_inj N hv₂ (S_pos N) (he.symm.trans ht)
      refine ⟨t₂, 0, S_pos N, he, by simp [Lof], ?_, rfl⟩
      simp only [gp, if_true]
      unfold cpos at ht; omega
    | some cl =>
      simp only [leftPs, matchF_append, matchF_singleton, List.length_append,
        List.length_singleton, List.length_replicate] at hL hcv ⊢
      obtain ⟨t₀, v₀, hv₀, rfl, rfl⟩ := (wfSym_eq_content E p cl).mp hL.1
      rcases after_block E hv₀ with ⟨hS, he⟩ | ⟨-, he⟩
      · rw [show cpos N t₀ v₀ + (1 + N) = cpos N t₀ v₀ + N + 1 by omega, he] at hcv
        cases hcv
        refine ⟨t₀, v₀ + 1, hS, by rw [← cpos_add_succ]; omega, by simp [Lof], ?_, rfl⟩
        simp [gp]
      · rw [show cpos N t₀ v₀ + (1 + N) = cpos N t₀ v₀ + N + 1 by omega, he] at hcv
        cases hcv
  have hlen : (leftPs (Q := Q) N L ++ [fun s => s = Ltr.content cv]).length =
      (leftPs (Q := Q) N L).length + 1 := by simp
  rw [hlen, show p + ((leftPs (Q := Q) N L).length + 1) + j = cpos N t v + 1 + j by omega,
    wfSym_bpos N E t v j hv hjN] at hbit
  simp only [Ltr.bit.injEq] at hbit
  simp only [List.length_append, length_bitPs hjN, List.length_singleton] at hright
  rw [show p + ((leftPs (Q := Q) N L).length + 1 + N) = cpos N t v + N + 1 by omega] at hright
  -- the right part, up to the header of time `t`
  obtain ⟨hRv, hhv, hrest⟩ : R = Rof N E t v ∧ h = E.hdr t ∧
      MatchSteps f (hpos N t + 1) IsInner (fixedS ([fun s => ∃ c' : Content k,
        s = .content c' ∧ c' ≠ upd M x h L cv R] ++ bitPs N j β)) q := by
    cases R with
    | none =>
      simp only [rightS, List.cons_append, List.nil_append, matchSteps_cons_pFalse] at hright
      obtain ⟨hh, hr⟩ := hright
      rcases after_block E hv with ⟨-, he⟩ | ⟨hS, he⟩
      · rw [he] at hh; cases hh
      · rw [he] at hh; cases hh
        have hv' : v = S N - 1 := by omega
        subst hv'
        rw [cpos_last] at hr
        exact ⟨by simp [Rof, hS], rfl, hr⟩
    | some cr =>
      simp only [rightS, List.cons_append, List.nil_append, matchSteps_cons_pFalse] at hright
      obtain ⟨hc, hr⟩ := hright
      simp only [MatchSteps] at hr
      obtain ⟨j₁, hj₁, hin, hh, hr⟩ := hr
      rcases after_block E hv with ⟨hS, he⟩ | ⟨-, he⟩
      · rw [he] at hc; cases hc
        rw [cpos_add_succ] at hj₁ hin
        have hj₁t : j₁ = hpos N t := first_header E (t := t) (p := cpos N t (v + 1) + 1)
          (by have := start_le_cpos (N := N) t (v + 1); omega)
          (by have := cpos_lt_hpos (N := N) (t := t) hS; omega) hj₁ hin (by rw [hh]; trivial)
        subst hj₁t
        rw [wfSym_hpos] at hh
        cases hh
        exact ⟨by simp [Rof, show v + 1 ≠ S N by omega], rfl, hr⟩
      · rw [he] at hc; cases hc
  -- the cell `v'` at time `t + 1`
  simp only [fixedS, List.map_cons, List.singleton_append, MatchSteps] at hrest
  obtain ⟨j₂, hj₂, hin₂, ⟨c', hc', hne⟩, hbits⟩ := hrest
  have hbits' := (matchSteps_fixedS f (j₂ + 1) (bitPs N j β) q).mp hbits
  rw [matchF_bitPs f hjN, length_bitPs hjN] at hbits'
  obtain ⟨⟨-, hbit'⟩, rfl⟩ := hbits'
  obtain ⟨v', hv', rfl⟩ := content_after_header E hj₂ hin₂ (by rw [hc']; trivial)
  rw [wfSym_cpos N E _ _ hv'] at hc'
  cases hc'
  rw [wfSym_bpos N E _ _ _ hv' hjN] at hbit'
  simp only [Ltr.bit.injEq] at hbit'
  have htT : t < E.T := by
    have : hpos N t < wfLen N E := by
      have := hpos_lt_of_lt (N := N) (show t < t + 1 by omega)
      have := start_le_cpos (N := N) (t + 1) v'
      have : hpos N t ≤ (t + 1) * ℓ N := le_rfl
      omega
    have h1 := (hpos_lt_wfLen_iff (N := N) E t).mp this
    rcases Nat.lt_or_ge t E.T with h | h
    · exact h
    · exfalso
      have : t = E.T := by omega
      subst this
      have := start_le_cpos (N := N) (E.T + 1) v'
      unfold wfLen at hq
      omega
  refine ⟨t, v, v', htT, hv, hv', hpg, by unfold gq; omega, hbit, hbit', hLv, hcvv,
    hRv, hhv, ?_⟩
  exact hne

theorem gp_inj {t t₂ v v₂ : ℕ} (hv : v < S N) (hv₂ : v₂ < S N) (h : gp N t v = gp N t₂ v₂) :
    t = t₂ ∧ v = v₂ := by
  have delimpos : ∀ t t' w (hw : w < S N), t * ℓ N ≠ cpos N t' w := by
    intro t t' w hw he
    rcases t with _ | t
    · simp at he; exact cpos_ne_zero _ _ he.symm
    · have : (t + 1) * ℓ N = hpos N t := rfl
      rw [this] at he
      exact hpos_ne_cpos N hw he
  unfold gp at h
  by_cases h1 : v = 0 <;> by_cases h2 : v₂ = 0 <;> simp only [h1, h2, if_true, if_false] at h
  · subst h1 h2
    exact ⟨Nat.eq_of_mul_eq_mul_right (ℓ_pos N) h, rfl⟩
  · exact absurd h (delimpos t t₂ (v₂ - 1) (by omega))
  · exact absurd h.symm (delimpos t₂ t (v - 1) (by omega))
  · obtain ⟨rfl, e⟩ := cpos_inj N (by omega) (by omega) h
    exact ⟨rfl, by omega⟩

theorem gq_inj {t t₂ v v₂ : ℕ} (hv : v < S N) (hv₂ : v₂ < S N) (h : gq N t v = gq N t₂ v₂) :
    t = t₂ ∧ v = v₂ := by
  unfold gq at h
  obtain ⟨e1, e2⟩ := cpos_inj N (t := t + 1) (t' := t₂ + 1) hv hv₂ (by omega)
  exact ⟨by omega, e2⟩

theorem mem_gSpecs {j : ℕ} {spec : List (Pred k Q × Pred k Q)} (h : spec ∈ gSpecs M x N j) :
    ∃ β L cv R hd, spec = gSteps M x N j β L cv R hd := by
  simp only [gSpecs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨β, -, L, -, cv, -, R, -, hd, -, rfl⟩ := h
  exact ⟨β, L, cv, R, hd, rfl⟩

/-- **Soundness for cell updates**: a consistent sequence has no factor in all the `G j`. -/
theorem gErr_sound (hN : 0 < N) (hLC : LC3 M x N E) :
    ¬ ∃ p q, q ≤ wfLen N E ∧ ∀ j < N, ∃ spec ∈ gSpecs M x N j, MatchSteps f p pFalse spec q := by
  rintro ⟨p, q, hq, hall⟩
  have key : ∀ j < N, ∃ t v v', t < E.T ∧ v < S N ∧ v' < S N ∧ p = gp N t v ∧ q = gq N t v' ∧
      v.testBit j = v'.testBit j ∧
      E.cont (t + 1) v' ≠ upd M x (E.hdr t) (Lof E t v) (E.cont t v) (Rof N E t v) := by
    intro j hj
    obtain ⟨spec, hspec, hm⟩ := hall j hj
    obtain ⟨β, L, cv, R, hd, rfl⟩ := mem_gSpecs M x hspec
    obtain ⟨t, v, v', ht, hv, hv', hp, hq', hb, hb', rfl, rfl, rfl, rfl, hne⟩ :=
      gmatch_sound M x E hj hq hm
    exact ⟨t, v, v', ht, hv, hv', hp, hq', hb.trans hb'.symm, hne⟩
  obtain ⟨t, v, v', ht, hv, hv', hp, hq', -, hne⟩ := key 0 hN
  have hbits : ∀ j < N, v.testBit j = v'.testBit j := by
    intro j hj
    obtain ⟨t₂, v₂, v₂', -, hv₂, hv₂', hp₂, hq₂, hb, -⟩ := key j hj
    obtain ⟨rfl, rfl⟩ := gp_inj hv hv₂ (hp.symm.trans hp₂)
    obtain ⟨-, rfl⟩ := gq_inj hv' hv₂' (hq'.symm.trans hq₂)
    exact hb
  have := eq_of_testBit_lt hv hv' hbits
  subst this
  exact hne (hLC t ht v hv)

theorem gmatch_complete {t v j : ℕ} (hv : v < S N) (hjN : j < N)
    (hne : E.cont (t + 1) v ≠ upd M x (E.hdr t) (Lof E t v) (E.cont t v) (Rof N E t v)) :
    MatchSteps f (gp N t v) pFalse (gSteps M x N j (v.testBit j) (Lof E t v) (E.cont t v)
      (Rof N E t v) (E.hdr t)) (gq N t v) := by
  rw [gSteps_eq, matchSteps_fixedS_append]
  -- the length of the left part brings us to cell `v`
  have hpos_v : gp N t v + (leftPs (Q := Q) N (Lof E t v)).length = cpos N t v := by
    unfold gp Lof
    by_cases h0 : v = 0
    · subst h0; simp [leftPs, cpos]
    · simp only [h0, if_false, leftPs, List.length_append, List.length_singleton,
        List.length_replicate]
      have := cpos_add_succ (N := N) t (v - 1)
      rw [show v - 1 + 1 = v by omega] at this
      omega
  have hlen : (leftPs (Q := Q) N (Lof E t v) ++ [fun s => s = Ltr.content (E.cont t v)] ++
      bitPs N j (v.testBit j)).length = (leftPs (Q := Q) N (Lof E t v)).length + 1 + N := by
    simp [length_bitPs hjN]; omega
  constructor
  · rw [matchF_append, matchF_append, matchF_singleton, matchF_bitPs f hjN, hpos_v]
    refine ⟨⟨?_, wfSym_cpos N E t v hv⟩, ?_, ?_⟩
    · unfold gp Lof
      by_cases h0 : v = 0
      · subst h0
        simp only [if_true, leftPs, matchF_singleton]
        rw [isDelim_wfSym]
        rcases t with _ | t
        · left; simp
        · right; exact ⟨t, rfl⟩
      · simp only [h0, if_false, leftPs, matchF_append, matchF_singleton, matchF_replicate]
        refine ⟨wfSym_cpos N E t (v - 1) (by omega), fun o ho => ?_⟩
        simp only [List.length_singleton]
        rw [wfSym_bpos N E t (v - 1) o (by omega) ho]
        trivial
    · intro o ho
      rw [List.length_append, List.length_singleton,
        show gp N t v + ((leftPs (Q := Q) N (Lof E t v)).length + 1) + o = cpos N t v + 1 + o by
          omega, wfSym_bpos N E t v o hv ho]
      trivial
    · rw [List.length_append, List.length_singleton,
        show gp N t v + ((leftPs (Q := Q) N (Lof E t v)).length + 1) + j = cpos N t v + 1 + j by
          omega, wfSym_bpos N E t v j hv hjN]
  · rw [hlen, show gp N t v + ((leftPs (Q := Q) N (Lof E t v)).length + 1 + N) =
      cpos N t v + N + 1 by omega]
    -- after the header of time `t`
    have hafter : MatchSteps f (hpos N t + 1) IsInner (fixedS ([fun s => ∃ c' : Content k,
        s = .content c' ∧ c' ≠ upd M x (E.hdr t) (Lof E t v) (E.cont t v) (Rof N E t v)] ++
        bitPs N j (v.testBit j))) (gq N t v) := by
      simp only [fixedS, List.map_cons, List.singleton_append, MatchSteps]
      refine ⟨cpos N (t + 1) v, ?_, fun i hi1 hi2 => ?_, ⟨E.cont (t + 1) v,
        wfSym_cpos N E (t + 1) v hv, hne⟩, ?_⟩
      · have := hpos_succ (N := N) t
        have := start_le_cpos (N := N) (t + 1) v
        unfold cpos at *; omega
      · refine isInner_of_mem_config E (t := t + 1) ?_ (lt_trans hi2 (cpos_lt_hpos hv))
        have := hpos_succ (N := N) t
        unfold cpos at this; omega
      · refine (matchSteps_fixedS _ _ _ _).mpr ?_
        rw [matchF_bitPs f hjN, length_bitPs hjN]
        refine ⟨⟨fun o ho => ?_, ?_⟩, by unfold gq; omega⟩
        · rw [show cpos N (t + 1) v + 1 + o = cpos N (t + 1) v + 1 + o from rfl,
            wfSym_bpos N E (t + 1) v o hv ho]
          trivial
        · rw [wfSym_bpos N E (t + 1) v j hv hjN]
    simp only [List.cons_append, List.nil_append] at hafter
    by_cases hS : v + 1 = S N
    · have hR : Rof N E t v = none := by simp [Rof, hS]
      rw [hR] at hafter ⊢
      simp only [rightS, List.cons_append, List.nil_append, matchSteps_cons_pFalse]
      have hv' : v = S N - 1 := by omega
      have e := cpos_last (N := N) t
      rw [← hv'] at e
      rw [e, wfSym_hpos]
      exact ⟨rfl, hafter⟩
    · have hS' : v + 1 < S N := by omega
      have hR : Rof N E t v = some (E.cont t (v + 1)) := by simp [Rof, hS]
      rw [hR] at hafter ⊢
      simp only [rightS, List.cons_append, List.nil_append, matchSteps_cons_pFalse]
      rw [cpos_add_succ, wfSym_cpos N E t (v + 1) hS']
      refine ⟨rfl, ?_⟩
      simp only [MatchSteps]
      refine ⟨hpos N t, ?_, fun i hi1 hi2 => ?_, wfSym_hpos N E t, hafter⟩
      · have := cpos_lt_hpos (N := N) (t := t) hS'; omega
      · exact isInner_of_mem_config E (t := t)
          (by have := start_le_cpos (N := N) t (v + 1); omega) hi2

/-- **Completeness for cell updates**: an inconsistent cell update gives a factor in all the
`G j`. -/
theorem gErr_complete {t v : ℕ} (ht : t < E.T) (hv : v < S N) (hvalid : (E.hdr t).ip < x.length + 2)
    (hne : E.cont (t + 1) v ≠ upd M x (E.hdr t) (Lof E t v) (E.cont t v) (Rof N E t v)) :
    ∃ p q, q ≤ wfLen N E ∧ ∀ j < N, ∃ spec ∈ gSpecs M x N j, MatchSteps f p pFalse spec q := by
  refine ⟨gp N t v, gq N t v, ?_, fun j hj => ⟨_, ?_, gmatch_complete M x E hv hj hne⟩⟩
  · have h1 := (hpos_lt_wfLen_iff (N := N) E (t + 1)).mpr (by omega)
    have h2 := cpos_succ_le N (t + 1) v hv
    unfold gq; omega
  · simp only [gSpecs, List.mem_flatMap, List.mem_map]
    refine ⟨v.testBit j, by cases v.testBit j <;> simp, Lof E t v, ?_, E.cont t v,
      by simp [allContents], Rof N E t v, ?_, E.hdr t, mem_allHdrs.mpr hvalid, rfl⟩
    · unfold Lof; split_ifs <;> simp [optContents, allContents]
    · unfold Rof; split_ifs <;> simp [optContents, allContents]

end G

end PartB
