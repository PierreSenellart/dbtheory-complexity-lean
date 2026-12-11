import Proof.Words

/-!
# The consistency automata

For a round `i < n`, the automaton checks that the existential bit of round `i` (position `2i`)
changes between consecutive blocks only if the universal bit of round `i - 1` (position `2i - 1`)
changes; for `i = 0` it never changes.

States: `0` before anything is read; `1 + 2pu + pe` once the bits `pu` (position `2i - 1`, or
`0` when `i = 0`) and `pe` (position `2i`) of the last block are known; `5 + 4pu + 2pe + u` after
reading the bit `u` at position `2i - 1` of the current block; `13 + u` likewise in the first block;
`15` the sink.
-/

namespace Proof

open CDFA

def exDFA (n i : ℕ) : CDFA where
  size := 16
  init := 0
  next m a :=
    if m = 15 then 15
    else if a < 4 * n then
      (if i = 0 then
        (if a / 2 = 0 then
          (if m = 0 then 1 + a % 2
            else if 1 ≤ m ∧ m ≤ 4 then (if a % 2 ≠ (m - 1) % 2 then 15 else m)
            else m)
          else m)
        else if a / 2 = 2 * i - 1 then
          (if m = 0 then 13 + a % 2
            else if 1 ≤ m ∧ m ≤ 4 then 5 + 2 * (m - 1) + a % 2
            else m)
        else if a / 2 = 2 * i then
          (if 13 ≤ m ∧ m ≤ 14 then 1 + 2 * (m - 13) + a % 2
            else if 5 ≤ m ∧ m ≤ 12 then
              (if a % 2 ≠ (m - 5) / 2 % 2 ∧ (m - 5) % 2 = (m - 5) / 4 then 15
                else 1 + 2 * ((m - 5) % 2) + a % 2)
            else m)
        else m)
    else m
  acc m := decide (m ≠ 15)

theorem exDFA_valid (n i : ℕ) : (exDFA n i).Valid (4 * n + 1) := by
  refine ⟨by simp [exDFA], fun m hm a ha => ?_⟩
  simp only [exDFA] at hm ⊢
  have h1 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : (m - 5) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs <;> (try contradiction) <;> omega

theorem ex_dead (n i : ℕ) (u : List ℕ) : (exDFA n i).runFrom 15 u = 15 :=
  runFrom_absorb _ _ (fun a => by simp [exDFA]) u

/-- The bit compared with the previous block: that of position `2i - 1`, or `false` if `i = 0`. -/
def exU (i : ℕ) (b : List Bool) : Bool := if i = 0 then false else bitU b (i - 1)

/-- The state recording the bits `u` and `e` of the last block. -/
def recState (u e : Bool) : ℕ := 1 + 2 * u.toNat + e.toNat

theorem ex_frame (n i : ℕ) (m : ℕ) (r : List Bool) (j : ℕ) (hj : j + r.length ≤ 2 * n)
    (hpos : ∀ t < r.length, (i = 0 → j + t ≠ 0) ∧ (i ≠ 0 → j + t ≠ 2 * i - 1 ∧ j + t ≠ 2 * i)) :
    (exDFA n i).runFrom m (lettersFrom j r) = m := by
  apply runFrom_frame
  intro t ht c
  have hlt : 2 * (j + t) + c.toNat < 4 * n := by cases c <;> simp <;> omega
  obtain ⟨h1, h2⟩ := hpos t ht
  simp only [exDFA, letter_div, letter_mod]
  by_cases hm : m = 15
  · simp [hm]
  rw [if_neg hm, if_pos hlt]
  by_cases hi : i = 0
  · rw [if_pos hi, if_neg (h1 hi)]
  · rw [if_neg hi, if_neg (h2 hi).1, if_neg (h2 hi).2]

theorem ex_sep (n i m : ℕ) : (exDFA n i).next m (4 * n) = m := by
  simp only [exDFA]
  split_ifs <;> first | omega | rfl

theorem toNat_lt (c : Bool) : c.toNat < 2 := by cases c <;> simp

theorem recState_inj {u e u' e' : Bool} (h : recState u e = recState u' e') : u = u' ∧ e = e' := by
  cases u <;> cases e <;> cases u' <;> cases e' <;> simp_all [recState]

theorem recState_ne_zero (u e : Bool) : recState u e ≠ 0 := by simp [recState]

theorem recState_ne_15 (u e : Bool) : recState u e ≠ 15 := by
  cases u <;> cases e <;> simp [recState]

theorem toNat_ne_iff (a b : Bool) : a.toNat ≠ b.toNat ↔ a ≠ b := by
  cases a <;> cases b <;> simp

theorem toNat_eq_iff (a b : Bool) : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> simp

theorem ex_block (n i : ℕ) (hi : i < n) (b : List Bool) (hb : b.length = 2 * n) (m : ℕ)
    (hm : m = 0 ∨ ∃ pu pe : Bool, m = recState pu pe ∧ (i = 0 → pu = false)) :
    (exDFA n i).runFrom m (blockWord n b) =
      if ∃ pu pe : Bool, m = recState pu pe ∧ bitE b i ≠ pe ∧ exU i b = pu then 15
      else recState (exU i b) (bitE b i) := by
  rw [blockWord, runFrom_append, runFrom_cons, runFrom_nil, ex_sep]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- round 0: position 0
    obtain ⟨c, r, rfl⟩ : ∃ c r, b = c :: r := by
      cases b with
      | nil => simp at hb; omega
      | cons c r => exact ⟨c, r, rfl⟩
    simp only [lettersFrom, runFrom_cons, mul_zero, zero_add]
    have hframe := fun m' => ex_frame n 0 m' r 1 (by simp at hb; omega)
      (fun t ht => ⟨fun _ => by omega, fun h => absurd rfl h⟩)
    simp only [exU, if_true, bitE, mul_zero, List.getD_cons_zero]
    have hc := toNat_lt c
    have hc1 : c.toNat / 2 = 0 := by cases c <;> rfl
    have hc2 : c.toNat % 2 = c.toNat := by cases c <;> rfl
    rcases hm with rfl | ⟨pu, pe, rfl, hpu⟩
    · have : (exDFA n 0).next 0 c.toNat = recState false c := by
        simp only [exDFA, recState, Bool.toNat_false, hc1, hc2]
        split_ifs <;> (try contradiction) <;> omega
      rw [this, hframe]
      rw [if_neg]
      rintro ⟨pu, pe, h, -⟩
      exact recState_ne_zero _ _ h.symm
    · have hpu := hpu rfl
      subst hpu
      have hpe := toNat_lt pe
      have hpe1 : (1 + 2 * 0 + pe.toNat - 1) % 2 = pe.toNat := by cases pe <;> rfl
      have : (exDFA n 0).next (recState false pe) c.toNat =
          if c.toNat ≠ pe.toNat then 15 else recState false c := by
        simp only [exDFA, recState, Bool.toNat_false, hc1, hc2, hpe1]
        split_ifs <;> (try contradiction) <;> omega
      rw [this]
      by_cases hce : c = pe
      · rw [if_neg (by rw [toNat_ne_iff]; exact not_not.2 hce), hframe, if_neg]
        rintro ⟨pu, pe', h, hne, -⟩
        obtain ⟨-, rfl⟩ := recState_inj h
        exact hne hce
      · rw [if_pos (by rw [toNat_ne_iff]; exact hce), ex_dead, if_pos ⟨false, pe, rfl, hce, rfl⟩]
  · -- round `i ≥ 1`: positions `2i - 1` and `2i`
    have hq : 2 * i < b.length := by omega
    set x := b.getD (2 * i - 1) false with hx
    set y := b.getD (2 * i) false with hy
    have hsplit : b = b.take (2 * i - 1) ++ x :: y :: b.drop (2 * i + 1) := by
      have h1 := split_block b (2 * i - 1) (by omega)
      have h2 : b.drop (2 * i - 1 + 1) = y :: b.drop (2 * i + 1) := by
        rw [show 2 * i - 1 + 1 = 2 * i by omega, hy, List.getD_eq_getElem _ _ hq]
        exact List.drop_eq_getElem_cons hq
      conv_lhs => rw [h1]
      rw [h2]
    have hxU : exU i b = x := by
      simp only [exU, if_neg (show i ≠ 0 by omega), bitU, hx]; congr 1; omega
    have hyE : bitE b i = y := rfl
    clear_value x y
    have hlet : lettersFrom 0 b = lettersFrom 0 (b.take (2 * i - 1)) ++
        (2 * (2 * i - 1) + x.toNat) :: (2 * (2 * i) + y.toNat) ::
          lettersFrom (2 * i + 1) (b.drop (2 * i + 1)) := by
      conv_lhs => rw [hsplit]
      rw [lettersFrom_append, List.length_take, min_eq_left (show 2 * i - 1 ≤ b.length by omega),
        zero_add]
      have e1 : 2 * i - 1 + 1 = 2 * i := by omega
      simp only [lettersFrom, e1]
    rw [hlet, runFrom_append, ex_frame n i m _ 0 (by simp; omega)
      (fun t ht => ⟨fun h => by omega, fun _ => by simp at ht; omega⟩)]
    rw [runFrom_cons, runFrom_cons]
    have hframe := fun m' => ex_frame n i m' (b.drop (2 * i + 1)) (2 * i + 1) (by simp; omega)
      (fun t ht => ⟨fun h => by omega, fun _ => by omega⟩)
    rw [hxU, hyE]
    have hx2 := toNat_lt x
    have hy2 := toNat_lt y
    rcases hm with rfl | ⟨pu, pe, rfl, -⟩
    · have h1 : (exDFA n i).next 0 (2 * (2 * i - 1) + x.toNat) = 13 + x.toNat := by
        simp only [exDFA, letter_div, letter_mod]
        split_ifs <;> (try contradiction) <;> omega
      have h2 : (exDFA n i).next (13 + x.toNat) (2 * (2 * i) + y.toNat) = recState x y := by
        have e13 : 13 + x.toNat - 13 = x.toNat := by omega
        simp only [exDFA, letter_div, letter_mod, recState, e13]
        split_ifs <;> (try contradiction) <;> omega
      rw [h1, h2, hframe, if_neg]
      rintro ⟨pu, pe, h, -⟩
      exact recState_ne_zero _ _ h.symm
    · have hpu2 := toNat_lt pu
      have hpe2 := toNat_lt pe
      have h1 : (exDFA n i).next (recState pu pe) (2 * (2 * i - 1) + x.toNat) =
          5 + 4 * pu.toNat + 2 * pe.toNat + x.toNat := by
        have e1 : 1 + 2 * pu.toNat + pe.toNat - 1 = 2 * pu.toNat + pe.toNat := by omega
        simp only [exDFA, letter_div, letter_mod, recState, e1]
        split_ifs <;> (try contradiction) <;> omega
      have h2 : (exDFA n i).next (5 + 4 * pu.toNat + 2 * pe.toNat + x.toNat)
          (2 * (2 * i) + y.toNat) =
          if y.toNat ≠ pe.toNat ∧ x.toNat = pu.toNat then 15 else recState x y := by
        have hd1 : (5 + 4 * pu.toNat + 2 * pe.toNat + x.toNat - 5) / 2 % 2 = pe.toNat := by
          cases pu <;> cases pe <;> cases x <;> rfl
        have hd2 : (5 + 4 * pu.toNat + 2 * pe.toNat + x.toNat - 5) % 2 = x.toNat := by
          cases pu <;> cases pe <;> cases x <;> rfl
        have hd3 : (5 + 4 * pu.toNat + 2 * pe.toNat + x.toNat - 5) / 4 = pu.toNat := by
          cases pu <;> cases pe <;> cases x <;> rfl
        simp only [exDFA, letter_div, letter_mod, recState, hd1, hd2, hd3]
        split_ifs <;> (try contradiction) <;> omega
      rw [h1, h2]
      have hiff : (∃ pu' pe' : Bool, recState pu pe = recState pu' pe' ∧ y ≠ pe' ∧ x = pu') ↔
          (y.toNat ≠ pe.toNat ∧ x.toNat = pu.toNat) := by
        rw [toNat_ne_iff, toNat_eq_iff]
        constructor
        · rintro ⟨pu', pe', h, h1, h2⟩
          obtain ⟨rfl, rfl⟩ := recState_inj h
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨pu, pe, rfl, h1, h2⟩
      rw [if_congr hiff rfl rfl]
      split_ifs
      · rw [ex_dead]
      · rw [hframe]

theorem ex_word (n i : ℕ) (hi : i < n) : ∀ (L : List (List Bool)) (b : List Bool),
    (∀ x ∈ b :: L, x.length = 2 * n) →
    ((exDFA n i).acc ((exDFA n i).runFrom (recState (exU i b) (bitE b i)) (word n L)) = true ↔
      (b :: L).IsChain (exRel i)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro b _
    simp only [word_nil, runFrom_nil, exDFA, List.isChain_singleton, iff_true, ne_eq,
      decide_eq_true_eq]
    exact recState_ne_15 _ _
  | cons b' L ih =>
    intro b hL
    rw [runFrom_word_cons, ex_block n i hi b' (hL b' (by simp)) _
      (Or.inr ⟨_, _, rfl, fun h => by simp [exU, h]⟩), List.isChain_cons_cons]
    have hiff : (∃ pu pe : Bool, recState (exU i b) (bitE b i) = recState pu pe ∧
        bitE b' i ≠ pe ∧ exU i b' = pu) ↔ ¬ exRel i b b' := by
      constructor
      · rintro ⟨pu, pe, h, h1, h2⟩ hrel
        obtain ⟨h3, h4⟩ := recState_inj h
        obtain ⟨hi0, hne⟩ := hrel (by rw [h4]; exact fun h => h1 h.symm)
        apply hne
        simp only [exU, if_neg (show i ≠ 0 by omega)] at h2 h3
        rw [h3, h2]
      · intro hrel
        simp only [exRel, not_imp] at hrel
        obtain ⟨hne, hU⟩ := hrel
        refine ⟨exU i b, bitE b i, rfl, fun h => hne h.symm, ?_⟩
        simp only [exU]
        split_ifs with hi0
        · rfl
        · by_contra h
          exact hU ⟨by omega, fun h' => h h'.symm⟩
    rw [if_congr hiff rfl rfl]
    by_cases h : exRel i b b'
    · rw [if_neg (not_not.2 h), ih b' (fun x hx => hL x (by simp [hx]))]
      simp [h]
    · rw [if_pos h, ex_dead]
      simp [exDFA, h]

theorem ex_accepts_iff (n i : ℕ) (hi : i < n) (L : List (List Bool)) (hne : L ≠ [])
    (hL : ∀ b ∈ L, b.length = 2 * n) :
    (exDFA n i).acc ((exDFA n i).run (word n L)) = true ↔ L.IsChain (exRel i) := by
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [run, show (exDFA n i).init = 0 from rfl, runFrom_word_cons,
    ex_block n i hi b (hL b (by simp)) 0 (Or.inl rfl), if_neg]
  · exact ex_word n i hi L' b hL
  · rintro ⟨pu, pe, h, -⟩
    exact recState_ne_zero _ _ h.symm

end Proof
