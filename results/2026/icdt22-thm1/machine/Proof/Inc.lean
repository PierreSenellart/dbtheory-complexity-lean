import Proof.Words

/-!
# The counter automata

For a round `i < n`, the automaton checks the universal bit of round `i` (position `2i + 1`):
it is `0` in the first block and `1` in the last one, and between consecutive blocks it changes
exactly when all later universal bits of the earlier block are `1` (binary increment). For
`i = 0` it also forbids an overflow, so the counter does not wrap around.

States: `2e + ok` (`< 4`) before position `2i + 1`, where `e` is the expected bit and `ok` records
that the previous block had bit `1`; `4 + 2c + cy` after it, where `c` is the bit read and `cy`
records that all later universal bits are `1`; `8` after an overflowing last block; `9` the sink.
-/

namespace Proof

open CDFA

def incDFA (n i : ℕ) : CDFA where
  size := 10
  init := 0
  next m a :=
    if 8 ≤ m then 9
    else if a < 4 * n then
      (if m < 4 then
        (if a / 2 < 2 * i + 1 then m
          else if a / 2 = 2 * i + 1 then (if a % 2 = m / 2 then 4 + 2 * (a % 2) + 1 else 9)
          else 9)
      else
        (if 2 * i + 1 < a / 2 ∧ a / 2 % 2 = 1 then 4 + 2 * ((m - 4) / 2) + (m - 4) % 2 * (a % 2)
          else m))
    else
      (if m < 4 then 9
      else if i = 0 ∧ (m - 4) / 2 = 1 ∧ (m - 4) % 2 = 1 then 8
      else 2 * (((m - 4) / 2 + (m - 4) % 2) % 2) + (m - 4) / 2)
  acc m := decide (m = 1 ∨ m = 3 ∨ m = 8)

theorem incDFA_valid (n i : ℕ) : (incDFA n i).Valid (4 * n + 1) := by
  refine ⟨by simp [incDFA], fun m hm a ha => ?_⟩
  simp only [incDFA] at hm ⊢
  have h1 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : (m - 4) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : ((m - 4) / 2 + (m - 4) % 2) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs <;> try omega
  all_goals
    have : (m - 4) % 2 * (a % 2) ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one (m - 4) with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one a with h' | h' <;> simp [h, h']
    omega

theorem inc_dead (n i : ℕ) (u : List ℕ) : (incDFA n i).runFrom 9 u = 9 :=
  runFrom_absorb _ _ (fun a => by simp [incDFA]) u

theorem inc_pre (n i : ℕ) (hi : i < n) (m : ℕ) (hm : m < 4) (r : List Bool) (j : ℕ)
    (hj : j + r.length ≤ 2 * i + 1) : (incDFA n i).runFrom m (lettersFrom j r) = m := by
  apply runFrom_frame
  intro t ht c
  have hlt : 2 * (j + t) + c.toNat < 4 * n := by cases c <;> simp <;> omega
  simp only [incDFA, letter_div]
  rw [if_neg (by omega), if_pos hlt, if_pos hm, if_pos (by omega)]

theorem inc_post (n i : ℕ) : ∀ (r : List Bool) (j c cy : ℕ), 2 * i + 1 < j →
    j + r.length ≤ 2 * n → c ≤ 1 → cy ≤ 1 →
    (incDFA n i).runFrom (4 + 2 * c + cy) (lettersFrom j r) =
      4 + 2 * c + (if cy = 1 ∧ ∀ t < r.length, (j + t) % 2 = 1 → r.getD t false = true
        then 1 else 0) := by
  intro r
  induction r with
  | nil =>
    intro j c cy _ _ _ hcy
    simp only [lettersFrom, runFrom_nil, List.length_nil, Nat.not_lt_zero, false_implies,
      implies_true, and_true]
    split_ifs <;> omega
  | cons x r ih =>
    intro j c cy hj hjr hc hcy
    simp only [List.length_cons] at hjr
    simp only [lettersFrom, runFrom_cons]
    have hlt : 2 * j + x.toNat < 4 * n := by cases x <;> simp <;> omega
    have hm1 : (4 + 2 * c + cy - 4) / 2 = c := by omega
    have hm2 : (4 + 2 * c + cy - 4) % 2 = cy := by omega
    set cy' := if j % 2 = 1 then cy * x.toNat else cy with hcy'
    have hcy'1 : cy' ≤ 1 := by
      rw [hcy']; split_ifs
      · cases x <;> simp <;> omega
      · exact hcy
    have hnext : (incDFA n i).next (4 + 2 * c + cy) (2 * j + x.toNat) = 4 + 2 * c + cy' := by
      simp only [incDFA, letter_div, letter_mod, hm1, hm2]
      rw [if_neg (by omega), if_pos hlt, if_neg (by omega), hcy']
      by_cases hodd : j % 2 = 1
      · rw [if_pos ⟨hj, hodd⟩, if_pos hodd]
      · rw [if_neg (fun h => hodd h.2), if_neg hodd]
    rw [hnext, ih (j + 1) c cy' (by omega) (by omega) hc hcy'1]
    congr 1
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      have hcy1 : cy = 1 := by
        rw [hcy'] at h1; split_ifs at h1
        · rcases Nat.eq_zero_or_pos cy with h | h
          · simp [h] at h1
          · omega
        · exact h1
      refine ⟨hcy1, fun t ht hodd => ?_⟩
      cases t with
      | zero =>
        simp only [add_zero] at hodd
        rw [hcy', if_pos hodd, hcy1] at h1
        cases x <;> simp_all
      | succ t =>
        have := h2 t (by simp at ht; omega)
          (by rw [show j + 1 + t = j + (t + 1) by ring]; exact hodd)
        simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun t ht hodd => ?_⟩
      · rw [hcy']; split_ifs with hodd
        · have := h2 0 (by simp) (by simpa using hodd)
          simp at this
          simp [this, h1]
        · exact h1
      · have := h2 (t + 1) (by simp; omega)
          (by rw [show j + (t + 1) = j + 1 + t by ring]; exact hodd)
        simpa using this

theorem getD_drop (b : List Bool) (k t : ℕ) : (b.drop k).getD t false = b.getD (k + t) false := by
  simp [List.getD_eq_getElem?_getD]

theorem carry_iff (n : ℕ) (b : List Bool) (hb : b.length = 2 * n) (i : ℕ) :
    carry b i = true ↔ ∀ p, 2 * i + 1 < p → p < 2 * n → p % 2 = 1 → b.getD p false = true := by
  have hl := length_univ n b hb
  simp only [carry, List.all_eq_true, id]
  constructor
  · intro h p hp1 hp2 hodd
    have hk : (p - 1) / 2 < (univ b).length := by rw [hl]; omega
    have := h ((univ b)[(p - 1) / 2]) (by
      rw [List.mem_iff_getElem]
      exact ⟨(p - 1) / 2 - (i + 1), by simp; omega, by simp; congr 1; omega⟩)
    rw [← List.getD_eq_getElem _ false hk, getD_univ, bitU] at this
    rwa [show 2 * ((p - 1) / 2) + 1 = p by omega] at this
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop] at hk
    rw [List.getElem_drop, ← List.getD_eq_getElem _ false (by omega), getD_univ, bitU]
    exact h _ (by omega) (by omega) (by omega)

/-- The state after a block, from the state before position `2i + 1` expecting `e`. -/
theorem inc_block (n i : ℕ) (hi : i < n) (b : List Bool) (hb : b.length = 2 * n) (e ok : ℕ)
    (he : e ≤ 1) (hok : ok ≤ 1) :
    (incDFA n i).runFrom (2 * e + ok) (blockWord n b) =
      if (bitU b i).toNat ≠ e then 9
      else if i = 0 ∧ bitU b i = true ∧ carry b i = true then 8
      else 2 * (((bitU b i).toNat + (carry b i).toNat) % 2) + (bitU b i).toNat := by
  have hq : 2 * i + 1 < b.length := by omega
  have hsplit := split_block b (2 * i + 1) hq
  set x := b.getD (2 * i + 1) false with hx
  have hxU : bitU b i = x := rfl
  have hbw : blockWord n b = lettersFrom 0 (b.take (2 * i + 1)) ++
      ((2 * (2 * i + 1) + x.toNat) :: lettersFrom (2 * i + 1 + 1) (b.drop (2 * i + 1 + 1))) ++
        [4 * n] := by
    rw [blockWord]
    conv_lhs => rw [hsplit]
    rw [lettersFrom_append, List.length_take, min_eq_left hq.le, zero_add]
    simp only [lettersFrom]
  rw [hbw, runFrom_append, runFrom_append, inc_pre n i hi _ (by omega) _ _ (by simp),
    runFrom_cons (incDFA n i) (2 * e + ok)]
  have hlt : 2 * (2 * i + 1) + x.toNat < 4 * n := by cases x <;> simp <;> omega
  have hdiv : (2 * e + ok) / 2 = e := by omega
  by_cases hxe : x.toNat = e
  · have hnext : (incDFA n i).next (2 * e + ok) (2 * (2 * i + 1) + x.toNat) =
        4 + 2 * x.toNat + 1 := by
      simp only [incDFA, letter_div, letter_mod, hdiv]
      rw [if_neg (by omega), if_pos hlt, if_pos (by omega), if_neg (by omega), if_pos trivial,
        if_pos hxe]
    rw [hnext, inc_post n i _ (2 * i + 1 + 1) x.toNat 1 (by omega) (by simp; omega)
      (by cases x <;> simp) le_rfl]
    have hcy : (if 1 = 1 ∧ ∀ t < (b.drop (2 * i + 1 + 1)).length,
        (2 * i + 1 + 1 + t) % 2 = 1 → (b.drop (2 * i + 1 + 1)).getD t false = true
        then 1 else 0) = (carry b i).toNat := by
      have hc := carry_iff n b hb i
      split_ifs with hcond
      · have : carry b i = true := by
          rw [hc]
          intro p hp1 hp2 hodd
          have := hcond.2 (p - (2 * i + 1 + 1)) (by simp; omega)
            (by rw [show 2 * i + 1 + 1 + (p - (2 * i + 1 + 1)) = p by omega]; exact hodd)
          rwa [getD_drop, show 2 * i + 1 + 1 + (p - (2 * i + 1 + 1)) = p by omega] at this
        rw [this]; rfl
      · have : carry b i = false := by
          rw [Bool.eq_false_iff]
          intro h
          apply hcond
          refine ⟨rfl, fun t ht hodd => ?_⟩
          rw [getD_drop]
          simp only [List.length_drop] at ht
          exact hc.1 h _ (by omega) (by omega) hodd
        rw [this]; rfl
    rw [hcy]
    simp only [runFrom_cons, runFrom_nil]
    have hstep : (incDFA n i).next (4 + 2 * x.toNat + (carry b i).toNat) (4 * n) =
        if i = 0 ∧ x = true ∧ carry b i = true then 8
        else 2 * ((x.toNat + (carry b i).toNat) % 2) + x.toNat := by
      cases x <;> cases carry b i <;> simp [incDFA]
    rw [hstep, hxU, if_neg (not_not.2 hxe)]
  · have hnext : (incDFA n i).next (2 * e + ok) (2 * (2 * i + 1) + x.toNat) = 9 := by
      simp only [incDFA, letter_div, letter_mod, hdiv]
      rw [if_neg (by omega), if_pos hlt, if_pos (by omega), if_neg (by omega), if_pos trivial,
        if_neg hxe]
    rw [hnext, inc_dead, inc_dead, hxU, if_pos hxe]

/-- The universal bit of round `i` of the last block is `1`, and consecutive blocks count. -/
def IncTail (i : ℕ) (L : List (List Bool)) : Prop :=
  (∀ b ∈ L.getLast?, bitU b i = true) ∧ L.IsChain (incRel i)

theorem inc_word (n i : ℕ) (hi : i < n) : ∀ (L : List (List Bool)) (b : List Bool) (e ok : ℕ),
    (∀ x ∈ b :: L, x.length = 2 * n) → e ≤ 1 → ok ≤ 1 →
    ((incDFA n i).acc ((incDFA n i).runFrom (2 * e + ok) (word n (b :: L))) = true ↔
      (bitU b i).toNat = e ∧ IncTail i (b :: L)) := by
  intro L
  induction L with
  | nil =>
    intro b e ok hL he hok
    rw [word_cons, word_nil, List.append_nil, inc_block n i hi b (hL b (by simp)) e ok he hok]
    simp only [IncTail, List.getLast?_singleton, Option.mem_def, Option.some.injEq,
      forall_eq', List.isChain_singleton, and_true]
    split_ifs with h1 h2
    · simp [incDFA, h1]
    · have h1' : (bitU b i).toNat = e := not_not.1 h1
      simp [incDFA, h2.2.1, ← h1']
    · have h1' : (bitU b i).toNat = e := not_not.1 h1
      cases hb : bitU b i <;> cases hc : carry b i <;> simp [incDFA, hb, hc] at h1' h2 ⊢ <;> omega
  | cons b' L ih =>
    intro b e ok hL he hok
    rw [runFrom_word_cons, inc_block n i hi b (hL b (by simp)) e ok he hok]
    simp only [IncTail, List.getLast?_cons_cons, List.isChain_cons_cons]
    split_ifs with h1 h2
    · rw [inc_dead]; simp [incDFA, h1]
    · rw [runFrom_word_cons]
      have : (incDFA n i).runFrom 8 (blockWord n b') = 9 := by
        cases hbw : blockWord n b' with
        | nil => simp [blockWord] at hbw
        | cons a u => rw [runFrom_cons, show (incDFA n i).next 8 a = 9 by simp [incDFA], inc_dead]
      rw [this, inc_dead]
      constructor
      · intro h; simp [incDFA] at h
      · rintro ⟨_, _, hrel, _⟩
        exact absurd ⟨h2.2.1, h2.2.2⟩ (hrel.2 h2.1)
    · have hstate : 2 * (((bitU b i).toNat + (carry b i).toNat) % 2) + (bitU b i).toNat =
          2 * (bitU b i ^^ carry b i).toNat + (bitU b i).toNat := by
        cases bitU b i <;> cases carry b i <;> simp
      rw [hstate, ih b' _ _ (fun x hx => hL x (by simp [hx]))
        (by cases bitU b i <;> cases carry b i <;> simp) (by cases bitU b i <;> simp)]
      have h1' : (bitU b i).toNat = e := by omega
      simp only [IncTail, incRel, h1', true_and]
      constructor
      · rintro ⟨h3, h4, h5⟩
        refine ⟨h4, ⟨?_, fun hi0 => h2 ∘ fun h => ⟨hi0, h⟩⟩, h5⟩
        cases hb' : bitU b' i <;> cases hx : (bitU b i ^^ carry b i) <;> simp_all
      · rintro ⟨h4, ⟨h3, -⟩, h5⟩
        exact ⟨by rw [h3], h4, h5⟩

theorem inc_accepts_iff (n i : ℕ) (hi : i < n) (L : List (List Bool)) (hne : L ≠ [])
    (hL : ∀ b ∈ L, b.length = 2 * n) :
    (incDFA n i).acc ((incDFA n i).run (word n L)) = true ↔ IncOK i L := by
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := inc_word n i hi L' b 0 0 hL (by omega) (by omega)
  simp only [mul_zero, add_zero] at this
  rw [run, show (incDFA n i).init = 0 from rfl, this]
  simp only [IncOK, IncTail, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by cases h : bitU b i <;> simp_all, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simp [h1], h2, h3⟩

end Proof
