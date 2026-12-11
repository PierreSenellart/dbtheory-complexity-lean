import Proof.Sound

/-!
# Completeness of the encoding

The run of an accepting machine within the window gives a word without errors.
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

omit [Fintype St] [DecidableEq St] in
/-- `OneFirst` forces the distance `M`. -/
lemma eq_add_of_oneFirst {ls : ℕ → Letter k St} {M : ℕ} (hM : 0 < M)
    (hfirst : ∀ c, (ls c).left = none ↔ c % M = 0) {b b' : ℕ} (hbb : b < b')
    (hmod : b % M = b' % M) (h : OneFirst ls b b') : b' = b + M := by
  have hb := Nat.div_add_mod b M
  have hb' := Nat.div_add_mod b' M
  have hr := Nat.mod_lt b hM
  have hq : b / M < b' / M := by
    by_contra hc
    have : M * (b' / M) ≤ M * (b / M) := Nat.mul_le_mul_left _ (by omega)
    omega
  by_contra hne
  have hq2 : b / M + 2 ≤ b' / M := by
    by_contra hc
    have : b' / M = b / M + 1 := by omega
    apply hne
    rw [← hb', this, Nat.mul_add, mul_one]; omega
  have e1 : M * (b / M + 2) ≤ M * (b' / M) := Nat.mul_le_mul_left _ hq2
  rcases h with ⟨hl, hbetw⟩ | ⟨hl, c0, hc1, hc2, hc0, hbetw⟩
  · -- `b'` starts a configuration, so does `b + M`, strictly in between
    have h0 : b' % M = 0 := (hfirst _).mp hl
    apply hbetw (b + M) (by omega) (by rw [Nat.mul_add] at e1; omega)
    rw [hfirst, Nat.add_mod_right, hmod, h0]
  · -- two configurations start in between
    have h0 : b % M ≠ 0 := fun h => hl ((hfirst _).mpr (by rw [← hmod]; exact h))
    have hc0' : c0 % M = 0 := (hfirst _).mp hc0
    have hm1 : (M * (b / M + 1)) % M = 0 := by simp
    have hm2 : (M * (b / M + 2)) % M = 0 := by simp
    have e2 : M * (b / M + 1) + M = M * (b / M + 2) := by ring
    by_cases hc : c0 = M * (b / M + 1)
    · apply hbetw (M * (b / M + 2)) (by rw [Nat.mul_add] at e1 ⊢; omega)
        (by rw [Nat.mul_add] at e1 ⊢; omega) (by omega)
      rw [hfirst]; exact hm2
    · apply hbetw (M * (b / M + 1)) (by rw [Nat.mul_add]; omega)
        (by rw [Nat.mul_add] at e1 ⊢; omega) (Ne.symm hc)
      rw [hfirst]; exact hm1

section Complete

variable (tm : MultiTapeTM k Bool St) (x : List Bool) {m : ℕ}

lemma testBit_two_pow_sub_one' {m r : ℕ} (hr : r < m) : (2 ^ m - 1).testBit r = true := by
  rw [Nat.testBit_two_pow_sub_one]; simpa using hr

/-- **Completeness.** -/
theorem complete (hm : 0 < m) (hn : x.length + 2 < 2 ^ m) {s : ℕ} (hsp : tm.RunsInSpace x s)
    (hso : s ≤ orig m)
    (hacc : ∃ u, (runC tm x u).state = none ∧ (runC tm x u).output = [true]) :
    ∃ B β, ∃ ls : ℕ → Letter k St, Good tm x m B β ls := by
  set M := 2 ^ m with hMdef
  have hM : 0 < M := by positivity
  have hoM : 2 * orig m = M := by
    simp only [orig, hMdef]; rw [← pow_succ']; congr 1; omega
  let C : ℕ → Cfg k Bool St x := fun t => runC tm x t
  have hCs : ∀ t, C (t + 1) = tm.step (C t) := fun t => runC_succ tm t
  have hex : ∃ t, (C t).state = none := let ⟨u, hu, _⟩ := hacc; ⟨u, hu⟩
  set T := Nat.find hex with hTdef
  have hTh : (C T).state = none := Nat.find_spec hex
  have hTl : ∀ t < T, (C t).state ≠ none := fun t ht => Nat.find_min hex ht
  have hT1 : 1 ≤ T := by
    by_contra h
    have : T = 0 := by omega
    rw [this] at hTh
    exact absurd hTh (by simp [C, runC_zero])
  have hout : (C T).output = [true] := by
    obtain ⟨u, hu, hou⟩ := hacc
    have hTu : T ≤ u := Nat.find_min' hex hu
    rw [← hou]; exact congrArg Cfg.output (runC_halted tm hTu hTh).symm
  have hwin : ∀ t, InWin (orig m) M (C t) := by
    intro t j
    have := abs_pos_lt tm hsp t j
    change |(C t).workTapePos j| < s at this
    rw [abs_lt] at this
    constructor <;> push_cast <;> omega
  have houtlen : ∀ t ≤ T, (C t).output.length ≤ 1 := by
    intro t ht
    have := (output_prefix tm (x := x) ht).length_le
    rw [show runC tm x T = C T from rfl, hout] at this; simpa using this
  -- the word
  let B := (T + 1) * M
  let β : ℕ → ℕ → Bool := fun b r => (b % M).testBit r
  let ls : ℕ → Letter k St := fun b => letterOf (orig m) M (C (b / M)) (decide (b / M = 0)) (b % M)
  have hctr : ∀ b, ctr m β b = b % M := by
    intro b; simp only [ctr, β]; rw [bval_testBit, Nat.mod_mod]
  have hinit0 : C 0 = Cfg.init tm.q₀ x := rfl
  have hinitc : ∀ t, decide (t = 0) = true →
      (C t).state = some tm.q₀ ∧ (C t).output = [] ∧ ∀ j z, (C t).workTapes j z = none := by
    intro t ht
    simp only [decide_eq_true_eq] at ht
    subst ht; rw [hinit0]; simp
  have hsane : ∀ b, Sane tm.q₀ (ls b) := fun b => sane_letterOf _ _ _ _ (hinitc _)
  have hfirst : ∀ c, (ls c).left = none ↔ c % M = 0 := by
    intro c; simp only [ls, letterOf]; split_ifs with h <;> simp [h]
  have hBM : B - 1 = T * M + (M - 1) := by simp only [B]; rw [Nat.add_mul, one_mul]; omega
  have hdiv : ∀ t i, i < M → (t * M + i) / M = t ∧ (t * M + i) % M = i := by
    intro t i hi
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hi, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hblk : ∀ b, b = b / M * M + b % M := fun b => by
    have := Nat.div_add_mod' b M; omega
  refine ⟨B, β, ls, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · -- the length
    show x.length + 3 ≤ (T + 1) * M
    have : M ≤ (T + 1) * M := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro q hq r hr
    simp only [β, Nat.mod_eq_of_lt (show q < M by omega)]
  · intro q hq
    have hq' : q < M := by omega
    simp only [ls, Nat.div_eq_of_lt hq', Nat.mod_eq_of_lt hq', decide_true]
    refine ⟨sane_letterOf _ _ _ _ (fun _ => hinitc 0 (by simp)), rfl, rfl, ?_, ?_⟩
    · simp only [letterOf, contentOf, hinit0, Cfg.init]
      simp [eq_comm]
    · intro hq0; simp [letterOf, hq0]
  · intro b _; exact hsane b
  · intro r hr
    simp only [β, hBM, (hdiv T (M - 1) (by omega)).2]
    exact testBit_two_pow_sub_one' hr
  · refine ⟨hsane _, ?_, ?_⟩
    · simp only [ls, hBM, (hdiv T (M - 1) (by omega)).1, letterOf]; exact hTh
    · simp only [ls, hBM, (hdiv T (M - 1) (by omega)).1, letterOf, hout]; rfl
  · -- counters
    intro b _
    rw [hctr, hctr]
    show (b + 1) % M = (b % M + 1) % M
    have h2 : 2 ≤ M := by
      have : 1 ≤ orig m := Nat.one_le_two_pow
      omega
    rw [Nat.add_mod b 1 M, Nat.mod_eq_of_lt (show 1 < M by omega)]
  · -- horizontal consistency
    intro b hb
    have hi := Nat.mod_lt b hM
    have hb' := hblk b
    by_cases hlast : b % M + 1 = M
    · have e : b + 1 = (b / M + 1) * M + 0 := by rw [Nat.add_mul, one_mul]; omega
      rw [hctr, e, (hdiv _ 0 hM).2, show decide ((0:ℕ) = 0) = true from rfl]
      have e2 : ls (b + 1) = letterOf (orig m) M (C (b / M + 1)) false 0 := by
        simp only [ls, e, (hdiv _ 0 hM).1, (hdiv _ 0 hM).2]
        simp
      rw [← e, e2]
      have e3 : ls b = letterOf (orig m) M (C (b / M)) (decide (b / M = 0)) (M - 1) := by
        simp only [ls]; congr 1; omega
      rw [e3]
      exact hc_letterOf_last _ _ _ hM
    · have e : b + 1 = b / M * M + (b % M + 1) := by omega
      have hd := hdiv (b / M) (b % M + 1) (by omega)
      rw [hctr, e, hd.2, decide_eq_false (by omega)]
      have e2 : ls (b + 1) = letterOf (orig m) M (C (b / M)) (decide (b / M = 0)) (b % M + 1) := by
        simp only [ls, e, hd.1, hd.2]
      rw [← e, e2]
      exact hc_letterOf _ _ (by omega)
  · -- initial heads
    intro b hb hinit
    have hb0 : b / M = 0 := by
      simp only [ls, letterOf] at hinit; simpa using hinit
    have hbM : b < M := by
      by_contra h; have := Nat.div_pos (by omega : M ≤ b) hM; omega
    rw [hctr, Nat.mod_eq_of_lt hbM]
    have hheads : ∀ j, (ls b).mid.heads j = decide (b = orig m) := by
      intro j
      simp only [ls, hb0, Nat.mod_eq_of_lt hbM, letterOf, contentOf, hinit0, Cfg.init]
      rw [Bool.eq_iff_iff]; simp; omega
    rintro (⟨h1, j, hj⟩ | ⟨h1, j, hj⟩)
    · rw [hheads, decide_eq_false_iff_not] at hj; exact hj h1
    · rw [hheads, decide_eq_true_eq] at hj; exact h1 hj
  · -- vertical consistency
    intro b b' hbb hb' hc hone
    rw [hctr, hctr] at hc
    have hb'e := eq_add_of_oneFirst hM hfirst hbb hc hone
    subst hb'e
    set t := b / M
    set i := b % M
    have hi : i < M := Nat.mod_lt b hM
    have hbt : b = t * M + i := hblk b
    have hdt := hdiv (t + 1) i hi
    have ht : t < T := by
      by_contra h
      have h1 : (t + 1) * M ≤ b + M := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (T + 1) * M ≤ (t + 1) * M := Nat.mul_le_mul_right _ (by omega)
      simp only [B] at hb'; omega
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hTl t ht)
    have e1 : ls b = letterOf (orig m) M (C t) (decide (t = 0)) i := rfl
    have e2 : ls (b + M) = letterOf (orig m) M (C (t + 1)) false i := by
      simp only [ls, show b + M = (t + 1) * M + i by rw [hbt]; ring, hdt.1, hdt.2]; simp
    rw [e1, e2, hCs]
    refine vc_letterOf tm (C t) _ false hq (hwin t) (by rw [← hCs]; exact hwin _) hn ?_ hi
    have h1 := houtlen (t + 1) (by omega)
    rw [hCs, step_output tm (C t) hq] at h1
    by_cases h : (C t).output = []
    · exact Or.inl h
    · right
      cases ho : (tm.tr q (C t).inputSymbol (C t).workTapeSymbols).output with
      | none => rfl
      | some y =>
        rw [ho] at h1
        have : 1 ≤ (C t).output.length := List.length_pos_iff.mpr h
        exfalso
        have e : ((C t).output ++ (some y).toList).length = (C t).output.length + 1 := by simp
        rw [e] at h1; omega

end Complete

end Proof
