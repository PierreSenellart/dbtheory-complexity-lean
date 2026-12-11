import Proof.LowerProg

/-!
# Soundness of the simulation: every derived fact is true of the run of the machine
-/

namespace FCProof.Lower

open Problem FCProof Turing

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (tm : MultiTapeTM k Bool State) (x : List Bool) (m O : ℕ)

def cfg (t : ℕ) : Cfg k Bool State x := tm.runFrom (tm.initCfg x) t

def hpos (t : ℕ) (i : Fin k) : ℤ := (cfg tm x t).workTapePos i + O

def ctlVals (t : ℕ) : List ℕ :=
  t :: (cfg tm x t).inputPos.val :: (List.finRange k).map fun i => (hpos tm x O t i).toNat

def Pred : Rel k State → List ℕ → Prop
  | .ans, vs => vs = [] ∧ ∃ t, (cfg tm x t).state = none ∧ (cfg tm x t).output = [true]
  | .succ, vs => ∃ a, vs = [a, a + 1]
  | .neq, vs => ∃ a b, vs = [a, b] ∧ a ≠ b
  | .inSym s, vs => ∃ j, vs = [j] ∧ j ≤ x.length + 1 ∧ inputAt x j = s
  | .moveIn d, vs => ∃ j, vs = [j, moveInputPosNat x.length j d] ∧ j ≤ x.length + 1
  | .ctl q o, vs => ∃ t, vs = ctlVals tm x O t ∧ (cfg tm x t).state = q ∧
      outAbs (cfg tm x t).output = o ∧ ∀ i, 0 ≤ hpos tm x O t i
  | .cell i s, vs => ∃ t p, vs = [t, p] ∧ (cfg tm x t).workTapes i ((p : ℤ) - O) = s

def M : Interp := model m rnum (Pred tm x O)

theorem cfg_succ (t : ℕ) : cfg tm x (t + 1) = tm.step (cfg tm x t) := by
  simp only [cfg, MultiTapeTM.runFrom, Function.iterate_succ_apply']

theorem cfg_zero : cfg tm x 0 = tm.initCfg x := rfl

theorem ctlBs_map (f : ℕ → ℕ) :
    (ctlBs k).map f = f 0 :: f 2 :: (List.finRange k).map fun i : Fin k => f (hB i.val) := by
  simp only [ctlBs, List.map_cons, List.map_map]; rfl

section Sound

variable {tm x m O}
variable (hm : 0 < m) {θ : Subst} (hθ : IsWSubst 0 w0 θ)
include hm hθ

local notation "V" => val (NB k) m θ

theorem rel_pred {R : Rel k State} {bs : List ℕ}
    (h : AtomHolds w0 (M tm x m O) θ (relA k State m R bs)) : Pred tm x O R (bs.map V) :=
  model_rel hm rnum_injective hθ h

omit hm in
theorem head_mem {R : Rel k State} {bs : List ℕ} {body : List Atom}
    (h : Pred tm x O R (bs.map V)) :
    (mkRule k State m R bs body).headArgs.map θ ∈ M tm x m O (mkRule k State m R bs body).head :=
  model_mem hθ h


theorem ctl_pred {q : Option State} {o : OA}
    (h : AtomHolds w0 (M tm x m O) θ (relA k State m (.ctl q o) (ctlBs k))) :
    ∃ t, V 0 = t ∧ V 2 = (cfg tm x t).inputPos.val ∧
      (∀ i : Fin k, V (hB i) = (hpos tm x O t i).toNat ∧ 0 ≤ hpos tm x O t i) ∧
      (cfg tm x t).state = q ∧ outAbs (cfg tm x t).output = o := by
  obtain ⟨t, hvs, hq, ho, hpos⟩ := rel_pred hm hθ h
  rw [ctlBs_map, ctlVals] at hvs
  simp only [List.cons.injEq] at hvs
  obtain ⟨h0, h2, hl⟩ := hvs
  exact ⟨t, h0, h2, fun i => ⟨by simpa using List.map_inj_left.mp hl i (List.mem_finRange i),
    hpos i⟩, hq, ho⟩

/-- Shape of the body of a transition rule. -/
theorem trans_sound (d : TData k State)
    (hbody : ∀ φ ∈ transBody tm m d, AtomHolds w0 (M tm x m O) θ φ) :
    ∃ t, V 0 = t ∧ V 1 = t + 1 ∧ V 2 = (cfg tm x t).inputPos.val ∧
      (∀ i : Fin k, V (hB i) = (hpos tm x O t i).toNat ∧ 0 ≤ hpos tm x O t i) ∧
      (cfg tm x t).state = some d.1 ∧ outAbs (cfg tm x t).output = d.2.2.2 ∧
      cfg tm x (t + 1) = (d.act tm).apply (cfg tm x t) ∧
      V 3 = moveInputPosNat x.length (V 2) (d.act tm).inputTape ∧
      (∀ i, dir (d.act tm) i = 1 → V (h'B k i) = V (hB i) + 1) ∧
      (∀ i, dir (d.act tm) i = -1 → V (hB i) = V (h'B k i) + 1) := by
  obtain ⟨q, s0, sw, o⟩ := d
  obtain ⟨t, h0, h2, hh, hq, ho⟩ := ctl_pred hm hθ
    (hbody (relA k State m (.ctl (some q) o) (ctlBs k)) (by simp [transBody]))
  obtain ⟨a, ha⟩ := rel_pred hm hθ (hbody (relA k State m .succ [0, 1]) (by simp [transBody]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
  obtain ⟨j, hj, hjle, hjs⟩ := rel_pred hm hθ (hbody (relA k State m (.inSym s0) [2])
    (by simp [transBody]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hj
  have hcell : ∀ i : Fin k, (cfg tm x t).workTapeSymbols i = sw i := by
    intro i
    obtain ⟨t', p, hp, hs⟩ := rel_pred hm hθ (hbody (relA k State m (.cell i (sw i)) [0, hB i])
      (by simp [transBody]))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [← hp1, h0] at hs
    rw [← hp2, (hh i).1, Int.toNat_of_nonneg (hh i).2, hpos, add_sub_cancel_right] at hs
    exact hs
  have hin : (cfg tm x t).inputSymbol = s0 := by
    rw [Cfg.inputSymbol_eq_inputAt, ← h2, hj, hjs]
  have hact : tm.tr q (cfg tm x t).inputSymbol (cfg tm x t).workTapeSymbols =
      TData.act tm (q, s0, sw, o) := by
    rw [hin, funext hcell]; rfl
  obtain ⟨j', hj', hj'le⟩ := rel_pred hm hθ
    (hbody (relA k State m (.moveIn (TData.act tm (q, s0, sw, o)).inputTape) [2, 3])
    (by simp [transBody]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hj'
  refine ⟨t, h0, ?_, h2, hh, hq, ho, ?_, ?_, ?_, ?_⟩
  · rw [← h0, ha.1, ha.2]
  · rw [cfg_succ, MultiTapeTM.step_of_state hq, hact]
  · rw [hj'.1, hj'.2]
  · intro i hdi
    obtain ⟨b, hb⟩ := rel_pred hm hθ (hbody (relA k State m .succ [hB i, h'B k i]) (by
      simp only [transBody, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inr ⟨i, by simp [moveAtoms, hdi]⟩))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
    rw [hb.1, hb.2]
  · intro i hdi
    have hne : dir (TData.act tm (q, s0, sw, o)) i ≠ 1 := by rw [hdi]; decide
    obtain ⟨b, hb⟩ := rel_pred hm hθ (hbody (relA k State m .succ [h'B k i, hB i]) (by
      simp only [transBody, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inr ⟨i, by simp [moveAtoms, hdi, hne]⟩))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
    rw [hb.1, hb.2]

end Sound

/-! ### Arithmetic of the successor rules -/

theorem testBit_two_pow_sub_one' (j i : ℕ) : (2 ^ j - 1).testBit i = decide (i < j) :=
  Nat.testBit_two_pow_sub_one j i

theorem succ_of_bits {m j u v : ℕ} (hj : j < m) (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h0 : ∀ i < j, u.testBit i = true) (h0j : u.testBit j = false)
    (h1 : ∀ i < j, v.testBit i = false) (h1j : v.testBit j = true)
    (hhi : ∀ i, j < i → i < m → v.testBit i = u.testBit i) : v = u + 1 := by
  have hlow_u : u % 2 ^ (j + 1) = 2 ^ j - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, testBit_two_pow_sub_one']
    by_cases hij : i < j
    · simp [hij, h0 i hij, show i < j + 1 by omega]
    · by_cases hij' : i = j
      · subst hij'; simp [h0j]
      · simp [hij, show ¬ i < j + 1 by omega]
  have hlow_v : v % 2 ^ (j + 1) = 2 ^ j := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hij : i < j
    · simp [hij, h1 i hij, show i < j + 1 by omega, show j ≠ i by omega]
    · by_cases hij' : i = j
      · subst hij'; simp [h1j]
      · simp [show ¬ i < j + 1 by omega, show j ≠ i by omega]
  have hhigh : v / 2 ^ (j + 1) = u / 2 ^ (j + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i + (j + 1) < m
    · exact hhi _ (by omega) hi
    · rw [Nat.testBit_eq_false_of_lt (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_eq_false_of_lt (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have eu := Nat.mod_add_div u (2 ^ (j + 1))
  have ev := Nat.mod_add_div v (2 ^ (j + 1))
  rw [hlow_u] at eu
  rw [hlow_v, hhigh] at ev
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

end

end FCProof.Lower
