import Proof.LowerSoundMain

/-!
# Completeness of the simulation: the facts of the run are derived
-/

namespace FCProof.Lower

open Problem FCProof Turing

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m O : ℕ}

local notation "EE" => FCProof.E (prog tm x m O) w0

/-! ### Firing rules -/

theorem relA_holds_E {f : ℕ → ℕ} {R : Rel k State} {bs : List ℕ} (hbs : ∀ b ∈ bs, b < NB k)
    (hf : ∀ b ∈ bs, f b < 2 ^ m) (h : tw m (bs.map f) ∈ EE (rnum R)) :
    AtomHolds w0 EE (thetaOf (NB k) f) (relA k State m R bs) := by
  refine ⟨?_, fun y _ => (isWSubst_thetaOf (NB k) f).2 y⟩
  show (bargs (NB k) m bs).map (thetaOf (NB k) f) ∈ EE (rnum R)
  rw [bargs_map_thetaOf hbs hf]
  exact h

theorem fire {f : ℕ → ℕ} {R : Rel k State} {bs : List ℕ} {body : List Atom}
    (hρ : mkRule k State m R bs body ∈ rules tm x m O)
    (hbs : ∀ b ∈ bs, b < NB k) (hf : ∀ b ∈ bs, f b < 2 ^ m)
    (hbody : ∀ φ ∈ body, AtomHolds w0 EE (thetaOf (NB k) f) φ) :
    tw m (bs.map f) ∈ EE (rnum R) := by
  have := E_closed (P := prog tm x m O) (w := w0) hρ (isWSubst_thetaOf (NB k) f) hbody
  rw [mkRule, bargs_map_thetaOf hbs hf] at this
  exact this

theorem hB_lt (i : Fin k) : hB i < NB k := by simp [hB, NB]; omega

theorem h'B_lt (i : Fin k) : h'B k i < NB k := by simp [h'B, NB]; omega

theorem ctlBs_lt : ∀ b ∈ ctlBs k, b < NB k := by
  intro b hb
  simp only [ctlBs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
  rcases hb with rfl | rfl | ⟨i, rfl⟩
  · simp [NB]
  · simp [NB]
  · exact hB_lt i

/-! ### Block valuations -/

def bf (t t' ih ih' p : ℕ) (hs hs' : Fin k → ℕ) (b : ℕ) : ℕ :=
  if b = 0 then t else if b = 1 then t' else if b = 2 then ih else if b = 3 then ih'
  else if b = 4 then p
  else if h : b - 5 < k then hs ⟨b - 5, h⟩
  else if h' : b - 5 - k < k then hs' ⟨b - 5 - k, h'⟩ else 0

section bf
variable (t t' ih ih' p : ℕ) (hs hs' : Fin k → ℕ)
@[simp] theorem bf0 : bf t t' ih ih' p hs hs' 0 = t := rfl
@[simp] theorem bf1 : bf t t' ih ih' p hs hs' 1 = t' := rfl
@[simp] theorem bf2 : bf t t' ih ih' p hs hs' 2 = ih := rfl
@[simp] theorem bf3 : bf t t' ih ih' p hs hs' 3 = ih' := rfl
@[simp] theorem bf4 : bf t t' ih ih' p hs hs' 4 = p := rfl
@[simp] theorem bfh (i : Fin k) : bf t t' ih ih' p hs hs' (hB i) = hs i := by
  unfold bf hB
  split_ifs <;> first | omega | (congr 1; ext; simp)
@[simp] theorem bfh' (i : Fin k) : bf t t' ih ih' p hs hs' (h'B k i) = hs' i := by
  unfold bf h'B
  split_ifs <;> first | omega | (congr 1; ext; simp; omega)
end bf

/-! ### Arithmetic -/

theorem eq_of_all_testBit_true {m v : ℕ} (hv : v < 2 ^ m) (h : ∀ i < m, v.testBit i = true) :
    v = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · simp [hi, h i hi]
  · simp only [hi, decide_false]
    exact Nat.testBit_eq_false_of_lt (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem succ_bits {m v : ℕ} (hv : v + 1 < 2 ^ m) :
    ∃ j < m, (∀ i < j, v.testBit i = true) ∧ v.testBit j = false ∧
      (∀ i < j, (v + 1).testBit i = false) ∧ (v + 1).testBit j = true ∧
      (∀ i, j < i → (v + 1).testBit i = v.testBit i) := by
  have hex : ∃ j, j < m ∧ v.testBit j = false := by
    by_contra hcon
    push Not at hcon
    have hall := eq_of_all_testBit_true (m := m) (v := v) (by omega) fun i hi => by
      have := hcon i hi; simpa using this
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [hall, Nat.sub_add_cancel h1] at hv
    omega
  classical
  let j := Nat.find hex
  have hj : j < m ∧ v.testBit j = false := Nat.find_spec hex
  have hlow : ∀ i < j, v.testBit i = true := by
    intro i hi
    have := Nat.find_min hex hi
    simp only [not_and, Bool.not_eq_false] at this
    exact this (by omega)
  have hmod : v % 2 ^ (j + 1) = 2 ^ j - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hij : i < j
    · simp [hij, hlow i hij, show i < j + 1 by omega]
    · by_cases hij' : i = j
      · subst hij'; simp [hj.2]
      · simp [hij, show ¬ i < j + 1 by omega]
  have e := Nat.mod_add_div v (2 ^ (j + 1))
  rw [hmod] at e
  have hpj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hv1 : v + 1 = 2 ^ j + 2 ^ (j + 1) * (v / 2 ^ (j + 1)) := by omega
  have hmod1 : (v + 1) % 2 ^ (j + 1) = 2 ^ j := by
    rw [hv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  have hdiv1 : (v + 1) / 2 ^ (j + 1) = v / 2 ^ (j + 1) := by
    rw [hv1, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), zero_add]
  have hlowbits : ∀ i, i < j + 1 → (v + 1).testBit i = decide (j = i) := by
    intro i hi
    have := Nat.testBit_mod_two_pow (v + 1) (j + 1) i
    rw [hmod1, Nat.testBit_two_pow] at this
    rw [this]; simp [hi]
  refine ⟨j, hj.1, hlow, hj.2, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · rw [hlowbits i (by omega)]; simp; omega
  · rw [hlowbits j (by omega)]; simp
  · have h1 := Nat.testBit_div_two_pow (n := j + 1) (v + 1) (i - (j + 1))
    have h2 := Nat.testBit_div_two_pow (n := j + 1) v (i - (j + 1))
    rw [show i - (j + 1) + (j + 1) = i by omega] at h1 h2
    rw [← h1, ← h2, hdiv1]

theorem exists_testBit_ne {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) (h : u ≠ v) :
    ∃ j < m, u.testBit j ≠ v.testBit j := by
  by_contra hcon
  push Not at hcon
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact hcon i hi
  · rw [Nat.testBit_eq_false_of_lt (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ### Base relations -/

theorem rules_mem_succ {j : ℕ} (hj : j < m) :
    mkRule k State m .succ [0, 1] (succBody0 (NB k) m j ++ succBody1 (NB k) m j) ∈
      rules tm x m O := by
  simp only [rules, List.mem_append, List.mem_singleton]
  left; left; left; left; right
  simp only [succRules, List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

theorem E_succ {v : ℕ} (hv : v + 1 < 2 ^ m) : tw m [v, v + 1] ∈ EE (rnum (Rel.succ : Rel k State)) := by
  obtain ⟨j, hj, hlow, hjb, hlow1, hj1, hhigh⟩ := succ_bits hv
  have := fire (f := bf (k := k) v (v + 1) 0 0 0 (fun _ => 0) (fun _ => 0)) (rules_mem_succ (tm := tm)
    (x := x) (O := O) hj) (by simp [NB]) (by simp; omega) ?_
  · simpa using this
  intro φ hφ
  have h0 : (0 : ℕ) < NB k := by simp [NB]
  have h1 : (1 : ℕ) < NB k := by simp [NB]
  simp only [List.mem_append, succBody0, succBody1, List.mem_map, List.mem_range] at hφ
  rcases hφ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · split_ifs with h1' h2'
    · exact eqBitA_thetaOf h0 (by simp [hlow i h1'])
    · subst h2'; exact eqBitA_thetaOf h0 (by simp [hjb])
    · rw [copyA_holds_iff (isWSubst_thetaOf _ _)]
  · split_ifs with h1' h2'
    · exact eqBitA_thetaOf h1 (by simp [hlow1 i h1'])
    · subst h2'; exact eqBitA_thetaOf h1 (by simp [hj1])
    · rw [copyA_holds_iff (isWSubst_thetaOf _ _), thetaOf_vnum _ h1, thetaOf_vnum _ h0]
      simp [hhigh i (by omega)]

theorem E_neq {u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) (h : u ≠ v) :
    tw m [u, v] ∈ EE (rnum (Rel.neq : Rel k State)) := by
  obtain ⟨j, hj, hne⟩ := exists_testBit_ne hu hv h
  have h0 : (0 : ℕ) < NB k := by simp [NB]
  have h1 : (1 : ℕ) < NB k := by simp [NB]
  have hmem : mkRule k State m .neq [0, 1]
      (trivA (NB k) m 0 ++ trivA (NB k) m 1 ++
        [eqBitA (vnum (NB k) 0 j) (u.testBit j), eqBitA (vnum (NB k) 1 j) (!(u.testBit j))]) ∈
      rules tm x m O := by
    simp only [rules, List.mem_append, List.mem_singleton]
    left; left; left; right
    simp only [neqRules, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨j, hj, u.testBit j, by cases u.testBit j <;> simp, rfl⟩
  have := fire (f := bf (k := k) u v 0 0 0 (fun _ => 0) (fun _ => 0)) hmem (by simp [NB]) (by simp; omega) ?_
  · simpa using this
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (hφ | hφ) | rfl | rfl
  · exact trivA_holds (isWSubst_thetaOf _ _) φ hφ
  · exact trivA_holds (isWSubst_thetaOf _ _) φ hφ
  · exact eqBitA_thetaOf h0 (by simp)
  · exact eqBitA_thetaOf h1 (by simp; cases hu' : u.testBit j <;> simp_all)

theorem E_inSym (hx : x.length + 2 ≤ 2 ^ m) {j : ℕ} (hj : j ≤ x.length + 1) :
    tw m [j] ∈ EE (rnum (Rel.inSym (inputAt x j) : Rel k State)) := by
  have hmem : mkRule k State m (.inSym (inputAt x j)) [2] (constA (NB k) m 2 j) ∈ rules tm x m O := by
    simp only [rules, List.mem_append, List.mem_singleton]
    left; left; left; left; left; left; right
    simp only [inSymRules, List.mem_map, List.mem_range]
    exact ⟨j, by omega, rfl⟩
  have := fire (f := bf (k := k) 0 0 j 0 0 (fun _ => 0) (fun _ => 0)) hmem (by simp [NB]) (by simp; omega)
    (constA_thetaOf (by simp [NB]) (by simp))
  simpa using this

theorem E_moveIn (hx : x.length + 2 ≤ 2 ^ m) {j : ℕ} (hj : j ≤ x.length + 1) (d : SignType) :
    tw m [j, moveInputPosNat x.length j d] ∈ EE (rnum (Rel.moveIn d : Rel k State)) := by
  have hmem : mkRule k State m (.moveIn d) [2, 3]
      (constA (NB k) m 2 j ++ constA (NB k) m 3 (moveInputPosNat x.length j d)) ∈ rules tm x m O := by
    simp only [rules, List.mem_append, List.mem_singleton]
    left; left; left; left; left; right
    simp only [moveInRules, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨d, by rcases dir_cases d with rfl | rfl | rfl <;> simp [allDirs], j, by omega, rfl⟩
  have hle := moveInputPosNat_le x.length j d
  have := fire (f := bf (k := k) 0 0 j (moveInputPosNat x.length j d) 0 (fun _ => 0) (fun _ => 0)) hmem
    (by simp [NB]) (by simp; omega) (by
      intro φ hφ
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact constA_thetaOf (by simp [NB]) (by simp) φ hφ
      · exact constA_thetaOf (by simp [NB]) (by simp) φ hφ)
  simpa using this

end

end FCProof.Lower
