import Proof.Complete

/-!
# Correctness of the reduction

For a machine `tm`, an input `x` and a number of bits `m` satisfying `Fit`, the full-ded
`theDed tm x m` is uniformly one-bounded exactly when the machine halts with output `[true]`
within `2 ^ m` steps (`isYes_theDed_iff`).
-/

namespace Proof

open Problem Turing

variable {k : ℕ} {State : Type} [Fintype State]

section Lemmas

theorem bit_two_pow {m i : ℕ} (hi : i < m) : bit (2 ^ m) i = 0 := by
  rw [← bit_mod hi, Nat.mod_self, bit_zero_left]

theorem bit_decC_succ {m z i : ℕ} (hz : z < 2 ^ m) (hi : i < m) :
    bit (decC (2 ^ m) z + 1) i = bit z i := by
  unfold decC
  split_ifs with h
  · rw [h, Nat.sub_add_cancel (Nat.one_le_two_pow), bit_two_pow hi, bit_zero_left]
  · rw [Nat.sub_add_cancel (by omega)]

theorem bit_succ_incC {m z i : ℕ} (hi : i < m) :
    bit (z + 1) i = bit (incC (2 ^ m) z) i := by
  unfold incC
  split_ifs with h
  · rw [h, bit_two_pow hi, bit_zero_left]
  · rfl

theorem decC_lt {N z : ℕ} (hz : z < N) : decC N z < N := by unfold decC; split_ifs <;> omega

theorem incC_lt {N z : ℕ} (hz : z < N) : incC N z < N := by unfold incC; split_ifs <;> omega

theorem gtb_zero_left {K m : ℕ} : gtb 0 K m = 0 := by simp [gtb]

theorem carry_eq_zero {τ m : ℕ} (h : τ + 1 < 2 ^ m) : carry τ m = 0 := by
  rw [carry_top (by omega)]; simp; omega

theorem trueFact_inj {tm : MultiTapeTM k Bool State} {x : List Bool} {m τ z τ' z' : ℕ}
    (hτ : τ < 2 ^ m) (hz : z < 2 ^ m) (hτ' : τ' < 2 ^ m) (hz' : z' < 2 ^ m)
    (h : trueFact tm x m τ z = trueFact tm x m τ' z') : τ = τ' ∧ z = z' := by
  simp only [trueFact, colFact, GAtom.mk.injEq, true_and] at h
  have h1 := List.append_inj h (by simp [length_bitsL])
  have h2 := List.append_inj h1.1 (by simp [length_bitsL])
  exact ⟨bitsL_inj hτ hτ' h2.1, bitsL_inj hz hz' h2.2⟩

end Lemmas

section DBFacts

variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem base_mem_DB {g : GAtom} (h : g ∈ baseTab) : g ∈ (DB tm x m).toFinset := by
  simp [DB, constTab, h]

theorem fin_mem_DB (u c : ColVal k State) {g : GAtom} (h : g ∈ finRowsOf tm.q₀ u c) :
    g ∈ (DB tm x m).toFinset := by
  simp only [DB, constTab, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inl (Or.inr (finRow_mem u c h)))

theorem upd_mem_DB (vin : ColVal k State) (vs : Fin k → ColVal k State) (vL vC vR : ColVal k State)
    (h1 : vin.inHead = true) (h2 : ∀ j, (vs j).heads j = true) :
    updFact tm vin vs vL vC vR ∈ (DB tm x m).toFinset := by
  simp only [DB, constTab, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inr (mem_updTab.mpr ⟨vin, vs, vL, vC, vR, h1, h2, rfl⟩))

theorem init_mem_DB {z : ℕ} (hz : z ≤ bnd x) : trueFact tm x m 0 z ∈ (DB tm x m).toFinset := by
  simp only [DB, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
  exact Or.inr (mem_initCols.mpr ⟨z, hz, rfl⟩)

end DBFacts

section Assignments

variable (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ)

/-- The columns at time `τ`. -/
noncomputable def cols (τ z : ℕ) : ColVal k State := colOf (half m) (run tm x τ) z

/-- The column of the input head at time `τ`. -/
noncomputable def hinOf (τ : ℕ) : ℕ := (run tm x τ).inputPos.val

/-- The column of work head `j` at time `τ`. -/
noncomputable def hsOf (τ : ℕ) (j : Fin k) : ℕ := colIdx (half m) ((run tm x τ).workTapePos j)

/-- The new value of column `z` from the columns `zL`, `z`, `zR` at time `τ`. -/
noncomputable def updAt (τ zL z zR : ℕ) : ColVal k State :=
  upd tm (cols tm x m τ (hinOf tm x τ)) (fun j => cols tm x m τ (hsOf tm x m τ j))
    (cols tm x m τ zL) (cols tm x m τ z) (cols tm x m τ zR)

/-- The assignment of a step at time `τ`, column `z` (mode `0`), of an initial blank column `z`
(mode `1`), or of acceptance at time `τ` (mode `2`). -/
noncomputable def asg (M τ z : ℕ) : Asg k :=
  let zs := if M = 0 then z else 1
  let zL := if M = 0 then decC (2 ^ m) z else 0
  let zR := if M = 0 then incC (2 ^ m) z else 2
  { M := M, τ := τ, zs := zs, zL := zL, zR := zR, hin := hinOf tm x τ,
    zf := if M = 1 then z else 0, τd := if M = 0 then τ + 1 else 0,
    zd := if M = 0 then z else if M = 1 then z else 0, B := bnd x, hs := hsOf tm x m τ,
    u := code (updAt tm x m τ zL zs zR),
    vOut := if M = 0 then code (updAt tm x m τ zL zs zR) else if M = 1 then
      code (blankCol (k := k) tm.q₀) else accCode k State,
    vL := code (cols tm x m τ zL), vC := code (cols tm x m τ zs), vR := code (cols tm x m τ zR),
    vin := code (cols tm x m τ (hinOf tm x τ)), vs := fun j => code (cols tm x m τ (hsOf tm x m τ j)) }

end Assignments

section Main

variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem inHead_hinOf (τ : ℕ) : (cols tm x m τ (hinOf tm x τ)).inHead = true := by
  simp [cols, hinOf, colOf]

theorem heads_hsOf (hF : Fit tm x m) (τ : ℕ) (j : Fin k) :
    (cols tm x m τ (hsOf tm x m τ j)).heads j = true := by
  have := hF.pos_le τ j
  simp only [cols, hsOf, colOf]
  exact decide_eq_true (posOf_colIdx (by omega)).symm

theorem hinOf_lt (hF : Fit tm x m) (τ : ℕ) : hinOf tm x τ < 2 ^ m := by
  have := (run tm x τ).inputPos.isLt
  have := hF.bnd_lt
  have := half_le hF.one_le
  unfold hinOf bnd at *
  omega

theorem hsOf_lt (hF : Fit tm x m) (τ : ℕ) (j : Fin k) : hsOf tm x m τ j < 2 ^ m := by
  have := hF.pos_le τ j
  rw [two_pow_eq hF.one_le]
  exact colIdx_lt (by omega)

/-- The facts of the assignment are in every model containing the database and the facts of
the run at time `τ`. -/
theorem asg_lhs (hF : Fit tm x m) (Mo : Database) (hD : (DB tm x m).toFinset ⊆ Mo) {M τ z : ℕ}
    (hM : M ≤ 2) (hcols : ∀ z < 2 ^ m, (M = 1 → z ≤ bnd x) → trueFact tm x m τ z ∈ Mo)
    (hz : z < 2 ^ m) (h1 : M = 1 → bnd x < z ∧ τ = 0) (h0 : M = 0 → τ + 1 < 2 ^ m)
    (h2 : M = 2 → Accepting (cols tm x m τ 1)) :
    ∀ l ∈ lhsAtoms k m (bnd x), l.subst (asg tm x m M τ z).σ ∈ Mo := by
  have hBm : bnd x < 2 ^ m := by have := hF.bnd_lt; have := half_le hF.one_le; omega
  have hB3 : 3 ≤ bnd x := by unfold bnd; omega
  have hzs : (asg tm x m M τ z).zs < 2 ^ m := by simp only [asg]; split_ifs <;> omega
  have hzL : (asg tm x m M τ z).zL < 2 ^ m := by
    simp only [asg]; split_ifs
    · exact decC_lt hz
    · omega
  have hzR : (asg tm x m M τ z).zR < 2 ^ m := by
    simp only [asg]; split_ifs
    · exact incC_lt hz
    · omega
  have hpos : 0 < half m := by unfold half; positivity
  apply lhs_mem (asg tm x m M τ z) Mo (fun g hg => hD (base_mem_DB hg))
    (hcols _ hzL (fun h => by simp [asg, h])) (hcols _ hzs (fun h => by simp [asg, h]; omega))
    (hcols _ hzR (fun h => by simp [asg, h]; omega))
    (hcols _ (hinOf_lt hF τ) (fun h => by
      obtain ⟨-, rfl⟩ := h1 h
      simp [asg, hinOf, run_zero, MultiTapeNTM.initCfg, Cfg.init]; omega))
    (fun j => hcols _ (hsOf_lt hF τ j) (fun h => by
      obtain ⟨-, rfl⟩ := h1 h
      simp [asg, hsOf, run_zero, MultiTapeNTM.initCfg, Cfg.init, colIdx]))
  · intro i hi
    try simp only [asg]
    split_ifs
    · exact bit_decC_succ hz hi
    · rfl
  · intro i hi
    try simp only [asg]
    split_ifs
    · exact bit_succ_incC hi
    · rfl
  · exact hD (upd_mem_DB _ _ _ _ _ (inHead_hinOf τ) (heads_hsOf hF τ))
  · -- FIN
    apply hD
    apply fin_mem_DB (updAt tm x m τ (asg tm x m M τ z).zL (asg tm x m M τ z).zs
      (asg tm x m M τ z).zR) (cols tm x m τ (asg tm x m M τ z).zs)
    simp only [finRowsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    interval_cases M
    · left; left
      simp only [asg, if_true, gtb_zero_left]; rfl
    · left; right; right
      have : gtb z (bnd x) m = 1 := by rw [gtb_top hz hBm, if_pos (h1 rfl).1]
      simp only [asg, show (1 : ℕ) ≠ 0 by omega, if_false, if_true, this]
    · right
      have hacc := h2 rfl
      simp [asg, gtb_zero_left, hacc]
  · -- CO
    apply hD
    apply base_mem_DB
    apply mem_baseTab_coFact hM (carry_le_one _ _)
    intro hM0
    exact carry_eq_zero (h0 hM0)
  · exact hM
  · intro i hi
    show bit (if M = 0 then τ + 1 else 0) i = if M = 0 then bit (τ + 1) i else 0
    split_ifs <;> simp [bit_zero_left]
  · intro i hi
    show bit (if M = 0 then z else if M = 1 then z else 0) i =
      if M = 0 then bit (if M = 0 then z else 1) i else
        if M = 1 then bit (if M = 1 then z else 0) i else 0
    split_ifs <;> simp_all [bit_zero_left]

theorem updAt_eq (hF : Fit tm x m) {τ z : ℕ} (hz : z < 2 ^ m) :
    updAt tm x m τ (decC (2 ^ m) z) z (incC (2 ^ m) z) = cols tm x m (τ + 1) z := by
  have h2 := two_pow_eq hF.one_le
  unfold updAt cols
  rw [run_succ, h2]
  rw [h2] at hz
  exact (colOf_step tm (half m) (run tm x τ) (by have := hF.bnd_lt; unfold bnd at this; omega)
    (hF.pos_le τ) hz _ _ (inHead_hinOf τ) (heads_hsOf hF τ)).symm

theorem asg_head_step (hF : Fit tm x m) {τ z : ℕ} (hz : z < 2 ^ m) :
    (headAtom k m).subst (asg tm x m 0 τ z).σ = trueFact tm x m (τ + 1) z := by
  rw [head_subst]
  simp only [asg, if_true]
  rw [updAt_eq hF hz]
  rfl

theorem asg_head_init (hF : Fit tm x m) {τ z : ℕ} (hz : z < 2 ^ m) (hzB : bnd x < z) :
    (headAtom k m).subst (asg tm x m 1 τ z).σ = trueFact tm x m 0 z := by
  rw [head_subst, trueFact, colOf_init_big hF hzB hz]
  simp [asg]

theorem asg_head_acc {τ z : ℕ} :
    (headAtom k m).subst (asg tm x m 2 τ z).σ = accAtom k State m := by
  rw [head_subst]
  simp [asg, accAtom]

/-- **Completeness**: every model of the tgd containing the database contains the run. -/
theorem complete (hF : Fit tm x m) (Mo : Database) (hD : (DB tm x m).toFinset ⊆ Mo)
    (hMo : TSat (lhsAtoms k m (bnd x)) (headAtom k m) Mo) :
    ∀ τ < 2 ^ m, ∀ z < 2 ^ m, trueFact tm x m τ z ∈ Mo := by
  intro τ
  induction τ with
  | zero =>
    intro _ z hz
    by_cases hzB : z ≤ bnd x
    · exact hD (init_mem_DB hzB)
    · push Not at hzB
      have hlhs := asg_lhs hF Mo hD (M := 1) (τ := 0) (z := z) (by omega)
        (fun z' _ h => hD (init_mem_DB (h rfl))) hz (fun _ => ⟨hzB, rfl⟩) (by omega) (by omega)
      rw [← asg_head_init hF hz hzB (τ := 0)]
      exact hMo _ hlhs
  | succ τ ih =>
    intro hτ z hz
    have hcols := ih (by omega)
    rw [← asg_head_step hF hz]
    exact hMo _ (asg_lhs hF Mo hD (M := 0) (by omega) (fun z' hz' _ => hcols z' hz') hz
      (by omega) (fun _ => hτ) (by omega))

end Main

end Proof
