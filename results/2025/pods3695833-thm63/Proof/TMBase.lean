import Problem

/-!
# Running multi-stack Turing machines

Generic lemmas about runs of Mathlib's `TM2` machines: runs of a given number of steps,
their composition, halting, write-only output stacks, and the polynomial delay condition
of an enumeration machine that halts in polynomial time.
-/

namespace Proof

open Turing Problem

section Runs

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The machine `M` goes from `c` to `c'` in exactly `t` steps. -/
def Runs (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ) (t : ℕ) : Prop :=
  (flip Option.bind (TM2.step M))^[t] (some c) = some c'

variable {M : Λ → TM2.Stmt Γ Λ σ} {c c' c'' : TM2.Cfg Γ Λ σ} {t t' : ℕ}

theorem Runs.refl : Runs M c c 0 := rfl

theorem Runs.step (h : TM2.step M c = some c') (h' : Runs M c' c'' t) : Runs M c c'' (t + 1) := by
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  simpa [flip, h] using h'

theorem Runs.single (h : TM2.step M c = some c') : Runs M c c' 1 := Runs.step h Runs.refl

theorem Runs.trans (h : Runs M c c' t) (h' : Runs M c' c'' t') : Runs M c c'' (t + t') := by
  unfold Runs at *
  rw [add_comm, Function.iterate_add_apply, h, h']

theorem Runs.of_eq (h : Runs M c c' t) (ht : t = t') : Runs M c c' t' := ht ▸ h

theorem Runs.cast (h : Runs M c c' t) (hc : c' = c'') (ht : t = t') : Runs M c c'' t' :=
  hc ▸ ht ▸ h

theorem iterate_none (t : ℕ) :
    (flip Option.bind (TM2.step M))^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

theorem iterate_halted {v : σ} {S : ∀ k, List (Γ k)} (t : ℕ) :
    (flip Option.bind (TM2.step M))^[t + 1] (some ⟨none, v, S⟩) = none := by
  rw [Function.iterate_succ_apply]
  exact iterate_none t

end Runs

section Lists

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (c : tm.Cfg)
    (hl : c.l = some tm.main) (hv : c.var = tm.initialState) (hs : c.stk tm.k₀ = s)
    (hne : ∀ k, k ≠ tm.k₀ → c.stk k = []) : initList tm s = c := by
  obtain ⟨l, v, S⟩ := c
  simp only at hl hv hs hne
  subst hl hv
  simp only [initList]
  congr 1
  funext k
  by_cases hk : k = tm.k₀
  · subst hk; simp [hs]
  · simp [hk, hne k hk]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (c : tm.Cfg)
    (hl : c.l = none) (hv : c.var = tm.initialState) (hs : c.stk tm.k₁ = s)
    (hne : ∀ k, k ≠ tm.k₁ → c.stk k = []) : haltList tm s = c := by
  obtain ⟨l, v, S⟩ := c
  simp only at hl hv hs hne
  subst hl hv
  simp only [haltList]
  congr 1
  funext k
  by_cases hk : k = tm.k₁
  · subst hk; simp [hs]
  · simp [hk, hne k hk]

end Lists

/-! ### Write-only output -/

section NoPop

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

open TM2.Stmt in
/-- The statement never pops the stack `k₁`. -/
def NoPop (k₁ : K) : TM2.Stmt Γ Λ σ → Prop
  | push _ _ q => NoPop k₁ q
  | peek _ _ q => NoPop k₁ q
  | pop k _ q => k ≠ k₁ ∧ NoPop k₁ q
  | load _ q => NoPop k₁ q
  | branch _ q₁ q₂ => NoPop k₁ q₁ ∧ NoPop k₁ q₂
  | goto _ => True
  | halt => True

theorem stepAux_noPop (k₁ : K) : ∀ (q : TM2.Stmt Γ Λ σ), NoPop k₁ q →
    ∀ (v : σ) (S : ∀ k, List (Γ k)), ∃ w, (TM2.stepAux q v S).stk k₁ = w ++ S k₁
  | .push k f q, hq, v, S => by
    obtain ⟨w, hw⟩ := stepAux_noPop k₁ q hq v (Function.update S k (f v :: S k))
    by_cases hk : k = k₁
    · subst hk
      exact ⟨w ++ [f v], by rw [TM2.stepAux, hw]; simp⟩
    · exact ⟨w, by rw [TM2.stepAux, hw, Function.update_of_ne (Ne.symm hk)]⟩
  | .peek k f q, hq, v, S => by
    obtain ⟨w, hw⟩ := stepAux_noPop k₁ q hq (f v (S k).head?) S
    exact ⟨w, by rw [TM2.stepAux, hw]⟩
  | .pop k f q, hq, v, S => by
    obtain ⟨w, hw⟩ := stepAux_noPop k₁ q hq.2 (f v (S k).head?) (Function.update S k (S k).tail)
    exact ⟨w, by rw [TM2.stepAux, hw, Function.update_of_ne (Ne.symm hq.1)]⟩
  | .load f q, hq, v, S => by
    obtain ⟨w, hw⟩ := stepAux_noPop k₁ q hq (f v) S
    exact ⟨w, by rw [TM2.stepAux, hw]⟩
  | .branch f q₁ q₂, hq, v, S => by
    obtain ⟨w₁, hw₁⟩ := stepAux_noPop k₁ q₁ hq.1 v S
    obtain ⟨w₂, hw₂⟩ := stepAux_noPop k₁ q₂ hq.2 v S
    rw [TM2.stepAux]
    cases f v
    · exact ⟨w₂, hw₂⟩
    · exact ⟨w₁, hw₁⟩
  | .goto f, _, v, S => ⟨[], rfl⟩
  | .halt, _, v, S => ⟨[], rfl⟩

end NoPop

/-! ### Enumeration machines -/

section Enum

theorem runAt_succ (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (t : ℕ) (c : tm.Cfg)
    (h : runAt tm x t = some c) : runAt tm x (t + 1) = tm.step c := by
  unfold runAt at *
  rw [Function.iterate_succ_apply', h]
  rfl

/-- Write-only output, for a machine none of whose statements pops the output stack. -/
theorem outputWord_prefix (tm : FinTM2) (hno : ∀ l, NoPop tm.k₁ (tm.m l))
    (x : List (tm.Γ tm.k₀)) (t : ℕ) (c c' : tm.Cfg) (h : runAt tm x t = some c)
    (h' : runAt tm x (t + 1) = some c') : outputWord c <+: outputWord c' := by
  rw [runAt_succ tm x t c h] at h'
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact absurd h' (by simp [FinTM2.step, TM2.step])
  | some l =>
    simp only [FinTM2.step, TM2.step] at h'
    injection h' with h''
    subst h''
    obtain ⟨w, hw⟩ := stepAux_noPop tm.k₁ (tm.m l) (hno l) v S
    unfold outputWord
    simp only
    rw [hw, List.reverse_append]
    exact List.prefix_append _ _

/-- A machine that halts within `P` steps has delay at most `P`. -/
theorem delay_of_halt (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (T P : ℕ) (ch : tm.Cfg)
    (hT : runAt tm x T = some ch) (hh : IsHalted ch) (hTP : T ≤ P)
    (Q : tm.Cfg → tm.Cfg → Prop) :
    ∀ t c, runAt tm x t = some c → ¬ IsHalted c →
      ∃ t' c', t < t' ∧ t' ≤ t + P ∧ runAt tm x t' = some c' ∧ (IsHalted c' ∨ Q c c') := by
  intro t c hc hnh
  refine ⟨T, ch, ?_, by omega, hT, Or.inl hh⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
  unfold runAt at hc hT
  rw [add_comm, Function.iterate_add_apply, hT] at hc
  obtain ⟨l, v, S⟩ := ch
  unfold IsHalted at hh
  simp only at hh
  subst hh
  cases d with
  | zero =>
    simp only [Function.iterate_zero, id] at hc
    injection hc with hc
    subst hc
    exact hnh rfl
  | succ d =>
    have := iterate_halted (M := tm.m) (v := v) (S := S) d
    simp only [FinTM2.step] at hc
    erw [this] at hc
    exact absurd hc (by simp)

end Enum

end Proof
