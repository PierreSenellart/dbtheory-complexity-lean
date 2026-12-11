import Problem

/-! Generic facts about running TM2 machines. -/

namespace ProofTM
open Turing

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The configuration after `n` steps (`none` if halted strictly before). -/
def run (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : TM2.Cfg Γ Λ σ) : Option (TM2.Cfg Γ Λ σ) :=
  (flip Option.bind (TM2.step M))^[n] (some c)

variable {M : Λ → TM2.Stmt Γ Λ σ}

@[simp] theorem run_zero (c : TM2.Cfg Γ Λ σ) : run M 0 c = some c := rfl

theorem run_succ_of_step {c c' : TM2.Cfg Γ Λ σ} {n : ℕ} (h : TM2.step M c = some c') :
    run M (n + 1) c = run M n c' := by
  simp only [run, Function.iterate_succ_apply]
  simp [flip, h]

theorem run_one_of_step {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') :
    run M 1 c = some c' := by
  rw [run_succ_of_step h]; rfl

theorem run_add {c c' : TM2.Cfg Γ Λ σ} {n : ℕ} (m : ℕ) (h : run M n c = some c') :
    run M (n + m) c = run M m c' := by
  simp only [run] at *
  rw [Nat.add_comm, Function.iterate_add_apply, h]

theorem run_trans {c c' c'' : TM2.Cfg Γ Λ σ} {n m : ℕ} (h : run M n c = some c')
    (h' : run M m c' = some c'') : run M (n + m) c = some c'' := by
  rw [run_add m h, h']

theorem run_halted {c : TM2.Cfg Γ Λ σ} (hc : c.l = none) (n : ℕ) : run M (n + 1) c = none := by
  obtain ⟨l, v, S⟩ := c
  simp only at hc
  subst hc
  simp only [run, Function.iterate_succ_apply]
  have : flip Option.bind (TM2.step M) (some ⟨none, v, S⟩) = none := by
    simp [flip, TM2.step]
  rw [this]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem run_none_of_le {c c' : TM2.Cfg Γ Λ σ} {n m : ℕ} (h : run M n c = some c')
    (hc : c'.l = none) (hm : n < m) : run M m c = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [show n + k + 1 = n + (k + 1) by omega, run_add _ h, run_halted hc]

/-- Determinism: if the machine is at a halted configuration at time `T`, every configuration
reached at time `t` is either the halted one (`t = T`) or a running one with `t < T`. -/
theorem lt_of_run_not_halted {c c' c'' : TM2.Cfg Γ Λ σ} {T t : ℕ} (hT : run M T c = some c')
    (hc' : c'.l = none) (ht : run M t c = some c'') (hc'' : c''.l ≠ none) : t < T := by
  by_contra hlt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with h | h
  · rw [run_none_of_le hT hc' h] at ht; cases ht
  · subst h; rw [hT] at ht; cases ht; exact hc'' hc'

end

theorem runAt_eq (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (t : ℕ) :
    Problem.runAt tm x t = run tm.m t (initList tm x) := rfl

/-- Build a `TM2OutputsInTime` from a run. -/
def outputsInTime_of_run (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁))
    (T m : ℕ) (h : run tm.m T (initList tm x) = some (haltList tm out)) (hT : T ≤ m) :
    TM2OutputsInTime tm x (some out) m :=
  ⟨⟨T, h⟩, hT⟩

theorem outputsInTime_of_run' {tm : FinTM2} {x : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)}
    {T bound : ℕ} (c0 c1 : tm.Cfg) (h0 : initList tm x = c0) (h1 : haltList tm out = c1)
    (h : run tm.m T c0 = some c1) (hT : T ≤ bound) :
    Nonempty (TM2OutputsInTime tm x (some out) bound) := by
  subst h0 h1; exact ⟨⟨⟨T, h⟩, hT⟩⟩

theorem map_eq_self_of {α : Type} (f : α → α) (hf : ∀ x, f x = x) (l : List α) : l.map f = l := by
  induction l <;> simp_all

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [∀ k, Inhabited (Γ k)]

/-- Push `(f s)[i], (f s)[i+1], …` (at most `m` of them) onto stack `k`, then continue. -/
def pushFrom (k : K) (f : σ → List (Γ k)) (i : ℕ) : ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | m + 1, q => TM2.Stmt.branch (fun s => decide (i < (f s).length))
      (TM2.Stmt.push k (fun s => (f s).getD i default) (pushFrom k f (i + 1) m q)) q

theorem stepAux_pushFrom (k : K) (f : σ → List (Γ k)) (i m : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (h : (f v).length ≤ i + m) :
    TM2.stepAux (pushFrom k f i m q) v S =
      TM2.stepAux q v (Function.update S k (((f v).drop i).reverse ++ S k)) := by
  induction m generalizing i S with
  | zero =>
    simp only [pushFrom]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ m ih =>
    simp only [pushFrom, TM2.stepAux]
    by_cases hi : i < (f v).length
    · simp only [hi, decide_true, cond_true]
      rw [ih (i + 1) _ (by omega)]
      congr 1
      rw [Function.update_idem, Function.update_self]
      congr 1
      have e : List.drop i (f v) = (f v)[i] :: List.drop (i + 1) (f v) :=
        List.drop_eq_getElem_cons hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      conv_rhs => rw [e]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp only [hi, decide_false, cond_false]
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
end

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- A statement never pops from stack `k`. -/
def OnlyPushes (k : K) : TM2.Stmt Γ Λ σ → Prop
  | .push _ _ q => OnlyPushes k q
  | .peek _ _ q => OnlyPushes k q
  | .pop k' _ q => k' ≠ k ∧ OnlyPushes k q
  | .load _ q => OnlyPushes k q
  | .branch _ q₁ q₂ => OnlyPushes k q₁ ∧ OnlyPushes k q₂
  | .goto _ => True
  | .halt => True

theorem stepAux_onlyPushes (k : K) (q : TM2.Stmt Γ Λ σ) (hq : OnlyPushes k q) (v : σ)
    (S : ∀ k, List (Γ k)) : ∃ L, (TM2.stepAux q v S).stk k = L ++ S k := by
  induction q generalizing v S with
  | push k' f q ih =>
    obtain ⟨L, hL⟩ := ih hq _ _
    simp only [TM2.stepAux]
    rw [hL]
    by_cases hk : k = k'
    · subst hk; exact ⟨L ++ [f v], by simp⟩
    · exact ⟨L, by rw [Function.update_of_ne hk]⟩
  | peek k' f q ih => exact ih hq _ _
  | pop k' f q ih =>
    obtain ⟨L, hL⟩ := ih hq.2 _ _
    simp only [TM2.stepAux]
    rw [hL, Function.update_of_ne (Ne.symm hq.1)]
    exact ⟨L, rfl⟩
  | load a q ih => exact ih hq _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases p v
    · exact ih₂ hq.2 _ _
    · exact ih₁ hq.1 _ _
  | goto l => exact ⟨[], rfl⟩
  | halt => exact ⟨[], rfl⟩

theorem onlyPushes_pushFrom [∀ k, Inhabited (Γ k)] (k k' : K) (f : σ → List (Γ k')) (i m : ℕ)
    (q : TM2.Stmt Γ Λ σ) (hq : OnlyPushes k q) : OnlyPushes k (pushFrom k' f i m q) := by
  induction m generalizing i with
  | zero => exact hq
  | succ m ih => exact ⟨ih _, hq⟩

theorem step_onlyPushes (M : Λ → TM2.Stmt Γ Λ σ) (k : K) (hM : ∀ l, OnlyPushes k (M l))
    {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') : ∃ L, c'.stk k = L ++ c.stk k := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact stepAux_onlyPushes k _ (hM l) v S

theorem run_succ_eq (M : Λ → TM2.Stmt Γ Λ σ) (t : ℕ) (c : TM2.Cfg Γ Λ σ) :
    run M (t + 1) c = (run M t c).bind (TM2.step M) := by
  simp only [run, Function.iterate_succ_apply']
  rfl
end

theorem splitOn_none_append (xs : List Bool) (rest : List (Option Bool)) :
    (xs.map some ++ none :: rest).splitOn none = xs.map some :: rest.splitOn none := by
  simp only [List.splitOn]
  refine List.splitOnP_append_cons_of_forall_mem ?_ none (by simp) rest
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  rfl

theorem reduceOption_map_some (l : List Bool) : (l.map some).reduceOption = l := by
  induction l <;> simp_all [List.reduceOption]

theorem outputItems_two (l1 l2 : List Bool) :
    Problem.outputItems (l1.map some ++ none :: (l2.map some ++ [none])) = [l1, l2] := by
  simp only [Problem.outputItems]
  rw [splitOn_none_append, splitOn_none_append]
  simp [List.splitOn, reduceOption_map_some]

theorem outputItems_nil : Problem.outputItems [] = [] := by
  simp [Problem.outputItems, List.splitOn]

theorem enum_conditions (M : TM2ComputableAux (Option Bool) (Option Bool))
    (x : List (M.tm.Γ M.tm.k₀)) (P : ℕ)
    (hpush : ∀ l, OnlyPushes (Γ := M.tm.Γ) (σ := M.tm.σ) M.tm.k₁ (M.tm.m l))
    (T : ℕ) (cT : M.tm.Cfg) (hT : Problem.runAt M.tm x T = some cT) (hhalt : Problem.IsHalted cT)
    (hTP : T ≤ P) :
    (∀ t c c', Problem.runAt M.tm x t = some c → Problem.runAt M.tm x (t + 1) = some c' →
      Problem.outputWord c <+: Problem.outputWord c') ∧
    (∀ t c, Problem.runAt M.tm x t = some c → ¬ Problem.IsHalted c →
      ∃ t' c', t < t' ∧ t' ≤ t + P ∧ Problem.runAt M.tm x t' = some c' ∧
        (Problem.IsHalted c' ∨ (Problem.itemsAt M c).length < (Problem.itemsAt M c').length)) := by
  constructor
  · intro t c c' ht ht1
    have e3 := (run_succ_eq M.tm.m t (initList M.tm x)).symm.trans ht1
    obtain ⟨a, ha, hstep⟩ := Option.bind_eq_some_iff.1 e3
    have hac : a = c := Option.some.inj (ha.symm.trans ht)
    subst hac
    obtain ⟨L, hL⟩ := step_onlyPushes M.tm.m M.tm.k₁ hpush (c := a) (c' := c') hstep
    simp only [Problem.outputWord]
    rw [show (show TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ from c') = c' from rfl, hL]
    simp
  · intro t c ht hnh
    refine ⟨T, cT, ?_, by omega, hT, Or.inl hhalt⟩
    exact lt_of_run_not_halted (M := M.tm.m) hT hhalt ht hnh

theorem outputsInTime_mono {tm : FinTM2} {x : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (h : Nonempty (TM2OutputsInTime tm x o m)) (hm : m ≤ m') :
    Nonempty (TM2OutputsInTime tm x o m') := by
  obtain ⟨⟨e, he⟩⟩ := h
  exact ⟨⟨e, he.trans hm⟩⟩

end ProofTM
