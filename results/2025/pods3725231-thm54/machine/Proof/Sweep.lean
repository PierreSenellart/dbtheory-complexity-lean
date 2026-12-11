import Proof.Runs

/-!
# Sweep machines and their timed CEA

A sweep machine has `n` one-bit registers and finitely many controls. In a round, it visits the
registers `1, …, n` in order, carrying one bit of accumulator: at register `j` in control `c`, with
accumulator `a` and register bit `b`, it computes `cell c j a b = (a', b')`. After register `n`,
the control becomes `fin c a'` and the accumulator is reset to `false`.

The timed CEA simulates the machine: clock `0` is reset at every event and forces one time unit
between consecutive events; clock `j` stores register `j`: at the event of register `j`, its
value is `n` when the bit is `1` (it was reset exactly one round before) and more than `n` when
the bit is `0`.
-/

namespace Hard

open Problem

structure Sweep where
  n : ℕ
  C : ℕ
  cell : ℕ → ℕ → Bool → Bool → Bool × Bool
  fin : ℕ → Bool → ℕ
  c0 : ℕ
  cAcc : ℕ

namespace Sweep

variable (M : Sweep)

def bnat (a : Bool) : ℕ := if a then 1 else 0

def st (c k : ℕ) (a : Bool) : ℕ := 2 + ((c * M.n + k) * 2 + bnat a)

def lab (c k : ℕ) (a bit : Bool) : ℕ := 2 + (((c * M.n + k) * 2 + bnat a) * 2 + bnat bit)

def accLab : ℕ := 2 + M.C * M.n * 4

def tInit : Transition := ⟨0, .top, .top, {0}, Finset.range (M.n + 1), 1⟩

def tStart : Transition := ⟨1, .top, .atom 0 .eq M.n 1, {1}, {0}, M.st M.c0 0 false⟩

def cellDst (c k : ℕ) (a' : Bool) : ℕ :=
  if k + 1 < M.n then M.st c (k + 1) a' else M.st (M.fin c a') 0 false

def cellGuard (k : ℕ) (bit : Bool) : ClockCond :=
  .and (.atom 0 .eq 1 1) (.atom (k + 1) (if bit then .eq else .gt) M.n 1)

def cellResets (k : ℕ) (bit' : Bool) : Finset ℕ := if bit' then {0, k + 1} else {0}

def tCell (c k : ℕ) (a bit : Bool) : Transition :=
  ⟨M.st c k a, .top, M.cellGuard k bit, {M.lab c k a bit},
    cellResets k (M.cell c (k + 1) a bit).2, M.cellDst c k (M.cell c (k + 1) a bit).1⟩

def tLoop (r : Finset ℕ) : Transition :=
  ⟨M.st M.cAcc 0 false, .top, .top, {M.accLab}, r, M.st M.cAcc 0 false⟩

def cells : List Transition :=
  (List.range M.C).flatMap fun c => (List.range M.n).flatMap fun k =>
    [false, true].flatMap fun a => [false, true].map fun bit => M.tCell c k a bit

def toInstance : Instance :=
  ⟨2 + M.C * M.n * 2, M.accLab + 1, M.n + 1,
    [M.tInit, M.tStart] ++ M.cells ++ [M.tLoop {0}, M.tLoop ∅], 0, ∅⟩

/-! ### The machine -/

structure Cfg where
  c : ℕ
  k : ℕ
  a : Bool
  b : ℕ → Bool

def step (m : Cfg) : Cfg :=
  if m.k + 1 < M.n then
    ⟨m.c, m.k + 1, (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).1,
      Function.update m.b (m.k + 1) (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2⟩
  else
    ⟨M.fin m.c (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).1, 0, false,
      Function.update m.b (m.k + 1) (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2⟩

def init : Cfg := ⟨M.c0, 0, false, fun _ => false⟩

def traj (s : ℕ) : Cfg := M.step^[s] M.init

def Accepts : Prop := ∃ s, (M.traj s).c = M.cAcc ∧ (M.traj s).k = 0 ∧ (M.traj s).a = false

/-- Well-formedness of a sweep machine. -/
structure WF : Prop where
  one_le_n : 1 ≤ M.n
  c0_lt : M.c0 < M.C
  cAcc_lt : M.cAcc < M.C
  fin_lt : ∀ c, c < M.C → ∀ a, M.fin c a < M.C

variable {M}

theorem traj_succ (s : ℕ) : M.traj (s + 1) = M.step (M.traj s) := by
  simp only [traj, Function.iterate_succ_apply']

theorem traj_lt (hM : M.WF) (s : ℕ) : (M.traj s).c < M.C ∧ (M.traj s).k < M.n := by
  induction s with
  | zero => exact ⟨hM.c0_lt, hM.one_le_n⟩
  | succ s ih =>
    rw [traj_succ]
    unfold step
    split_ifs with h
    · exact ⟨ih.1, h⟩
    · exact ⟨hM.fin_lt _ ih.1 _, hM.one_le_n⟩

/-! ### Arithmetic of states and labels -/

theorem bnat_lt (a : Bool) : bnat a < 2 := by cases a <;> simp [bnat]

theorem bnat_inj {a b : Bool} (h : bnat a = bnat b) : a = b := by
  cases a <;> cases b <;> simp_all [bnat]

theorem two_le_st (c k : ℕ) (a : Bool) : 2 ≤ M.st c k a := by unfold st; omega

theorem st_inj {c k c' k' : ℕ} {a a' : Bool} (hk : k < M.n) (hk' : k' < M.n)
    (h : M.st c k a = M.st c' k' a') : c = c' ∧ k = k' ∧ a = a' := by
  unfold st at h
  have ha := bnat_lt a
  have ha' := bnat_lt a'
  have h1 : c * M.n + k = c' * M.n + k' := by omega
  have h2 : bnat a = bnat a' := by omega
  have hn : 0 < M.n := by omega
  have hc : c = c' := by
    have := Nat.div_add_mod (c * M.n + k) M.n
    have e1 : (c * M.n + k) / M.n = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, zero_add]
    have e2 : (c' * M.n + k') / M.n = c' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk', zero_add]
    rw [← e1, ← e2, h1]
  subst hc
  exact ⟨rfl, by omega, bnat_inj h2⟩

theorem lab_inj {c k c' k' : ℕ} {a a' b b' : Bool} (hk : k < M.n) (hk' : k' < M.n)
    (h : M.lab c k a b = M.lab c' k' a' b') : c = c' ∧ k = k' ∧ a = a' ∧ b = b' := by
  unfold lab at h
  have hb := bnat_lt b
  have hb' := bnat_lt b'
  have h1 : M.st c k a = M.st c' k' a' := by unfold st; omega
  obtain ⟨rfl, rfl, rfl⟩ := st_inj hk hk' h1
  exact ⟨rfl, rfl, rfl, bnat_inj (by omega)⟩

theorem lab_lt {c k : ℕ} {a b : Bool} (hc : c < M.C) (hk : k < M.n) :
    M.lab c k a b < M.accLab := by
  unfold lab accLab
  have ha := bnat_lt a
  have hb := bnat_lt b
  have : c * M.n + k + 1 ≤ M.C * M.n := by
    have : (c + 1) * M.n ≤ M.C * M.n := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at this; omega
  omega

theorem two_le_lab (c k : ℕ) (a b : Bool) : 2 ≤ M.lab c k a b := by unfold lab; omega

theorem mem_cells {τ : Transition} :
    τ ∈ M.cells ↔ ∃ c < M.C, ∃ k < M.n, ∃ a bit, τ = M.tCell c k a bit := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨c, hc, k, hk, a, -, bit, -, rfl⟩
    exact ⟨c, hc, k, hk, a, bit, rfl⟩
  · rintro ⟨c, hc, k, hk, a, bit, rfl⟩
    exact ⟨c, hc, k, hk, a, by cases a <;> simp, bit, by cases bit <;> simp, rfl⟩

theorem mem_trans {τ : Transition} :
    τ ∈ M.toInstance.trans ↔ τ = M.tInit ∨ τ = M.tStart ∨
      (∃ c < M.C, ∃ k < M.n, ∃ a bit, τ = M.tCell c k a bit) ∨
      τ = M.tLoop {0} ∨ τ = M.tLoop ∅ := by
  simp only [toInstance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_cells,
    or_assoc]

/-! ### Synchronous resets and acceptance -/

theorem labels_uniq :
    ∀ τ ∈ M.toInstance.trans, ∀ τ' ∈ M.toInstance.trans, τ.labels = τ'.labels →
      τ.resets ≠ τ'.resets → τ.src = M.st M.cAcc 0 false := by
  intro τ hτ τ' hτ' hl hr
  rw [mem_trans] at hτ hτ'
  have hacc : 2 ≤ M.accLab := by unfold accLab; omega
  rcases hτ with rfl | rfl | ⟨c, hc, k, hk, a, b, rfl⟩ | rfl | rfl <;>
  rcases hτ' with rfl | rfl | ⟨c', hc', k', hk', a', b', rfl⟩ | rfl | rfl <;>
  simp only [tInit, tStart, tCell, tLoop, Finset.singleton_inj, ne_eq, not_true_eq_false]
    at hl hr ⊢
  all_goals first
    | omega
    | (have := two_le_lab (M := M) c k a b; omega)
    | (have := two_le_lab (M := M) c' k' a' b'; omega)
    | (have := lab_lt (M := M) (a := a) (b := b) hc hk; omega)
    | (have := lab_lt (M := M) (a := a') (b := b') hc' hk'; omega)
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := lab_inj hk hk' hl; exact absurd rfl hr)

theorem not_sync_iff :
    ¬ HasSynchronousResets M.toInstance ↔ Reaches M.toInstance (M.st M.cAcc 0 false) := by
  constructor
  · exact reaches_of_not_sync (by
      have := two_le_st (M := M) M.cAcc 0 false; simp only [toInstance]; omega) labels_uniq
  · intro h
    exact not_sync_of_reaches (τA := M.tLoop {0}) (τB := M.tLoop ∅)
      (by rw [mem_trans]; simp) (by rw [mem_trans]; simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [tLoop]) h

/-! ### The invariant of valuations -/

/-- The time since the event of register `j` in the round in progress, after the event of
register `k` (`0` for the last register of the previous round). -/
def dd (n k j : ℕ) : ℕ := if j ≤ k then k - j else n + k - j

variable (M) in
/-- The valuation encodes the registers of `m`. -/
def Inv (m : Cfg) (ν : Valuation) : Prop :=
  ν 0 = some 0 ∧ ∀ j, 1 ≤ j → j ≤ M.n → ∃ v : ℚ, ν j = some v ∧
    (if m.b j = true then v = (dd M.n m.k j : ℚ) else (dd M.n m.k j : ℚ) < v)

theorem step_k (m : Cfg) : (M.step m).k = if m.k + 1 < M.n then m.k + 1 else 0 := by
  unfold step; split_ifs <;> rfl

theorem step_b (m : Cfg) : (M.step m).b =
    Function.update m.b (m.k + 1) (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2 := by
  unfold step; split_ifs <;> rfl

theorem st_step (m : Cfg) : M.st (M.step m).c (M.step m).k (M.step m).a =
    M.cellDst m.c m.k (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).1 := by
  unfold step cellDst; split_ifs <;> rfl

theorem dd_self (n k : ℕ) (hk : k < n) : dd n k (k + 1) = n - 1 := by
  unfold dd; split_ifs <;> omega

theorem dd_next_self (n k : ℕ) (hk : k < n) :
    dd n (if k + 1 < n then k + 1 else 0) (k + 1) = 0 := by
  unfold dd; split_ifs <;> omega

theorem dd_next (n k j : ℕ) (hk : k < n) (hj1 : 1 ≤ j) (hjn : j ≤ n) (hj : j ≠ k + 1) :
    dd n (if k + 1 < n then k + 1 else 0) j = dd n k j + 1 := by
  unfold dd; split_ifs <;> omega

theorem cast_dd_self (n k : ℕ) (hk : k < n) : ((dd n k (k + 1) : ℕ) : ℚ) = (n : ℚ) - 1 := by
  rw [dd_self n k hk, Nat.cast_sub (by omega)]; simp

theorem guard_sat_iff {m : Cfg} {ν : Valuation} (hinv : Inv M m ν) (hk : m.k < M.n)
    (bit : Bool) (δ : ℚ) :
    ClockCond.Sat (ν.add δ) (M.cellGuard m.k bit) ↔ δ = 1 ∧ bit = m.b (m.k + 1) := by
  obtain ⟨h0, hj⟩ := hinv
  obtain ⟨v, hv, hvb⟩ := hj (m.k + 1) (by omega) (by omega)
  rw [cast_dd_self _ _ hk] at hvb
  have hdef : ∀ z ∈ (M.cellGuard m.k bit).clocks, ((ν.add δ) z).isSome := by
    intro z hz
    simp only [cellGuard, ClockCond.clocks, Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h0, hv]
  rw [ClockCond.Sat, and_iff_right hdef]
  simp only [cellGuard, ClockCond.eval, Valuation.add_apply, h0, hv, Option.map_some,
    Option.some.injEq, exists_eq_left', Nat.cast_one, div_one]
  cases bit <;> cases hmb : m.b (m.k + 1) <;> simp only [hmb, Bool.false_eq_true, ↓reduceIte]
    at hvb <;> simp only [Cmp.holds, Bool.false_eq_true, ↓reduceIte, and_true, and_false]
  · constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro rfl; constructor <;> linarith
  · constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; simp at h
  · constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; simp at h
  · constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro rfl; constructor <;> linarith

theorem inv_step {m : Cfg} {ν : Valuation} (hinv : Inv M m ν) (hk : m.k < M.n) :
    Inv M (M.step m)
      (Valuation.reset (cellResets m.k (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2)
        (ν.add 1)) := by
  obtain ⟨h0, hj⟩ := hinv
  refine ⟨by simp [cellResets]; split_ifs <;> simp, fun j hj1 hjn => ?_⟩
  rw [step_k, step_b]
  by_cases hjk : j = m.k + 1
  · subst hjk
    obtain ⟨v, hv, hvb⟩ := hj (m.k + 1) hj1 hjn
    rw [cast_dd_self _ _ hk] at hvb
    have hv0 : 0 ≤ v := by
      have : (1 : ℚ) ≤ M.n := by exact_mod_cast (show 1 ≤ M.n by omega)
      split_ifs at hvb <;> linarith
    rw [dd_next_self _ _ hk]
    simp only [Function.update_self, Valuation.reset_apply, cellResets, Valuation.add_apply,
      hv, Option.map_some, Nat.cast_zero]
    cases (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2
    · simp; linarith
    · simp
  · obtain ⟨v, hv, hvb⟩ := hj j hj1 hjn
    rw [dd_next _ _ _ hk hj1 hjn hjk]
    have hjR : j ∉ cellResets m.k (M.cell m.c (m.k + 1) m.a (m.b (m.k + 1))).2 := by
      unfold cellResets; split_ifs <;> simp <;> omega
    simp only [Function.update_of_ne hjk, Valuation.reset_apply, hjR, ↓reduceIte,
      Valuation.add_apply, hv, Option.map_some, Option.some.injEq, exists_eq_left',
      Nat.cast_add, Nat.cast_one]
    split_ifs at hvb ⊢ <;> linarith

/-! ### Soundness: the automaton only follows the machine -/

theorem accepts_of_reaches (hM : M.WF) (h : Reaches M.toInstance (M.st M.cAcc 0 false)) :
    M.Accepts := by
  obtain ⟨S, i, j, p, ν, τ, hS, ⟨hi, hij, hjn, hp0, hν0, hrun⟩, hq⟩ := h
  let Q : ℕ → Prop := fun l => (p l = 0 ∧ ν l = Valuation.empty) ∨
    (p l = 1 ∧ ∀ z, z ≤ M.n → ν l z = some 0) ∨
    (∃ s, p l = M.st (M.traj s).c (M.traj s).k (M.traj s).a ∧ Inv M (M.traj s) (ν l)) ∨
    M.Accepts
  have hQ : ∀ l, i ≤ l → l ≤ j + 1 → Q l := by
    intro l hil
    induction l, hil using Nat.le_induction with
    | base => intro _; exact Or.inl ⟨hp0, hν0⟩
    | succ l hil ih =>
      intro hl
      obtain ⟨hmem, hsrc, hdst, -, hguard, hnext⟩ := hrun l hil (by omega)
      rcases ih (by omega) with ⟨hp, hν⟩ | ⟨hp, hν⟩ | ⟨s, hp, hinv⟩ | hacc
      · rw [mem_trans] at hmem
        rcases hmem with h | h | ⟨c, hc, k, hk, a, b, h⟩ | h | h <;> rw [h] at hsrc hdst hnext <;>
          simp only [tInit, tStart, tCell, tLoop] at hsrc hdst hnext <;> rw [hp] at hsrc
        · refine Or.inr (Or.inl ⟨hdst.symm, fun z hz => ?_⟩)
          rw [hnext, hν]; simp; omega
        · omega
        · have := two_le_st (M := M) c k a; omega
        · have := two_le_st (M := M) M.cAcc 0 false; omega
        · have := two_le_st (M := M) M.cAcc 0 false; omega
      · rw [mem_trans] at hmem
        rcases hmem with h | h | ⟨c, hc, k, hk, a, b, h⟩ | h | h <;> rw [h] at hsrc hdst hnext hguard <;>
          simp only [tInit, tStart, tCell, tLoop] at hsrc hdst hnext hguard <;> rw [hp] at hsrc
        · omega
        · refine Or.inr (Or.inr (Or.inl ⟨0, ?_, ?_⟩))
          · rw [← hdst]; rfl
          · obtain ⟨-, v, hv, hvn⟩ := hguard
            simp only [Valuation.add_apply, hν 0 (by omega), Option.map_some,
              Option.some.injEq] at hv
            subst hv
            simp only [Cmp.holds, Nat.cast_one, div_one, zero_add] at hvn
            refine ⟨by rw [hnext]; simp, fun z hz1 hzn => ⟨M.n, ?_, ?_⟩⟩
            · rw [hnext]; simp [hν z hzn, hvn]; omega
            · have hd : dd M.n 0 z < M.n := by unfold dd; split_ifs <;> omega
              show (if false = true then _ else _)
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact_mod_cast hd
        · have := two_le_st (M := M) c k a; omega
        · have := two_le_st (M := M) M.cAcc 0 false; omega
        · have := two_le_st (M := M) M.cAcc 0 false; omega
      · have hlt := traj_lt hM s
        rw [mem_trans] at hmem
        rcases hmem with h | h | ⟨c, hc, k, hk, a, b, h⟩ | h | h <;> rw [h] at hsrc hdst hnext hguard <;>
          simp only [tInit, tStart, tCell, tLoop] at hsrc hdst hnext hguard <;> rw [hp] at hsrc
        · have := two_le_st (M := M) (M.traj s).c (M.traj s).k (M.traj s).a; omega
        · have := two_le_st (M := M) (M.traj s).c (M.traj s).k (M.traj s).a; omega
        · obtain ⟨rfl, rfl, rfl⟩ := st_inj hk hlt.2 hsrc
          obtain ⟨hδ, rfl⟩ := (guard_sat_iff hinv hlt.2 b _).mp hguard
          refine Or.inr (Or.inr (Or.inl ⟨s + 1, ?_, ?_⟩))
          · rw [← hdst, traj_succ, st_step]
          · rw [hnext, hδ, traj_succ]; exact inv_step hinv hlt.2
        · obtain ⟨h1, h2, h3⟩ := st_inj (by have := hM.one_le_n; omega) hlt.2 hsrc
          exact Or.inr (Or.inr (Or.inr ⟨s, h1.symm, h2.symm, h3.symm⟩))
        · obtain ⟨h1, h2, h3⟩ := st_inj (by have := hM.one_le_n; omega) hlt.2 hsrc
          exact Or.inr (Or.inr (Or.inr ⟨s, h1.symm, h2.symm, h3.symm⟩))
      · exact Or.inr (Or.inr (Or.inr hacc))
  rcases hQ (j + 1) (by omega) le_rfl with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨s, hp, -⟩ | hacc
  · have := two_le_st (M := M) M.cAcc 0 false; omega
  · have := two_le_st (M := M) M.cAcc 0 false; omega
  · obtain ⟨h1, h2, h3⟩ := st_inj (by have := hM.one_le_n; omega) (traj_lt hM s).2 (hq ▸ hp)
    exact ⟨s, h1.symm, h2.symm, h3.symm⟩
  · exact hacc

/-! ### Completeness: the machine is followed by a run -/

/-- The valuations of a run, given its transitions and time differences, from the empty valuation
at position `1`. -/
def runVal (τ : ℕ → Transition) (δ : ℕ → ℚ) : ℕ → Valuation
  | 0 => Valuation.empty
  | 1 => Valuation.empty
  | k + 2 => Valuation.reset (τ (k + 1)).resets ((runVal τ δ (k + 1)).add (δ (k + 1)))

variable (M) in
/-- The transition of the simulating run at position `k`. -/
def simTrans (k : ℕ) : Transition :=
  if k = 1 then M.tInit else if k = 2 then M.tStart else
    M.tCell (M.traj (k - 3)).c (M.traj (k - 3)).k (M.traj (k - 3)).a
      ((M.traj (k - 3)).b ((M.traj (k - 3)).k + 1))

variable (M) in
/-- The state of the simulating run at position `k`. -/
def simState (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else if k = 2 then 1 else
    M.st (M.traj (k - 3)).c (M.traj (k - 3)).k (M.traj (k - 3)).a

variable (M) in
/-- The stream of the simulating run: events `1` and `2` at times `0` and `n`, then one event per
time unit. -/
def simStream (len : ℕ) : TimedStream :=
  ⟨len, fun _ => ev0, fun k => if k ≤ 1 then 0 else (M.n : ℚ) + ((k - 2 : ℕ) : ℚ)⟩

theorem simStream_valid (hM : M.WF) (len : ℕ) : (M.simStream len).Valid := by
  refine ⟨fun k _ _ => ⟨ev0_valid, ?_⟩, fun k hk1 _ => ?_⟩
  · simp only [simStream]; split_ifs <;> positivity
  · simp only [simStream]
    have : (1 : ℚ) ≤ M.n := by exact_mod_cast hM.one_le_n
    split_ifs with h1 h2 <;> first | omega | positivity |
      (push_cast [show k + 1 - 2 = (k - 2) + 1 by omega]; linarith)

theorem simStream_δt (len k : ℕ) (hk : 3 ≤ k) : (M.simStream len).δt k = 1 := by
  simp only [TimedStream.δt, simStream, show k ≠ 1 by omega, show ¬ k ≤ 1 by omega,
    show ¬ k - 1 ≤ 1 by omega, ↓reduceIte, show k - 2 = (k - 1 - 2) + 1 by omega]
  push_cast; ring

theorem simStream_δt_two (len : ℕ) : (M.simStream len).δt 2 = M.n := by
  simp [TimedStream.δt, simStream]

theorem reaches_of_accepts (hM : M.WF) (h : M.Accepts) :
    Reaches M.toInstance (M.st M.cAcc 0 false) := by
  obtain ⟨s, hc, hk, ha⟩ := h
  let S := M.simStream (s + 2)
  let ν := runVal (M.simTrans) S.δt
  have hν2 : ∀ z, z ≤ M.n → ν 2 z = some 0 := by
    intro z hz
    simp [ν, runVal, simTrans, tInit]; omega
  have hinv : ∀ l, Inv M (M.traj l) (ν (l + 3)) := by
    intro l
    induction l with
    | zero =>
      show Inv M M.init (Valuation.reset M.tStart.resets ((ν 2).add (S.δt 2)))
      rw [simStream_δt_two]
      refine ⟨by simp [tStart], fun z hz1 hzn => ⟨M.n, ?_, ?_⟩⟩
      · simp [tStart, hν2 z hzn]; omega
      · have hd : dd M.n 0 z < M.n := by unfold dd; split_ifs <;> omega
        show (if false = true then _ else _)
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact_mod_cast hd
    | succ l ih =>
      show Inv M (M.traj (l + 1))
        (Valuation.reset (M.simTrans (l + 3)).resets ((ν (l + 3)).add (S.δt (l + 3))))
      rw [simStream_δt _ _ (by omega), traj_succ]
      simp only [simTrans, show l + 3 ≠ 1 by omega, show l + 3 ≠ 2 by omega, ↓reduceIte,
        show l + 3 - 3 = l by omega, tCell]
      exact inv_step ih (traj_lt hM l).2
  refine ⟨S, 1, s + 2, M.simState, ν, M.simTrans, simStream_valid hM _,
    ⟨le_rfl, by omega, le_rfl, rfl, rfl, fun k hk1 hk2 => ?_⟩, ?_⟩
  · have hP : ∀ τ : Transition, τ.pred = .top → Pred.Sat (S.e k) τ.pred := by
      intro τ h; rw [h]; trivial
    have hν : ν (k + 1) = Valuation.reset (M.simTrans k).resets ((ν k).add (S.δt k)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rfl
    refine ⟨?_, ?_, ?_, hP _ ?_, ?_, hν⟩
    · rw [mem_trans]
      unfold simTrans
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have := traj_lt hM (k - 3)
        exact Or.inr (Or.inr (Or.inl ⟨_, this.1, _, this.2, _, _, rfl⟩))
    · unfold simTrans simState
      split_ifs <;> first | omega | rfl
    · unfold simTrans simState
      split_ifs <;> first | omega | rfl | (subst_vars; rfl) |
        (rw [show k + 1 - 3 = (k - 3) + 1 by omega, traj_succ, st_step]; rfl)
    · unfold simTrans; split_ifs <;> rfl
    · unfold simTrans
      split_ifs with h1 h2
      · subst h1; exact ⟨by simp [tInit, ClockCond.clocks], trivial⟩
      · subst h2
        rw [simStream_δt_two]
        refine ⟨by simp [tStart, ClockCond.clocks, hν2 0 (by omega)], ?_⟩
        simp [tStart, ClockCond.eval, hν2 0 (by omega), Cmp.holds]
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        rw [simStream_δt _ _ hk3, show k' + 3 - 3 = k' by omega]
        exact (guard_sat_iff (hinv k') (traj_lt hM k').2 _ 1).mpr ⟨rfl, rfl⟩
  · simp only [simState, show ¬ s + 2 + 1 ≤ 1 by omega, show s + 2 + 1 ≠ 2 by omega,
      ↓reduceIte, show s + 2 + 1 - 3 = s by omega, hc, hk, ha]

theorem reaches_iff_accepts (hM : M.WF) :
    Reaches M.toInstance (M.st M.cAcc 0 false) ↔ M.Accepts :=
  ⟨accepts_of_reaches hM, reaches_of_accepts hM⟩

theorem st_lt {c k : ℕ} (a : Bool) (hc : c < M.C) (hk : k < M.n) :
    M.st c k a < 2 + M.C * M.n * 2 := by
  unfold st
  have := bnat_lt a
  have : c * M.n + k + 1 ≤ M.C * M.n := by
    have : (c + 1) * M.n ≤ M.C * M.n := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at this; omega
  omega

theorem wellFormed (hM : M.WF) : M.toInstance.WellFormed := by
  have hn := hM.one_le_n
  refine ⟨by simp [toInstance], by simp [toInstance], fun τ hτ => ?_⟩
  rw [mem_trans] at hτ
  simp only [toInstance]
  rcases hτ with rfl | rfl | ⟨c, hc, k, hk, a, b, rfl⟩ | rfl | rfl <;>
    dsimp only [tInit, tStart, tCell, tLoop]
  · refine ⟨by omega, by omega, ?_, ?_, ?_, trivial, trivial⟩
    · intro x hx; simp at hx; subst hx; simp [accLab]
    · exact Finset.Subset.refl _
    · simp [tInit, ClockCond.clocks]
  · refine ⟨by omega, st_lt _ hM.c0_lt hn, ?_, ?_, ?_, by simp [tStart, ClockCond.WellFormed],
      trivial⟩
    · intro x hx; simp [tStart] at hx; subst hx; simp [accLab]
    · intro x hx; simp [tStart] at hx; subst hx; simp
    · intro x hx; simp [tStart, ClockCond.clocks] at hx; subst hx; simp
  · refine ⟨st_lt _ hc hk, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [tCell, cellDst]
      split_ifs with h
      · exact st_lt _ hc h
      · exact st_lt _ (hM.fin_lt _ hc _) hn
    · intro x hx; simp [tCell] at hx; subst hx
      simp only [Finset.mem_range]; have := lab_lt (M := M) (a := a) (b := b) hc hk; omega
    · intro x hx; simp only [tCell, cellResets] at hx
      split_ifs at hx <;> simp at hx <;> rcases hx with rfl | rfl <;> simp <;> omega
    · intro x hx; simp [tCell, cellGuard, ClockCond.clocks] at hx
      rcases hx with rfl | rfl <;> simp <;> omega
    · simp [tCell, cellGuard, ClockCond.WellFormed]
  all_goals
    refine ⟨st_lt _ hM.cAcc_lt hn, st_lt _ hM.cAcc_lt hn, ?_, ?_, by simp [tLoop, ClockCond.clocks],
      trivial, trivial⟩
    · intro x hx; simp [tLoop] at hx; subst hx; simp
    · intro x hx; simp [tLoop] at hx; try (subst hx; simp)

end Sweep

end Hard
