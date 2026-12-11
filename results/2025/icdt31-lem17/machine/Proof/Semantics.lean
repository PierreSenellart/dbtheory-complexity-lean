import Proof.WellFormed

/-!
# Evaluation of the program: how atoms are derived
-/

namespace Proof

open Problem

variable {W : ℕ} {init : List Bool} {cls : List (List (ℕ × Bool))} {D : Database}

/-- Object `x` carries the label `Lab(n, b)`. -/
def HasLab (D : Database) (x n : ℕ) (b : Bool) : Prop := (⟨pLab n b, [x]⟩ : Atom) ∈ D

/-- The assignment sending `X = 0` to `x` and every other variable to `y`. -/
def env (x y : ℕ) : ℕ → ℕ := fun v => if v = 0 then x else y

/-- Some error pattern matches at `x` and a `Next`-successor of `x`. -/
def PatFires (W : ℕ) (cls : List (List (ℕ × Bool))) (D : Database) (x : ℕ) : Prop :=
  ∃ pat ∈ allPats W cls, ∃ y, (⟨pNext, [x, y]⟩ : Atom) ∈ D ∧
    ∀ l ∈ pat, HasLab D (env x y l.1) l.2.1 l.2.2

/-- The labels of `x` show that it is not the initial block. -/
def InitFails (W : ℕ) (init : List Bool) (D : Database) (x : ℕ) : Prop :=
  (∃ j < W, HasLab D x (nCode j) (!init.getD j false)) ∨ (∃ j < W, HasLab D x (nCnt j) true)

theorem pred_of_mem_stage {k : ℕ} {a : Atom} (h : a ∈ stage (prog W init cls) D k) :
    IdbName a.pred := by
  cases k with
  | zero => simp [stage] at h
  | succ k =>
    obtain ⟨r, hr, ν, -, rfl⟩ := h
    exact idbName_of_isIDB ⟨r, hr, rfl⟩

theorem mem_D_of_mem_union {k : ℕ} {a : Atom} (hn : ¬ IdbName a.pred)
    (h : a ∈ (↑D ∪ stage (prog W init cls) D k : Set Atom)) : a ∈ D := by
  rcases h with h | h
  · exact h
  · exact absurd (pred_of_mem_stage h) hn

theorem mem_stage_of_mem_union {k : ℕ} {a : Atom} (hn : a ∉ D)
    (h : a ∈ (↑D ∪ stage (prog W init cls) D k : Set Atom)) : a ∈ stage (prog W init cls) D k := by
  rcases h with h | h
  · exact absurd h hn
  · exact h

@[simp] theorem ground_unary (ν : ℕ → ℕ) (p v : ℕ) :
    ground ν ⟨p, [v]⟩ = ⟨p, [ν v]⟩ := rfl

@[simp] theorem ground_binary (ν : ℕ → ℕ) (p v w : ℕ) :
    ground ν ⟨p, [v, w]⟩ = ⟨p, [ν v, ν w]⟩ := rfl

@[simp] theorem atom_eq_iff {p q : ℕ} {l l' : List ℕ} :
    (⟨p, l⟩ : Atom) = ⟨q, l'⟩ ↔ p = q ∧ l = l' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Inversion for the finger.** -/
theorem mem_stage_succ_H (hDH : ∀ j x, (⟨pH j, [x]⟩ : Atom) ∉ D) {s j x : ℕ}
    (h : (⟨pH j, [x]⟩ : Atom) ∈ stage (prog W init cls) D (s + 1)) :
    (j = 0 ∧ ((⟨pStop, [x]⟩ : Atom) ∈ D ∨ PatFires W cls D x)) ∨
    (∃ hj : j < (bitList W cls).length, ∃ b, HasLab D x (bitList W cls)[j] b ∧
      (⟨pH (j + 1), [x]⟩ : Atom) ∈ stage (prog W init cls) D s) ∨
    (j = (bitList W cls).length ∧ ∃ y, (⟨pNext, [x, y]⟩ : Atom) ∈ D ∧
      (⟨pH 0, [y]⟩ : Atom) ∈ stage (prog W init cls) D s) := by
  obtain ⟨r, hr, ν, hb, heq⟩ := h
  rcases mem_prog.1 hr with ⟨j', hj', b, rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b, rfl⟩, -⟩ |
    ⟨pat, hpat, rfl⟩
  · simp only [chainRule, ground_unary, atom_eq_iff, pH_inj, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h1 := hb _ (by simp [chainRule] : (⟨pLab (bitList W cls)[j] b, [0]⟩ : Atom) ∈
      (chainRule (bitList W cls)[j] j b).body)
    have h2 := hb _ (by simp [chainRule] : (⟨pH (j + 1), [0]⟩ : Atom) ∈
      (chainRule (bitList W cls)[j] j b).body)
    simp only [ground_unary] at h1 h2
    exact Or.inr (Or.inl ⟨hj', b, mem_D_of_mem_union (by simp) h1,
      mem_stage_of_mem_union (hDH _ _) h2⟩)
  · simp only [stepRule, ground_unary, atom_eq_iff, pH_inj, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h1 := hb _ (by simp [stepRule] : (⟨pNext, [0, 1]⟩ : Atom) ∈
      (stepRule (bitList W cls).length).body)
    have h2 := hb _ (by simp [stepRule] : (⟨pH 0, [1]⟩ : Atom) ∈
      (stepRule (bitList W cls).length).body)
    simp only [ground_unary, ground_binary] at h1 h2
    exact Or.inr (Or.inr ⟨rfl, ν 1, mem_D_of_mem_union (by simp) h1,
      mem_stage_of_mem_union (hDH _ _) h2⟩)
  · simp only [stopRule, ground_unary, atom_eq_iff, pH_inj, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h1 := hb _ (by simp [stopRule] : (⟨pStop, [0]⟩ : Atom) ∈ stopRule.body)
    simp only [ground_unary] at h1
    exact Or.inl ⟨rfl, Or.inl (mem_D_of_mem_union (by simp) h1)⟩
  · simp [goalRule] at heq
  · simp [initRule] at heq
  · simp only [patRule, ground_unary, atom_eq_iff, pH_inj, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine Or.inl ⟨rfl, Or.inr ⟨pat, hpat, ν 1, ?_, fun l hl => ?_⟩⟩
    · have h1 := hb _ (by simp [patRule] : (⟨pNext, [0, 1]⟩ : Atom) ∈ (patRule pat).body)
      exact mem_D_of_mem_union (by simp) h1
    · have hmem : labAtom l ∈ (patRule pat).body := by
        simp only [patRule, List.mem_cons, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩
      have h1 := hb _ hmem
      have h2 := mem_D_of_mem_union (by simp [labAtom]) h1
      have hv : ν l.1 = env (ν 0) (ν 1) l.1 := by
        rcases lit_var_of_mem_allPats hpat l hl with h | h <;> simp [env, h]
      simpa [HasLab, labAtom, ground, hv] using h2

/-- **Inversion for the goal.** -/
theorem mem_stage_succ_goal (hDH : ∀ j x, (⟨pH j, [x]⟩ : Atom) ∉ D) {s x : ℕ}
    (h : (⟨pGoal, [x]⟩ : Atom) ∈ stage (prog W init cls) D (s + 1)) :
    (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D s ∨ InitFails W init D x := by
  obtain ⟨r, hr, ν, hb, heq⟩ := h
  rcases mem_prog.1 hr with ⟨j', hj', b, rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b, rfl⟩, hinit⟩ |
    ⟨pat, hpat, rfl⟩
  · simp [chainRule, (pH_ne_pGoal _).symm] at heq
  · simp [stepRule, (pH_ne_pGoal _).symm] at heq
  · simp [stopRule, (pH_ne_pGoal _).symm] at heq
  · simp only [goalRule, ground_unary, atom_eq_iff, List.cons.injEq, and_true, true_and] at heq
    subst heq
    have h1 := hb _ (by simp [goalRule] : (⟨pH 0, [0]⟩ : Atom) ∈ goalRule.body)
    exact Or.inl (mem_stage_of_mem_union (hDH _ _) h1)
  · simp only [initRule, ground_unary, atom_eq_iff, List.cons.injEq, and_true, true_and] at heq
    subst heq
    have h1 := hb _ (by simp [initRule] : (⟨pLab n b, [0]⟩ : Atom) ∈ (initRule n b).body)
    have h2 : HasLab D (ν 0) n b := mem_D_of_mem_union (by simp) h1
    right
    simp only [initRules, List.mem_append, List.mem_map, List.mem_range, initRule,
      Rule.mk.injEq, atom_eq_iff, List.cons.injEq, and_true, true_and, pLab_inj] at hinit
    rcases hinit with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · exact Or.inl ⟨j, hj, h2⟩
    · exact Or.inr ⟨j, hj, h2⟩
  · simp [patRule, (pH_ne_pGoal _).symm] at heq

/-! ### Deriving atoms -/

theorem H0_of_patFires {x : ℕ} (h : PatFires W cls D x) :
    (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D 1 := by
  obtain ⟨pat, hpat, y, hnext, hlab⟩ := h
  refine ⟨patRule pat, mem_prog.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pat, hpat, rfl⟩))))),
    env x y, fun a ha => ?_, by simp [patRule, env]⟩
  simp only [patRule, List.mem_cons, List.mem_map] at ha
  left
  rcases ha with rfl | ⟨l, hl, rfl⟩
  · simpa [env] using hnext
  · simpa [labAtom, ground, HasLab] using hlab l hl

theorem H0_of_stop {x : ℕ} (h : (⟨pStop, [x]⟩ : Atom) ∈ D) :
    (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D 1 := by
  refine ⟨stopRule, mem_prog.2 (Or.inr (Or.inr (Or.inl rfl))), fun _ => x, fun a ha => ?_, rfl⟩
  simp only [stopRule, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact Or.inl h

theorem goal_of_initFails {x : ℕ} (h : InitFails W init D x) :
    (⟨pGoal, [x]⟩ : Atom) ∈ stage (prog W init cls) D 1 := by
  have key : ∀ n b, initRule n b ∈ initRules W init → HasLab D x n b →
      (⟨pGoal, [x]⟩ : Atom) ∈ stage (prog W init cls) D 1 := fun n b hr hl =>
    ⟨initRule n b, mem_prog.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨n, b, rfl⟩, hr⟩))))),
      fun _ => x, fun a ha => by
        simp only [initRule, List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact Or.inl hl, rfl⟩
  rcases h with ⟨j, hj, hl⟩ | ⟨j, hj, hl⟩
  · exact key _ _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)) hl
  · exact key _ _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)) hl

theorem goal_of_H0 {x s : ℕ} (h : (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D s) :
    (⟨pGoal, [x]⟩ : Atom) ∈ stage (prog W init cls) D (s + 1) := by
  refine ⟨goalRule, mem_prog.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun _ => x,
    fun a ha => ?_, rfl⟩
  simp only [goalRule, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact Or.inr h

theorem HL_of_next {x y s : ℕ} (hn : (⟨pNext, [x, y]⟩ : Atom) ∈ D)
    (h : (⟨pH 0, [y]⟩ : Atom) ∈ stage (prog W init cls) D s) :
    (⟨pH (bitList W cls).length, [x]⟩ : Atom) ∈ stage (prog W init cls) D (s + 1) := by
  refine ⟨stepRule _, mem_prog.2 (Or.inr (Or.inl rfl)), env x y, fun a ha => ?_,
    by simp [stepRule, env]⟩
  simp only [stepRule, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Or.inl (by simpa [env] using hn)
  · exact Or.inr (by simpa [env] using h)

theorem H_of_chain {x s j : ℕ} (hj : j < (bitList W cls).length) {b : Bool}
    (hl : HasLab D x (bitList W cls)[j] b)
    (h : (⟨pH (j + 1), [x]⟩ : Atom) ∈ stage (prog W init cls) D s) :
    (⟨pH j, [x]⟩ : Atom) ∈ stage (prog W init cls) D (s + 1) := by
  refine ⟨chainRule (bitList W cls)[j] j b, mem_prog.2 (Or.inl ⟨j, hj, b, rfl⟩), fun _ => x,
    fun a ha => ?_, rfl⟩
  simp only [chainRule, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Or.inl hl
  · exact Or.inr h

/-- Every bit name of a block has a label at `x`. -/
def Complete (W : ℕ) (cls : List (List (ℕ × Bool))) (D : Database) (x : ℕ) : Prop :=
  ∀ n ∈ bitList W cls, ∃ b, HasLab D x n b

/-- **Sliding the finger back by one object.** -/
theorem H0_of_next {x y t : ℕ} (hc : Complete W cls D x)
    (hn : (⟨pNext, [x, y]⟩ : Atom) ∈ D)
    (h : (⟨pH 0, [y]⟩ : Atom) ∈ stage (prog W init cls) D t) :
    (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D (t + (bitList W cls).length + 1) := by
  have key : ∀ i ≤ (bitList W cls).length,
      (⟨pH ((bitList W cls).length - i), [x]⟩ : Atom) ∈ stage (prog W init cls) D (t + i + 1) := by
    intro i hi
    induction i with
    | zero => simpa using HL_of_next hn h
    | succ i ih =>
      have hlt : (bitList W cls).length - (i + 1) < (bitList W cls).length := by omega
      obtain ⟨b, hb⟩ := hc _ (List.getElem_mem hlt)
      have := H_of_chain hlt hb (by
        rw [show (bitList W cls).length - (i + 1) + 1 = (bitList W cls).length - i by omega]
        exact ih (by omega))
      rwa [show t + (i + 1) + 1 = t + i + 1 + 1 by omega]
  simpa using key _ le_rfl

/-- **Unwinding a derivation of the finger.** Either an error was found at `x`, or `x` carries
all its labels and the finger was derived at a successor of `x` earlier. -/
theorem H_unwind (hDH : ∀ j x, (⟨pH j, [x]⟩ : Atom) ∉ D) :
    ∀ (s j x : ℕ), j ≤ (bitList W cls).length →
      (⟨pH j, [x]⟩ : Atom) ∈ stage (prog W init cls) D s →
      (j = 0 ∧ ((⟨pStop, [x]⟩ : Atom) ∈ D ∨ PatFires W cls D x)) ∨
      ((∀ i, ∀ hi : i < (bitList W cls).length, j ≤ i → ∃ b, HasLab D x (bitList W cls)[i] b) ∧
        (bitList W cls).length - j + 1 ≤ s ∧
        ∃ y, (⟨pNext, [x, y]⟩ : Atom) ∈ D ∧
          (⟨pH 0, [y]⟩ : Atom) ∈ stage (prog W init cls) D (s - ((bitList W cls).length - j) - 1))
  | 0, j, x, _, h => by simp [stage] at h
  | s + 1, j, x, hjL, h => by
    rcases mem_stage_succ_H hDH h with h | ⟨hj, b, hl, h⟩ | ⟨rfl, y, hn, h⟩
    · exact Or.inl h
    · rcases H_unwind hDH s (j + 1) x hj h with ⟨h0, -⟩ | ⟨hlab, hs, y, hn, hy⟩
      · omega
      · refine Or.inr ⟨fun i hi hji => ?_, by omega, y, hn, ?_⟩
        · rcases Nat.eq_or_lt_of_le hji with rfl | hlt
          · exact ⟨b, hl⟩
          · exact hlab i hi hlt
        · convert hy using 3
          omega
    · exact Or.inr ⟨fun i hi hji => by omega, by omega, y, hn, by simpa using h⟩

theorem isIDB_pH {j : ℕ} (hj : j ≤ (bitList W cls).length) : IsIDB (prog W init cls) (pH j) := by
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact ⟨chainRule (bitList W cls)[j] j false, mem_prog.2 (Or.inl ⟨j, hj, false, rfl⟩), rfl⟩
  · exact ⟨stepRule _, mem_prog.2 (Or.inr (Or.inl rfl)), rfl⟩

theorem isIDB_pH_of_isEDB {j : ℕ} (h : IsEDB (prog W init cls) (pH j)) :
    IsIDB (prog W init cls) (pH j) := by
  obtain ⟨⟨r, hr, b, hb, hbp⟩, -⟩ := h
  rcases mem_prog.1 hr with ⟨j', hj', b', rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b', rfl⟩, -⟩ |
    ⟨pat, hpat, rfl⟩
  · simp only [chainRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact absurd hbp (pH_ne_pLab _ _ _).symm
    · simp only [pH_inj] at hbp; subst hbp; exact isIDB_pH (by omega)
  · simp only [stepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact absurd hbp (pH_ne_pNext _).symm
    · simp only [pH_inj] at hbp; subst hbp; exact isIDB_pH (Nat.zero_le _)
  · simp only [stopRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact absurd hbp (pH_ne_pStop _).symm
  · simp only [goalRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; simp only [pH_inj] at hbp; subst hbp; exact isIDB_pH (Nat.zero_le _)
  · simp only [initRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact absurd hbp (pH_ne_pLab _ _ _).symm
  · simp only [patRule, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨l, -, rfl⟩
    · exact absurd hbp (pH_ne_pNext _).symm
    · exact absurd hbp (pH_ne_pLab _ _ _).symm

end Proof
