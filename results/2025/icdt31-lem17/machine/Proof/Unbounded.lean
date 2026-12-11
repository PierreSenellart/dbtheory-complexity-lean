import Proof.Bounded

/-!
# With an accepting run, the query is unbounded

This is the "otherwise it is unbounded" half of the proof of Lemma 17. An accepting run of at most
`2 ^ W` steps, followed by the accepting code forever, labels a `Next`-chain of `m` blocks of any
length without error; an explicit `Stop` at its end lets the finger start. Then `G` holds at the
first block, but only after about `m * (L + 1)` stages.
-/

namespace Proof

open Problem Relation

variable {W : ℕ} {init : List Bool} {cls : List (List (ℕ × Bool))}

theorem exists_seq_of_relatesInSteps {α : Type*} {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : RelatesInSteps r a b n) :
    ∃ f : ℕ → α, f 0 = a ∧ f n = b ∧ ∀ i < n, r (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | tail t t' n _ hstep ih =>
    obtain ⟨f, h0, hn, hf⟩ := ih
    refine ⟨fun i => if i ≤ n then f i else t', by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ite_true]
      exact hf i hi
    · simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false, hn]
      exact hstep

/-- The database: blocks `0, …, m - 1` labelled by `lab`, chained by `Next`, and `Stop(m)`. -/
def chainAtoms (bl : List ℕ) (lab : ℕ → ℕ → Bool) (m : ℕ) : List Atom :=
  (List.range m).flatMap (fun i =>
    bl.map (fun n => (⟨pLab n (lab i n), [i]⟩ : Atom)) ++ [⟨pNext, [i, i + 1]⟩]) ++
    [⟨pStop, [m]⟩]

def chainDB (bl : List ℕ) (lab : ℕ → ℕ → Bool) (m : ℕ) : Database :=
  (chainAtoms bl lab m).toFinset

section DB

variable {bl : List ℕ} {lab : ℕ → ℕ → Bool} {m : ℕ}

theorem mem_chainDB {a : Atom} : a ∈ chainDB bl lab m ↔
    (∃ i < m, ∃ n ∈ bl, a = ⟨pLab n (lab i n), [i]⟩) ∨ (∃ i < m, a = ⟨pNext, [i, i + 1]⟩) ∨
      a = ⟨pStop, [m]⟩ := by
  simp only [chainDB, chainAtoms, List.mem_toFinset, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi, ⟨n, hn, rfl⟩ | rfl⟩ | rfl)
    · exact Or.inl ⟨i, hi, n, hn, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨i, hi, n, hn, rfl⟩ | ⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl ⟨i, hi, Or.inl ⟨n, hn, rfl⟩⟩
    · exact Or.inl ⟨i, hi, Or.inr rfl⟩
    · exact Or.inr rfl

theorem hasLab_chainDB {x n : ℕ} {b : Bool} :
    HasLab (chainDB bl lab m) x n b ↔ x < m ∧ n ∈ bl ∧ b = lab x n := by
  constructor
  · intro h
    rcases mem_chainDB.1 h with ⟨i, hi, n', hn, he⟩ | ⟨i, hi, he⟩ | he
    · simp only [atom_eq_iff, pLab_inj, List.cons.injEq, and_true] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact ⟨hi, hn, rfl⟩
    · simp at he
    · simp at he
  · rintro ⟨hx, hn, rfl⟩
    exact mem_chainDB.2 (Or.inl ⟨x, hx, n, hn, rfl⟩)

theorem next_chainDB {x y : ℕ} :
    (⟨pNext, [x, y]⟩ : Atom) ∈ chainDB bl lab m ↔ x < m ∧ y = x + 1 := by
  constructor
  · intro h
    rcases mem_chainDB.1 h with ⟨i, hi, n', hn, he⟩ | ⟨i, hi, he⟩ | he
    · simp [(pLab_ne_pNext _ _).symm] at he
    · simp only [atom_eq_iff, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hi, rfl⟩
    · simp [pStop_ne_pNext.symm] at he
  · rintro ⟨hx, rfl⟩
    exact mem_chainDB.2 (Or.inr (Or.inl ⟨x, hx, rfl⟩))

theorem stop_chainDB {x : ℕ} : (⟨pStop, [x]⟩ : Atom) ∈ chainDB bl lab m ↔ x = m := by
  constructor
  · intro h
    rcases mem_chainDB.1 h with ⟨i, hi, n', hn, he⟩ | ⟨i, hi, he⟩ | he
    · simp [(pLab_ne_pStop _ _).symm] at he
    · simp [pStop_ne_pNext] at he
    · simpa using he
  · rintro rfl
    exact mem_chainDB.2 (Or.inr (Or.inr rfl))

theorem H_notMem_chainDB {j x : ℕ} : (⟨pH j, [x]⟩ : Atom) ∉ chainDB bl lab m := by
  intro h
  rcases mem_chainDB.1 h with ⟨i, hi, n', hn, he⟩ | ⟨i, hi, he⟩ | he <;> simp at he

end DB

theorem edb_of_body {r : Rule} (hr : r ∈ prog W init cls) {b : Atom} (hb : b ∈ r.body)
    (hn : ¬ IdbName b.pred) {a : Atom} (hpred : b.pred = a.pred)
    (hlen : b.args.length = a.args.length) :
    IsEDB (prog W init cls) a.pred ∧
      ∃ b' ∈ programAtoms (prog W init cls), b'.pred = a.pred ∧ b'.args.length = a.args.length :=
  ⟨⟨⟨r, hr, b, hb, hpred⟩, fun h => hn (hpred ▸ idbName_of_isIDB h)⟩,
    ⟨b, by simp only [programAtoms, List.mem_flatMap, List.mem_cons]; exact ⟨r, hr, Or.inr hb⟩,
      hpred, hlen⟩⟩

/-! ### The run and its labels -/

section Run

variable (Step : List Bool → List Bool → Prop)
  (hcomplete : ∀ u v, u.length = W → v.length = W → ReflGen Step u v →
    ∃ τ : ℕ → Bool, (∀ cl ∈ cls, ∃ l ∈ cl, τ l.1 = l.2) ∧ certW W τ 0 = u ∧ certW W τ W = v)
  (hlen : ∀ u v, Step u v → u.length = W → v.length = W)
  (hinit : init.length = W)
  (hacc : RelatesWithinSteps Step init (List.replicate W true) (2 ^ W))
include hcomplete hlen hinit hacc

theorem not_bounded : ¬ Bounded (prog W init cls) pGoal := by
  classical
  rw [relatesWithinSteps_iff_relatesInSteps_reflGen] at hacc
  obtain ⟨f, hf0, hfn, hf⟩ := exists_seq_of_relatesInSteps hacc
  -- the run, which stays on the accepting code after `2 ^ W` steps
  let run : ℕ → List Bool := fun i => if i ≤ 2 ^ W then f i else List.replicate W true
  have hrun_step : ∀ i, ReflGen Step (run i) (run (i + 1)) := by
    intro i
    by_cases hi : i < 2 ^ W
    · simp only [run, show i ≤ 2 ^ W by omega, show i + 1 ≤ 2 ^ W by omega, ite_true]
      exact hf i hi
    · have h1 : run i = List.replicate W true := by
        by_cases h : i ≤ 2 ^ W
        · have : i = 2 ^ W := by omega
          simp only [run, h, ite_true]; rw [this, hfn]
        · simp [run, h]
      have h2 : run (i + 1) = List.replicate W true := by simp [run, show ¬ i + 1 ≤ 2 ^ W by omega]
      rw [h1, h2]
  have hpres : ∀ a b, ReflGen Step a b → a.length = W → b.length = W := by
    intro a b h ha
    cases h with
    | refl => exact ha
    | single h => exact hlen _ _ h ha
  have hrun_len : ∀ i, (run i).length = W := by
    intro i
    induction i with
    | zero => simp [run, hf0, hinit]
    | succ i ih => exact hpres _ _ (hrun_step i) ih
  have hrun0 : run 0 = init := by simp [run, hf0]
  have hrun_acc : ∀ i, 2 ^ W ≤ i → run i = List.replicate W true := by
    intro i hi
    by_cases h : i ≤ 2 ^ W
    · have : i = 2 ^ W := by omega
      simp only [run, h, ite_true]; rw [this, hfn]
    · simp [run, h]
  -- the tableau assignments
  have hτ : ∀ i, ∃ τ : ℕ → Bool, (∀ cl ∈ cls, ∃ l ∈ cl, τ l.1 = l.2) ∧
      certW W τ 0 = run i ∧ certW W τ W = run (i + 1) := fun i =>
    hcomplete _ _ (hrun_len i) (hrun_len (i + 1)) (hrun_step i)
  choose τ hτcl hτ0 hτW using hτ
  -- the labels
  let lab : ℕ → ℕ → Bool := fun i n =>
    if (Nat.unpair n).1 = 0 then (run i).getD (Nat.unpair n).2 false
    else if (Nat.unpair n).1 = 1 then cnt i (Nat.unpair n).2 else τ i (Nat.unpair n).2
  have lab_code : ∀ i j, lab i (nCode j) = (run i).getD j false := by
    intro i j; simp [lab, nCode]
  have lab_cnt : ∀ i j, lab i (nCnt j) = cnt i j := by
    intro i j; simp [lab, nCnt]
  have lab_tab : ∀ i k, lab i (nTab k) = τ i k := by
    intro i k; simp [lab, nTab]
  have hτc0 : ∀ i j, j < W → τ i (certIdx j) = (run i).getD j false := by
    intro i j hj
    have := congrArg (fun l => l.getD j false) (hτ0 i)
    simpa [certW, hj] using this
  have hτcW : ∀ i j, j < W → τ i (certIdx (W + j)) = (run (i + 1)).getD j false := by
    intro i j hj
    have := congrArg (fun l => l.getD j false) (hτW i)
    simpa [certW, hj] using this
  set L := (bitList W cls).length with hLdef
  rintro ⟨N, hN⟩
  set m := N + 1 with hm
  set D := chainDB (bitList W cls) lab m
  -- the database is over the EDB schema
  have hDover : IsDatabaseOver (prog W init cls) D := by
    intro a ha
    rcases mem_chainDB.1 ha with ⟨i, hi, n, hn, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      exact edb_of_body (mem_prog.2 (Or.inl ⟨j, hj, lab i (bitList W cls)[j], rfl⟩))
        (b := ⟨pLab (bitList W cls)[j] (lab i (bitList W cls)[j]), [0]⟩)
        (by simp [chainRule]) (by simp) rfl rfl
    · exact edb_of_body (mem_prog.2 (Or.inr (Or.inl rfl))) (b := ⟨pNext, [0, 1]⟩)
        (by simp [stepRule]) (by simp) rfl rfl
    · exact edb_of_body (mem_prog.2 (Or.inr (Or.inr (Or.inl rfl)))) (b := ⟨pStop, [0]⟩)
        (by simp [stopRule]) (by simp) rfl rfl
  -- `G(0)` is a certain answer
  have hent : Entails (prog W init cls) D pGoal 0 := by
    rintro E ⟨hE1, -, hE3⟩
    have hDE : ∀ a ∈ D, a ∈ E := fun a ha => (hE1 a (hDover a ha).1).2 ha
    have hH0 : ∀ k ≤ m, (⟨pH 0, [m - k]⟩ : Atom) ∈ E := by
      intro k hk
      induction k with
      | zero =>
        have := hE3 stopRule (mem_prog.2 (Or.inr (Or.inr (Or.inl rfl)))) (fun _ => m)
          (fun b hb => by
            simp only [stopRule, List.mem_cons, List.not_mem_nil, or_false] at hb
            subst hb; exact hDE _ (stop_chainDB.2 rfl))
        simpa [stopRule] using this
      | succ k ih =>
        set x := m - (k + 1)
        have hx : x < m := by omega
        have hy : m - k = x + 1 := by omega
        have ih := ih (by omega)
        rw [hy] at ih
        have hL : (⟨pH L, [x]⟩ : Atom) ∈ E := by
          have := hE3 (stepRule L) (mem_prog.2 (Or.inr (Or.inl rfl))) (env x (x + 1))
            (fun b hb => by
              simp only [stepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact hDE _ (by simpa [env] using next_chainDB.2 ⟨hx, rfl⟩)
              · simpa [env] using ih)
          simpa [stepRule, env] using this
        have key : ∀ i ≤ L, (⟨pH (L - i), [x]⟩ : Atom) ∈ E := by
          intro i hi
          induction i with
          | zero => simpa using hL
          | succ i ihi =>
            have hlt : L - (i + 1) < L := by omega
            have := hE3 (chainRule (bitList W cls)[L - (i + 1)] (L - (i + 1))
              (lab x (bitList W cls)[L - (i + 1)])) (mem_prog.2 (Or.inl ⟨_, hlt, _, rfl⟩))
              (fun _ => x) (fun b hb => by
                simp only [chainRule, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact hDE _ (hasLab_chainDB.2 ⟨hx, List.getElem_mem hlt, rfl⟩)
                · simp only [ground_unary]
                  rw [show L - (i + 1) + 1 = L - i by omega]
                  exact ihi (by omega))
            simpa [chainRule] using this
        simpa using key L le_rfl
    have := hE3 goalRule (mem_prog.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun _ => 0)
      (fun b hb => by
        simp only [goalRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; simpa using hH0 m le_rfl)
    simpa [goalRule] using this
  -- no error pattern fires inside the chain
  have hnofire : ∀ x < m, ¬ PatFires W cls D x := by
    intro x hx ⟨pat, hpat, y, hn, hl⟩
    obtain ⟨-, rfl⟩ := next_chainDB.1 hn
    have hlab : ∀ z n b, HasLab D z n b → z < m ∧ b = lab z n := fun z n b h =>
      ⟨(hasLab_chainDB.1 h).1, (hasLab_chainDB.1 h).2.2⟩
    simp only [allPats, dupPats, clausePats, linkPats, cntPatsA, cntPatsB, ovfPats,
      List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hpat
    rcases hpat with (((((⟨n, -, rfl⟩ | ⟨cl, hcl, rfl⟩) | ⟨j, hj, b, -, hpat⟩) |
      ⟨i, hi, j, hj, b, -, rfl⟩) | ⟨i, hi, b, -, rfl⟩) | ⟨j, hj, rfl⟩)
    · have h1 := (hlab _ _ _ (hl (0, n, false) (by simp))).2
      have h2 := (hlab _ _ _ (hl (0, n, true) (by simp))).2
      simp only [env_zero] at h1 h2
      rw [← h1] at h2; exact absurd h2 (by simp)
    · obtain ⟨l, hl', hτl⟩ := hτcl x cl hcl
      have := (hlab _ _ _ (hl _ (List.mem_map_of_mem (f := fun l => ((0 : ℕ), nTab l.1, !l.2))
        hl'))).2
      simp only [env_zero, lab_tab, hτl] at this
      exact absurd this (by cases l.2 <;> simp)
    · rcases hpat with rfl | rfl
      · have h1 := (hlab _ _ _ (hl (0, nTab (certIdx j), b) (by simp))).2
        have h2 := (hlab _ _ _ (hl (0, nCode j, !b) (by simp))).2
        simp only [env_zero, lab_tab, lab_code, hτc0 x j hj] at h1 h2
        rw [← h1] at h2; exact absurd h2 (by cases b <;> simp)
      · have h1 := (hlab _ _ _ (hl (0, nTab (certIdx (W + j)), b) (by simp))).2
        have h2 := (hlab _ _ _ (hl (1, nCode j, !b) (by simp))).2
        simp only [env_zero, env_one, lab_tab, lab_code, hτcW x j hj] at h1 h2
        rw [← h1] at h2; exact absurd h2 (by cases b <;> simp)
    · have h1 := (hlab _ _ _ (hl (0, nCnt j, false) (by simp))).2
      have h2 := (hlab _ _ _ (hl (0, nCnt i, b) (by simp))).2
      have h3 := (hlab _ _ _ (hl (1, nCnt i, !b) (by simp))).2
      simp only [env_zero, env_one, lab_cnt] at h1 h2 h3
      have : cnt (x + 1) i = cnt x i := by
        show inc (cnt x) i = cnt x i
        simp only [inc]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by simp [h j hj] at h1)]
      rw [this, ← h2] at h3; exact absurd h3 (by cases b <;> simp)
    · have hall : ∀ j < i, cnt x j = true := fun j hj => by
        have := (hlab _ _ _ (hl (0, nCnt j, true) (by simp [hj]))).2
        simpa [lab_cnt] using this.symm
      have h2 := (hlab _ _ _ (hl (0, nCnt i, b) (by simp))).2
      have h3 := (hlab _ _ _ (hl (1, nCnt i, b) (by simp))).2
      simp only [env_zero, env_one, lab_cnt] at h2 h3
      have : cnt (x + 1) i = !cnt x i := by
        show inc (cnt x) i = !cnt x i
        simp [inc, eq_true hall]
      rw [this, ← h2] at h3; exact absurd h3 (by cases b <;> simp)
    · have hall : ∀ i < W, cnt x i = true := fun i hi => by
        have := (hlab _ _ _ (hl (0, nCnt i, true) (by simp [hi]))).2
        simpa [lab_cnt] using this.symm
      have h3 := (hlab _ _ _ (hl (1, nCode j, false) (by simp))).2
      simp only [env_one, lab_code] at h3
      have hxW : 2 ^ W ≤ x + 1 := by
        by_contra hlt
        have := cnt_allTrue (K := W) (i := x) (by omega) hall
        omega
      rw [hrun_acc _ hxW] at h3
      simp [hj] at h3
  -- lower bound on the stages
  have hlow : ∀ s x j, (⟨pH j, [x]⟩ : Atom) ∈ stage (prog W init cls) D s → x < m →
      (m - x - 1) * (L + 1) + (L - j) + 2 ≤ s := by
    intro s
    induction s with
    | zero => intro x j h; simp [stage] at h
    | succ s ih =>
      intro x j h hx
      rcases mem_stage_succ_H (fun j x => H_notMem_chainDB) h with
        ⟨-, hstop | hpf⟩ | ⟨hj, b, -, h⟩ | ⟨rfl, y, hn, h⟩
      · rw [stop_chainDB] at hstop; omega
      · exact absurd hpf (hnofire x hx)
      · have := ih x (j + 1) h hx; omega
      · obtain ⟨-, rfl⟩ := next_chainDB.1 hn
        by_cases hx1 : x + 1 < m
        · have := ih (x + 1) 0 h hx1
          have e : m - x - 1 = (m - (x + 1) - 1) + 1 := by omega
          rw [e, add_mul, one_mul]
          generalize (m - (x + 1) - 1) * (L + 1) = A at this ⊢
          omega
        · have hm : m - x - 1 = 0 := by omega
          rw [hm]
          cases s with
          | zero => simp [stage] at h
          | succ s => omega
  -- conclusion
  have hG := hN D hDover 0 hent
  cases N with
  | zero => simp [stage] at hG
  | succ N =>
  rcases mem_stage_succ_goal (fun j x => H_notMem_chainDB) hG with h | hif
  · have h1 := hlow _ 0 0 h (by omega)
    have h3 : m - 0 - 1 ≤ (m - 0 - 1) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · rcases hif with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · have := (hasLab_chainDB.1 h).2.2
      rw [lab_code, hrun0] at this
      exact absurd this (by cases init.getD j false <;> simp)
    · have := (hasLab_chainDB.1 h).2.2
      rw [lab_cnt] at this
      simp [cnt] at this

end Run

end Proof
