import Spec

/-!
# Reading a linearly ordered structure

Generic lemmas about `Spec.instOf` on a finite structure whose `lt` is the strict order of
a linear order: ranks, the table, the selections `Spec.sel` and `Spec.pick`, and the
budgeted reading of a query node by node (`MAProof.Good`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Spec Problem

/-! ### Ranks -/

section Rank

variable {M : Type} [Spec.L.Structure M] [Fintype M] [LinearOrder M]
  (hlt : ∀ x y : M, RelMap maLt ![x, y] ↔ x < y)

include hlt

theorem rankOf_eq (x : M) : rankOf M x = (Finset.univ.filter (· < x)).card := by
  unfold rankOf
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by simp [hlt])

theorem rank_lt_rank {x y : M} (h : x < y) : rankOf M x < rankOf M y := by
  rw [rankOf_eq hlt, rankOf_eq hlt]
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    simp at this

theorem rank_lt_iff {x y : M} : rankOf M x < rankOf M y ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact hxy
    · exact absurd h (lt_irrefl _)
    · exact absurd (rank_lt_rank hlt hxy) (by omega)
  · exact rank_lt_rank hlt

theorem rank_inj : Function.Injective (rankOf M) := by
  intro x y h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact absurd (rank_lt_rank hlt hxy) (by omega)
  · rfl
  · exact absurd (rank_lt_rank hlt hxy) (by omega)

theorem rank_lt_card (x : M) : rankOf M x < Nat.card M := by
  rw [rankOf_eq hlt, Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have := hsub (Finset.mem_univ x)
  simp at this

omit hlt in
theorem r1_iff (R : Spec.L.Relations 1) (m : ℕ) :
    r1 (tableOf M) R m = true ↔ ∃ x : M, rankOf M x = m ∧ RelMap R ![x] := by
  simp [r1, tableOf]

theorem r1_rank (R : Spec.L.Relations 1) (x : M) :
    r1 (tableOf M) R (rankOf M x) = true ↔ RelMap R ![x] := by
  rw [r1_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← rank_inj hlt hy]
  · exact fun h => ⟨x, rfl, h⟩

open Classical in
theorem r1_rank_eq (R : Spec.L.Relations 1) (x : M) :
    r1 (tableOf M) R (rankOf M x) = decide (RelMap R ![x]) := by
  by_cases h : RelMap R ![x]
  · simp [h, (r1_rank hlt R x).mpr h]
  · simp only [h, decide_false]
    by_contra h'
    exact h ((r1_rank hlt R x).mp (by simpa using h'))

omit hlt in
theorem r2_iff (R : Spec.L.Relations 2) (m₁ m₂ : ℕ) :
    r2 (tableOf M) R m₁ m₂ = true ↔
      ∃ x y : M, rankOf M x = m₁ ∧ rankOf M y = m₂ ∧ RelMap R ![x, y] := by
  simp [r2, tableOf]

theorem r2_rank (R : Spec.L.Relations 2) (x : M) (m : ℕ) :
    r2 (tableOf M) R (rankOf M x) m = true ↔ ∃ y : M, rankOf M y = m ∧ RelMap R ![x, y] := by
  rw [r2_iff]
  constructor
  · rintro ⟨x', y, hx, hy, h⟩
    rw [← rank_inj hlt hx]
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨x, y, rfl, hy, h⟩

theorem r2_rank' (R : Spec.L.Relations 2) (m : ℕ) (y : M) :
    r2 (tableOf M) R m (rankOf M y) = true ↔ ∃ x : M, rankOf M x = m ∧ RelMap R ![x, y] := by
  rw [r2_iff]
  constructor
  · rintro ⟨x, y', hx, hy, h⟩
    rw [← rank_inj hlt hy]
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, y, hx, rfl, h⟩

open Classical in
theorem r2_rank_rank (R : Spec.L.Relations 2) (x y : M) :
    r2 (tableOf M) R (rankOf M x) (rankOf M y) = decide (RelMap R ![x, y]) := by
  by_cases h : RelMap R ![x, y]
  · simp only [h, decide_true]
    exact (r2_rank hlt R x _).mpr ⟨y, rfl, h⟩
  · simp only [h, decide_false]
    by_contra h'
    obtain ⟨y', hy', h''⟩ := (r2_rank hlt R x _).mp (by simpa using h')
    rw [rank_inj hlt hy'] at h''
    exact h h''

theorem sel_eq (p : ℕ → Bool) (P : M → Prop)
    (hp : ∀ m, p m = true ↔ ∃ y, rankOf M y = m ∧ P y) (l : List M)
    (hl : l.Pairwise (· < ·)) (hP : ∀ y, P y ↔ y ∈ l) :
    sel (Nat.card M) p = l.map (rankOf M) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range).filter _
  · rw [List.pairwise_map]
    exact hl.imp fun h => rank_lt_rank hlt h
  · intro m
    rw [mem_sel, hp, List.mem_map]
    constructor
    · rintro ⟨_, y, rfl, hy⟩
      exact ⟨y, (hP y).mp hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rank_lt_card hlt y, y, rfl, (hP y).mpr hy⟩

theorem pick_eq (p : ℕ → Bool) (y₀ : M)
    (hp : ∀ m, p m = true ↔ ∃ y, rankOf M y = m ∧ y = y₀) :
    pick (Nat.card M) p = rankOf M y₀ := by
  unfold pick
  rw [sel_eq hlt p (· = y₀) hp [y₀] (by simp) (by simp)]
  rfl

theorem sel_nil (p : ℕ → Bool) (hp : ∀ m, p m = false) : sel (Nat.card M) p = [] := by
  simp [sel, hp]

end Rank

/-! ### Reading a query node by node -/

section Good

open Coding

variable (N : ℕ) (t : Table)

/-- The node `x` reads as the query `q`, spending exactly the number of nodes of `q`. -/
def Good (x : Fin (N + 1)) (q : RAExpr) : Prop :=
  ∀ k n, ncount q ≤ n → n ≤ k →
    (Budget.fixAux (readStep N t) k x).raw n = some (q, n - ncount q)

/-- The operator of the node `x` is the `c`-th one in the order of `Spec.readNode`. -/
def KindIs (x : ℕ) (c : ℕ) : Prop :=
  r1 t maKRel x = decide (c = 0) ∧ r1 t maKConst x = decide (c = 1) ∧
    r1 t maKSelEq x = decide (c = 2) ∧ r1 t maKSelConst x = decide (c = 3) ∧
    r1 t maKProj x = decide (c = 4) ∧ r1 t maKProd x = decide (c = 5) ∧
    r1 t maKUnion x = decide (c = 6) ∧ r1 t maKDiff x = decide (c = 7)

variable {N t}

theorem good_rel (x : Fin (N + 1)) (h : KindIs t x 0) : Good N t x (.rel (symOf N t x)) := by
  intro k n hn hk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  simp [readStep, h0, ncount]

theorem good_const (x : Fin (N + 1)) (h : KindIs t x 1) : Good N t x (.const (cstOf N t x)) := by
  intro k n hn hk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  simp [readStep, h0, h1, ncount]

theorem good_selEq (x : Fin (N + 1)) (h : KindIs t x 2) {q : RAExpr}
    (hq : Good N t (child N t maChild₁ x) q) :
    Good N t x (.selEq (numOf N t maNumA x) (numOf N t maNumB x) q) := by
  intro k n hn hk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [ncount] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  simp only [readStep, h0, h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_false,
    ite_true, Budget.raw_bind, Nat.reduceEqDiff]
  rw [hq k n (by omega) (by omega)]
  simp only [Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

theorem good_selConst (x : Fin (N + 1)) (h : KindIs t x 3) {q : RAExpr}
    (hq : Good N t (child N t maChild₁ x) q) :
    Good N t x (.selConst (numOf N t maNumA x) (cstOf N t x) q) := by
  intro k n hn hk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [ncount] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  simp only [readStep, h0, h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ite_false,
    ite_true, Budget.raw_bind, Nat.reduceEqDiff]
  rw [hq k n (by omega) (by omega)]
  simp only [Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

theorem good_proj (x : Fin (N + 1)) (h : KindIs t x 4) {q : RAExpr}
    (hq : Good N t (child N t maChild₁ x) q) :
    Good N t x (.proj ((entries N t x).map (numOf N t maNumA)) q) := by
  intro k n hn hk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [ncount] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  simp only [readStep, h0, h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true,
    ite_false, ite_true, Budget.raw_bind, Nat.reduceEqDiff]
  rw [hq k n (by omega) (by omega)]
  simp only [Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

theorem good_bin (x : Fin (N + 1)) (c : ℕ) (hc : c = 5 ∨ c = 6 ∨ c = 7) (h : KindIs t x c)
    {q₁ q₂ : RAExpr} (hq₁ : Good N t (child N t maChild₁ x) q₁)
    (hq₂ : Good N t (child N t maChild₂ x) q₂) :
    Good N t x (if c = 5 then .prod q₁ q₂ else if c = 6 then .union q₁ q₂ else .diff q₁ q₂) := by
  intro k n hn hk
  have hn' : ncount q₁ + ncount q₂ + 1 ≤ n := by
    rcases hc with rfl | rfl | rfl <;> simpa [ncount] using hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Budget.raw_fixAux_succ]
  rcases hc with rfl | rfl | rfl
  all_goals
    simp only [readStep, h0, h1, h2, h3, h4, h5, h6, h7, decide_true, decide_false,
      Bool.false_eq_true, ite_false, ite_true, Budget.raw_bind, Nat.reduceEqDiff]
    rw [hq₁ k n (by omega) (by omega)]
    simp only
    rw [hq₂ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem read_query {q : RAExpr} (hroot : Good N t ⟨pick N (r1 t maRoot), pick_lt_succ N _⟩ q)
    (hq : ncount q ≤ N) : (Spec.read N t).query = q := by
  simp only [Spec.read, readNode_eq_fix]
  have := hroot N N hq le_rfl
  simp only [Budget.run, Budget.raw_fix, this, Option.map_some, Option.getD_some]

end Good

end MAProof
