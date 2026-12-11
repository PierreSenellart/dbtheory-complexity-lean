import Proof.L2.GridA
import Proof.Green.Pre

/-!
# (B2-grid): the grids built on the slime trail of the final configuration form a model of the
grid rules without 1-2 pattern (Section VII, Step 3; Section VIII.E of the paper)
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

namespace L2

open Green Rainworm RSym

/-! ## Facts on the rule list, checked by evaluation -/

theorem gridRules_rhs_fun : ∀ r ∈ gridRules, ∀ r' ∈ gridRules, r.amp = r'.amp → r.l3 = r'.l3 →
    r.l4 = r'.l4 → r = r' := by
  decide

theorem gridRules_lhs_fun : ∀ r ∈ gridRules, ∀ r' ∈ gridRules, r.amp = r'.amp → r.l1 = r'.l1 →
    r.l2 = r'.l2 → r = r' := by
  decide

theorem mem_gridRules {r : GRule} (h : r ∈ gridRules) :
    r = trigger ∨ (∃ k Θ Ω X Y, r = irule k Θ Ω X Y) ∨ (∃ k a X, r = srule k a X) ∨
      (∃ k a X, r = erule k a X) := by
  simp only [gridRules, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with h | ((⟨k, -, Θ, -, Ω, -, X, -, Y, -, h⟩ | (⟨a, -, h⟩ | ⟨X, -, h⟩)) |
    (⟨a, -, h⟩ | ⟨X, -, h⟩))
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨k, Θ, Ω, X, Y, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, h.symm⟩))

theorem rhs_shape {r : GRule} (h : r ∈ gridRules) : ∃ g3 g4, r.l3 = some (glab g3) ∧
    r.l4 = some (glab g4) ∧ g3.dir = dW r.amp ∧ g4.dir = dN r.amp := by
  rcases mem_gridRules h with rfl | ⟨k, Θ, Ω, X, Y, rfl⟩ | ⟨k, a, X, rfl⟩ | ⟨k, a, X, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem hlab_dir_ne_dW (m i j : ℕ) (b : Bool) : (hlab m i j).dir ≠ dW b := by
  unfold hlab dW; split_ifs <;> simp

theorem vlab_dir_ne_dN (m i j : ℕ) (b : Bool) : (vlab m i j).dir ≠ dN b := by
  unfold vlab dN; split_ifs <;> simp

theorem hlab_dir_ne_dE (m i j : ℕ) (b : Bool) : (hlab m i j).dir ≠ dE b := by
  unfold hlab dE; split_ifs <;> simp

theorem vlab_dir_ne_dS (m i j : ℕ) (b : Bool) : (vlab m i j).dir ≠ dS b := by
  unfold vlab dS; split_ifs <;> simp

theorem vlab_dir_dW {m i j : ℕ} {b : Bool} (h : (vlab m i j).dir = dW b) :
    b = !decide ((i + j) % 2 = 0) := by
  unfold vlab dW at h; split_ifs at h <;> cases b <;> simp_all

theorem hlab_dir_dN {m i j : ℕ} {b : Bool} (h : (hlab m i j).dir = dN b) :
    b = !decide ((i + j) % 2 = 0) := by
  unfold hlab dN at h; split_ifs at h <;> cases b <;> simp_all

theorem vlab_dir_dE {m i j : ℕ} {b : Bool} (h : (vlab m i j).dir = dE b) :
    b = decide ((i + j) % 2 = 0) := by
  unfold vlab dE at h; split_ifs at h <;> cases b <;> simp_all

theorem hlab_dir_dS {m i j : ℕ} {b : Bool} (h : (hlab m i j).dir = dS b) :
    b = decide ((i + j) % 2 = 0) := by
  unfold hlab dS at h; split_ifs at h <;> cases b <;> simp_all

/-! ## The grids on a path -/

section Grid

variable {X : Type} (p : ℕ → X) (L : ℕ)

/-- Vertices: those of the base graph and the inner vertices `(t, i, j)` of the grids. -/
abbrev GY (X : Type) : Type := X ⊕ (ℕ × ℕ × ℕ)

/-- Vertex `(i, j)` of grid `t` (of size `m = 2t+1`); the borders are the path. -/
def gvx (t i j : ℕ) : GY X :=
  if i = 0 then .inl (p (2 * t + 1 - j)) else if j = 0 then .inl (p (2 * t + 1 - i))
  else .inr (t, i, j)

/-- Grid `t` exists. -/
def tOK (t : ℕ) : Prop := 1 ≤ t ∧ 2 * t + 1 ≤ L

/-- The grid edges. -/
def GE (l : Option ℕ) (s v : GY X) : Prop :=
  (∃ t i j, tOK L t ∧ i < 2 * t + 1 ∧ 1 ≤ j ∧ j ≤ 2 * t + 1 ∧
    l = some (glab (hlab (2 * t + 1) i j)) ∧
    (s, v) = ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t (i + 1) j)) ∨
  (∃ t i j, tOK L t ∧ 1 ≤ i ∧ i ≤ 2 * t + 1 ∧ j < 2 * t + 1 ∧
    l = some (glab (vlab (2 * t + 1) i j)) ∧
    (s, v) = ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t i (j + 1)))

/-- The base graph together with the grids. -/
def G1 (G0 : GG X) : GG (GY X) := fun l s v =>
  (∃ s0 v0, s = .inl s0 ∧ v = .inl v0 ∧ G0 l s0 v0) ∨ GE p L l s v

variable {p L}

theorem gvx_i0 (t j : ℕ) : gvx p t 0 j = .inl (p (2 * t + 1 - j)) := by simp [gvx]
theorem gvx_j0 (t i : ℕ) : gvx p t i 0 = .inl (p (2 * t + 1 - i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [gvx]
  · simp [gvx, h.ne']
theorem gvx_in {t i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) : gvx p t i j = .inr (t, i, j) := by
  simp [gvx, hi, hj]

/-- Hypotheses on the base graph. -/
structure Base (G0 : GG X) : Prop where
  inj : ∀ k k', k ≤ L → k' ≤ L → p k = p k' → k = k'
  path : ∀ x, (x = alpha ∨ x = beta0 ∨ x = beta1) → ∀ s v, G0 (some (rlab x)) s v ↔
    ∃ k < L, blab k = x ∧ (s, v) = ed (!par x) (p (k + 1)) (p k)
  noGrid : ∀ g s v, ¬ G0 (some (glab g)) s v

theorem blab_cases (k : ℕ) : blab k = alpha ∨ blab k = beta0 ∨ blab k = beta1 := by
  rcases k with _ | k
  · simp [blab]
  · simp only [blab]; split_ifs <;> simp

variable {G0 : GG X} (hB : Base (p := p) (L := L) G0)
include hB

/-- The path edge `k`. -/
theorem G1_path {k : ℕ} (hk : k < L) :
    G1 p L G0 (some (rlab (blab k))) (ed (!par (blab k)) (.inl (p (k + 1))) (.inl (p k))).1
      (ed (!par (blab k)) (.inl (p (k + 1))) (.inl (p k))).2 := by
  have := (hB.path (blab k) (blab_cases k) _ _).2 ⟨k, hk, rfl, rfl⟩
  left
  generalize (!par (blab k)) = b at this ⊢
  cases b <;> simp only [ed, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
    exact ⟨_, _, rfl, rfl, this⟩

/-- Path edges of `G1`. -/
theorem G1_rlab {x : RSym} (hx : x = alpha ∨ x = beta0 ∨ x = beta1) {s v : GY X}
    (h : G1 p L G0 (some (rlab x)) s v) :
    ∃ k < L, blab k = x ∧ (s, v) = ed (!par x) (.inl (p (k + 1))) (.inl (p k)) := by
  rcases h with ⟨s0, v0, rfl, rfl, h⟩ | ⟨t, i, j, -, -, -, -, hl, -⟩ | ⟨t, i, j, -, -, -, -, hl, -⟩
  · obtain ⟨k, hk, hbx, he⟩ := (hB.path x hx s0 v0).1 h
    refine ⟨k, hk, hbx, ?_⟩
    cases h' : (!par x) <;> simp only [ed, h', Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq] at he ⊢ <;> rw [he.1, he.2] <;> simp
  · exact absurd (Option.some_injective _ hl) (glab_ne_rlab _ _).symm
  · exact absurd (Option.some_injective _ hl) (glab_ne_rlab _ _).symm

/-- Grid edges of `G1`. -/
theorem G1_glab {g : GLab} {s v : GY X} (h : G1 p L G0 (some (glab g)) s v) :
    (∃ t i j, tOK L t ∧ i < 2 * t + 1 ∧ 1 ≤ j ∧ j ≤ 2 * t + 1 ∧ g = hlab (2 * t + 1) i j ∧
      (s, v) = ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t (i + 1) j)) ∨
    (∃ t i j, tOK L t ∧ 1 ≤ i ∧ i ≤ 2 * t + 1 ∧ j < 2 * t + 1 ∧ g = vlab (2 * t + 1) i j ∧
      (s, v) = ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t i (j + 1))) := by
  rcases h with ⟨s0, v0, -, -, h⟩ | ⟨t, i, j, h1, h2, h3, h4, hl, he⟩ | ⟨t, i, j, h1, h2, h3, h4, hl, he⟩
  · exact absurd h (hB.noGrid _ _ _)
  · exact Or.inl ⟨t, i, j, h1, h2, h3, h4, glab_inj (Option.some_injective _ hl), he⟩
  · exact Or.inr ⟨t, i, j, h1, h2, h3, h4, glab_inj (Option.some_injective _ hl), he⟩

omit hB in
theorem par_blab_m {t i : ℕ} (hi : i < 2 * t + 1) :
    (!par (blab (2 * t + 1 - 1 - i))) = decide (i % 2 = 0) := by
  rw [par_blab]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

/-- The four edges of a square of a grid. -/
theorem sq_edges {t i j : ℕ} (ht : tOK L t) (hi : i < 2 * t + 1) (hj : j < 2 * t + 1) :
    G1 p L G0 (some (labS (2 * t + 1) (2 * t + 1) i j))
        (ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t (i + 1) j)).1
        (ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t (i + 1) j)).2 ∧
    G1 p L G0 (some (labE (2 * t + 1) (2 * t + 1) i j))
        (ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t i (j + 1))).1
        (ed (decide ((i + j) % 2 = 0)) (gvx p t i j) (gvx p t i (j + 1))).2 ∧
    G1 p L G0 (some (labW (2 * t + 1) i j))
        (ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t (i + 1) j)).1
        (ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t (i + 1) j)).2 ∧
    G1 p L G0 (some (labN (2 * t + 1) i j))
        (ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t i (j + 1))).1
        (ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t i (j + 1))).2 := by
  obtain ⟨ht1, htL⟩ := ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hk := G1_path hB (k := 2 * t + 1 - 1 - i) (by omega)
      rw [par_blab_m hi] at hk
      simp only [labS, if_true, Nat.add_zero]
      rw [gvx_j0, gvx_j0, show 2 * t + 1 - (i + 1) = 2 * t + 1 - 1 - i by omega,
        show 2 * t + 1 - i = 2 * t + 1 - 1 - i + 1 by omega]
      exact hk
    · simp only [labS, if_neg hj0.ne']
      exact Or.inr (Or.inl ⟨t, i, j, ⟨ht1, htL⟩, hi, hj0, by omega, rfl, rfl⟩)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hk := G1_path hB (k := 2 * t + 1 - 1 - j) (by omega)
      rw [par_blab_m hj] at hk
      simp only [labE, if_true, Nat.zero_add]
      rw [gvx_i0, gvx_i0, show 2 * t + 1 - (j + 1) = 2 * t + 1 - 1 - j by omega,
        show 2 * t + 1 - j = 2 * t + 1 - 1 - j + 1 by omega]
      exact hk
    · simp only [labE, if_neg hi0.ne']
      exact Or.inr (Or.inr ⟨t, i, j, ⟨ht1, htL⟩, hi0, by omega, hj, rfl, rfl⟩)
  · have e : ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t (i + 1) j) =
        ed (decide ((i + 1 + j) % 2 = 0)) (gvx p t (i + 1) j) (gvx p t (i + 1) (j + 1)) := by
      rw [ed_flip]; congr 1
      rcases Nat.mod_two_eq_zero_or_one (i + j) with h | h <;> simp [h] <;> omega
    rw [e]
    exact Or.inr (Or.inr ⟨t, i + 1, j, ⟨ht1, htL⟩, by omega, by omega, hj, rfl, rfl⟩)
  · have e : ed (decide ((i + j) % 2 = 0)) (gvx p t (i + 1) (j + 1)) (gvx p t i (j + 1)) =
        ed (decide ((i + (j + 1)) % 2 = 0)) (gvx p t i (j + 1)) (gvx p t (i + 1) (j + 1)) := by
      rw [ed_flip]; congr 1
      rcases Nat.mod_two_eq_zero_or_one (i + j) with h | h <;> simp [h] <;> omega
    rw [e]
    exact Or.inr (Or.inl ⟨t, i, j + 1, ⟨ht1, htL⟩, hi, by omega, by omega, rfl, rfl⟩)

/-- **RHS**: two output edges of a rule meeting as in the rule are the W and N edges of a
square. -/
theorem rhs_square {r : GRule} (hr : r ∈ gridRules) {w x x' : GY X}
    (h3 : G1 p L G0 r.l3 (ed r.amp w x).1 (ed r.amp w x).2)
    (h4 : G1 p L G0 r.l4 (ed r.amp w x').1 (ed r.amp w x').2) :
    ∃ t i j, tOK L t ∧ i < 2 * t + 1 ∧ j < 2 * t + 1 ∧ r = sqRule (2 * t + 1) (2 * t + 1) i j ∧
      w = gvx p t (i + 1) (j + 1) ∧ x = gvx p t (i + 1) j ∧ x' = gvx p t i (j + 1) := by
  obtain ⟨g3, g4, e3, e4, d3, d4⟩ := rhs_shape hr
  rw [e3] at h3; rw [e4] at h4
  rcases G1_glab hB h3 with ⟨t, i, j, -, -, -, -, rfl, -⟩ | ⟨t, i, j, ht, hi1, him, hj, rfl, he3⟩
  · exact absurd d3 (hlab_dir_ne_dW _ _ _ _)
  rcases G1_glab hB h4 with ⟨t', i', j', ht', hi', hj1', hjm', rfl, he4⟩ |
    ⟨t', i', j', -, -, -, -, rfl, -⟩
  swap
  · exact absurd d4 (vlab_dir_ne_dN _ _ _ _)
  have a3 := vlab_dir_dW d3
  have a4 := hlab_dir_dN d4
  rw [Prod.mk.eta, a3, ← ed_flip] at he3
  rw [Prod.mk.eta, a4, ← ed_flip] at he4
  obtain ⟨hx3, hw3⟩ := Green.ed_inj' he3
  obtain ⟨hx4, hw4⟩ := Green.ed_inj' he4
  rw [hw3, gvx_in (by omega) (by omega)] at hw4
  rw [gvx_in (by omega) (by omega)] at hw4
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hw4
  obtain ⟨rfl, hii, hjj⟩ := hw4
  obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
  have hi' : i' = i0 := by omega
  subst hi' hjj
  refine ⟨t, i', j, ht, by omega, hj, ?_, hw3, hx3, hx4⟩
  have ht1 := ht.1
  have hmem := sqRule_mem (m := 2 * t + 1) (m' := 2 * t + 1) (i := i') (j := j) (by omega)
    (by omega) (by omega) (by omega) (by omega) hj
  refine gridRules_rhs_fun r hr _ hmem ?_ ?_ ?_
  · rw [a3]; simp only [sqRule]
    rcases Nat.mod_two_eq_zero_or_one (i' + j) with h | h <;> simp [h] <;> omega
  · rw [e3]; rfl
  · rw [e4]; rfl

omit hB in
theorem blab_beta0 {k : ℕ} (h : blab k = beta0) : k % 2 = 0 ∧ k ≠ 0 := by
  rcases k with _ | k
  · simp [blab] at h
  · simp only [blab] at h; split_ifs at h with h' <;> simp_all <;> omega

omit hB in
theorem x0_cases (k a : Bool) :
    let x0 := if k then (if a then alpha else beta0) else beta1
    (x0 = alpha ∨ x0 = beta0 ∨ x0 = beta1) ∧ (!par x0) = k := by
  cases k <;> cases a <;> simp [par]

omit hB in
/-- The rule of a square is in the list. -/
theorem sq_mem {t i j : ℕ} (ht : tOK L t) (hi : i < 2 * t + 1) (hj : j < 2 * t + 1) :
    sqRule (2 * t + 1) (2 * t + 1) i j ∈ gridRules := by
  have := ht.1
  exact sqRule_mem (by omega) (by omega) (by omega) (by omega) hi hj

omit hB in
theorem ed_pair {Z : Type} {b : Bool} {w x : Z} {q : Z × Z} (h : ((ed b w x).1, (ed b w x).2) = q) :
    ed b w x = q := by rw [← h]

/-- **LHS**: two input edges of a rule meeting as in the rule are the S and E edges of a
square. -/
theorem lhs_square {r : GRule} (hr : r ∈ gridRules) {w x x' : GY X}
    (h1 : G1 p L G0 r.l1 (ed r.amp w x).1 (ed r.amp w x).2)
    (h2 : G1 p L G0 r.l2 (ed r.amp w x').1 (ed r.amp w x').2) :
    ∃ t i j, tOK L t ∧ i < 2 * t + 1 ∧ j < 2 * t + 1 ∧ r = sqRule (2 * t + 1) (2 * t + 1) i j ∧
      w = gvx p t i j ∧ x = gvx p t (i + 1) j ∧ x' = gvx p t i (j + 1) := by
  rcases mem_gridRules hr with rfl | ⟨k, Θ, Ω, X0, Y0, rfl⟩ | ⟨k, a, X0, rfl⟩ | ⟨k, a, X0, rfl⟩
  · -- trigger
    obtain ⟨k1, hk1, hb1, he1⟩ := G1_rlab hB (Or.inr (Or.inl rfl)) h1
    obtain ⟨k2, hk2, hb2, he2⟩ := G1_rlab hB (Or.inr (Or.inl rfl)) h2
    simp only [trigger, par, Bool.not_false] at he1 he2
    obtain ⟨hw1, hx1⟩ := Green.ed_inj' (ed_pair he1)
    obtain ⟨hw2, hx2⟩ := Green.ed_inj' (ed_pair he2)
    rw [hw1] at hw2
    have hk : k1 = k2 := by
      have := hB.inj (k1 + 1) (k2 + 1) (by omega) (by omega) (Sum.inl_injective hw2); omega
    subst hk
    obtain ⟨hev, hne⟩ := blab_beta0 hb1
    obtain ⟨t, rfl⟩ : ∃ t, k1 = 2 * t := ⟨k1 / 2, by omega⟩
    have ht : tOK L t := ⟨by omega, by omega⟩
    refine ⟨t, 0, 0, ht, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · refine gridRules_lhs_fun _ hr _ (sq_mem ht (by omega) (by omega)) rfl ?_ ?_ <;>
        simp only [trigger, sqRule, labS, labE, if_true, Nat.sub_zero,
          show 2 * t + 1 - 1 = 2 * t by omega, hb1]
    · rw [hw1, gvx_i0, Nat.sub_zero]
    · rw [hx1, gvx_j0, show 2 * t + 1 - (0 + 1) = 2 * t by omega]
    · rw [hx2, gvx_i0, show 2 * t + 1 - (0 + 1) = 2 * t by omega]
  · -- interior
    have g1 := h1; have g2 := h2
    simp only [irule] at g1 g2
    rcases G1_glab hB g1 with ⟨t, i, j, ht, hi, hj1, hjm, hg, he1⟩ | ⟨_, _, _, _, _, _, _, hg, _⟩
    swap
    · exact absurd (congrArg GLab.dir hg) (vlab_dir_ne_dS _ _ _ _).symm
    rcases G1_glab hB g2 with ⟨_, _, _, _, _, _, _, hg', _⟩ | ⟨t', i', j', ht', hi1', him', hj', hg', he2⟩
    · exact absurd (congrArg GLab.dir hg') (hlab_dir_ne_dE _ _ _ _).symm
    have k1 := hlab_dir_dS (congrArg GLab.dir hg).symm
    have k2 := vlab_dir_dE (congrArg GLab.dir hg').symm
    have bd1 := congrArg GLab.bd hg
    have bd2 := congrArg GLab.bd hg'
    simp only [hlab, vlab] at bd1 bd2
    have hi0 : i ≠ 0 := by intro h; simp [h] at bd1
    have hj0 : j' ≠ 0 := by intro h; simp [h] at bd2
    rw [Prod.mk.eta, ← k1] at he1; rw [Prod.mk.eta, ← k2] at he2
    obtain ⟨hw1, hx1⟩ := Green.ed_inj' he1
    obtain ⟨hw2, hx2⟩ := Green.ed_inj' he2
    rw [hw1, gvx_in hi0 (by omega), gvx_in (by omega) hj0] at hw2
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hw2
    obtain ⟨rfl, rfl, rfl⟩ := hw2
    refine ⟨t, i, j, ht, hi, hj', ?_, hw1, hx1, hx2⟩
    refine gridRules_lhs_fun _ hr _ (sq_mem ht hi hj') ?_ ?_ ?_
    · simp only [irule, sqRule]; exact k1
    · simp only [irule, sqRule, labS, if_neg (show j ≠ 0 by omega), hg]
    · simp only [irule, sqRule, labE, if_neg hi0, hg']
  · -- southern strip
    obtain ⟨hx0, hpar⟩ := x0_cases k a
    have g1 := h1; have g2 := h2
    simp only [srule] at g1 g2
    obtain ⟨k1, hk1, hb1, he1⟩ := G1_rlab hB hx0 g1
    rw [hpar] at he1
    obtain ⟨hw1, hx1⟩ := Green.ed_inj' (ed_pair he1)
    rcases G1_glab hB g2 with ⟨_, _, _, _, _, _, _, hg', _⟩ | ⟨t, i, j, ht, hi1, him, hj, hg', he2⟩
    · exact absurd (congrArg GLab.dir hg') (hlab_dir_ne_dE _ _ _ _).symm
    have k2 := vlab_dir_dE (congrArg GLab.dir hg').symm
    have bd2 := congrArg GLab.bd hg'
    simp only [vlab] at bd2
    have hj0 : j = 0 := by by_contra h; simp [h] at bd2
    subst hj0
    rw [Prod.mk.eta, ← k2] at he2
    obtain ⟨hw2, hx2⟩ := Green.ed_inj' he2
    rw [hw1, gvx_j0] at hw2
    have ht2 := ht.2
    have hk : k1 + 1 = 2 * t + 1 - i := hB.inj _ _ (by omega) (by omega) (Sum.inl_injective hw2)
    refine ⟨t, i, 0, ht, by omega, by have := ht.1; omega, ?_, ?_, ?_, hx2⟩
    · refine gridRules_lhs_fun _ hr _ (sq_mem ht (by omega) (by have := ht.1; omega)) ?_ ?_ ?_
      · simp only [srule, sqRule]; exact k2
      · simp only [srule, sqRule, labS, if_true, show 2 * t + 1 - 1 - i = k1 by omega, hb1]
      · simp only [srule, sqRule, labE, if_neg (show i ≠ 0 by omega), hg']
    · rw [hw1, gvx_j0, hk]
    · rw [hx1, gvx_j0]; try (congr 2; omega)
  · -- eastern strip
    obtain ⟨hx0, hpar⟩ := x0_cases k a
    have g1 := h1; have g2 := h2
    simp only [erule] at g1 g2
    obtain ⟨k1, hk1, hb1, he1⟩ := G1_rlab hB hx0 g2
    rw [hpar] at he1
    obtain ⟨hw1, hx1⟩ := Green.ed_inj' (ed_pair he1)
    rcases G1_glab hB g1 with ⟨t, i, j, ht, hi, hj1, hjm, hg, he2⟩ | ⟨_, _, _, _, _, _, _, hg, _⟩
    swap
    · exact absurd (congrArg GLab.dir hg) (vlab_dir_ne_dS _ _ _ _).symm
    have k2 := hlab_dir_dS (congrArg GLab.dir hg).symm
    have bd2 := congrArg GLab.bd hg
    simp only [hlab] at bd2
    have hi0 : i = 0 := by by_contra h; simp [h] at bd2
    subst hi0
    rw [Prod.mk.eta, ← k2] at he2
    obtain ⟨hw2, hx2⟩ := Green.ed_inj' he2
    rw [hw1, gvx_i0] at hw2
    have ht2 := ht.2
    have hk : k1 + 1 = 2 * t + 1 - j := hB.inj _ _ (by omega) (by omega) (Sum.inl_injective hw2)
    refine ⟨t, 0, j, ht, by have := ht.1; omega, by omega, ?_, ?_, hx2, ?_⟩
    · refine gridRules_lhs_fun _ hr _ (sq_mem ht (by have := ht.1; omega) (by omega)) ?_ ?_ ?_
      · simp only [erule, sqRule]; exact k2
      · simp only [erule, sqRule, labS, if_neg (show j ≠ 0 by omega), hg]
      · simp only [erule, sqRule, labE, if_true, show 2 * t + 1 - 1 - j = k1 by omega, hb1]
    · rw [hw1, gvx_i0, hk]
    · rw [hx1, gvx_i0]; try (congr 2; omega)

/-- **The grid rules hold in the base graph with its grids.** -/
theorem G1_sat {r : GRule} (hr : r ∈ gridRules) : r.Sat (G1 p L G0) := by
  intro u u'
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨t, i, j, ht, hi, hj, rfl, rfl, rfl, rfl⟩ := lhs_square hB hr h1 h2
    obtain ⟨-, -, eW, eN⟩ := sq_edges hB ht hi hj
    exact ⟨_, eW, eN⟩
  · rintro ⟨w, h3, h4⟩
    obtain ⟨t, i, j, ht, hi, hj, rfl, rfl, rfl, rfl⟩ := rhs_square hB hr h3 h4
    obtain ⟨eS, eE, -, -⟩ := sq_edges hB ht hi hj
    exact ⟨_, eS, eE⟩

/-- **No 1-2 pattern.** -/
theorem G1_no12 : ¬ Pattern12 (G1 p L G0) := by
  rintro ⟨x, x', y, h1, h2⟩
  have e1 : (1 : ℕ) = glab g1 := by simp [glab]
  have e2 : (2 : ℕ) = glab g2 := by simp [glab, g1, g2]
  rw [e1] at h1; rw [e2] at h2
  rcases G1_glab hB h1 with ⟨_, _, _, _, _, _, _, hg, _⟩ | ⟨t, i, j, ht, hi1, him, hj, hg, he1⟩
  · have := congrArg GLab.dir hg; simp only [g1, hlab] at this; split_ifs at this
  rcases G1_glab hB h2 with ⟨t', i', j', ht', hi', hj1', hjm', hg', he2⟩ | ⟨_, _, _, _, _, _, _, hg', _⟩
  swap
  · have := congrArg GLab.dir hg'; simp only [g2, vlab] at this; split_ifs at this
  have d1 := congrArg GLab.dir hg
  have t1 := congrArg GLab.tag hg
  have x1 := congrArg GLab.dg hg
  have d2 := congrArg GLab.dir hg'
  have t2 := congrArg GLab.tag hg'
  simp only [g1, g2, vlab, hlab] at d1 t1 x1 d2 t2
  have p1 : (i + j) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (i + j) with h | h
    · rw [if_pos h] at d1; cases d1
    · exact h
  have p2 : (i' + j') % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (i' + j') with h | h
    · rw [if_pos h] at d2; cases d2
    · exact h
  have hj' : j = 2 * t + 1 - 1 := by simpa using t1.symm
  have hi'' : i' = 2 * t' + 1 - 1 := by simpa using t2.symm
  rw [show decide ((i + j) % 2 = 0) = false by simp; omega] at he1
  rw [show decide ((i' + j') % 2 = 0) = false by simp; omega] at he2
  simp only [ed, Bool.false_eq_true, if_false, Prod.mk.injEq] at he1 he2
  have ey : y = .inr (t, i, j + 1) := by rw [he1.2, gvx_in (by omega) (by omega)]
  have ey' : y = .inr (t', i' + 1, j') := by rw [he2.2, gvx_in (by omega) (by omega)]
  rw [ey] at ey'
  simp only [Sum.inr.injEq, Prod.mk.injEq] at ey'
  obtain ⟨htt, hii, hjj⟩ := ey'
  subst htt
  have x1' : ¬ (i = j ∨ i = j + 1) := by simpa using x1.symm
  omega

end Grid

end L2
