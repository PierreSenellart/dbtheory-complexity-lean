import Proof.Construction
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Computability.Complexity.Problems.SubsetSum.Digits

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Finset

/-! ### Lists of pairs -/

theorem pair_length (f g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap fun i => [f i, g i]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    ring

theorem pair_getD (f g : ℕ → ℕ) (n : ℕ) :
    ∀ i < n, ((List.range n).flatMap fun i => [f i, g i]).getD (2 * i) 0 = f i ∧
      ((List.range n).flatMap fun i => [f i, g i]).getD (2 * i + 1) 0 = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [pair_length]; omega),
        List.getD_append _ _ _ _ (by rw [pair_length]; omega)]
      exact ih i h
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [pair_length]),
        List.getD_append_right _ _ _ _ (by rw [pair_length]; omega), pair_length]
      simp

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), g k = ∑ i ∈ range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-! ### The numbers of the construction -/

section

variable (ψ : CNF ℕ)

/-- Indicator of `covers`. -/
def cov (i : ℕ) (b : Bool) (j : ℕ) : ℕ := if ThreeSAT.covers ψ i b j then 1 else 0

theorem length_nums : (nums ψ).length = 2 * ψ.distinctVars.length + 2 * ψ.length := by
  unfold nums
  rw [List.length_append, pair_length, pair_length]

theorem nums_lit {i : ℕ} (hi : i < ψ.distinctVars.length) :
    (nums ψ).getD (2 * i) 0 = ThreeSAT.octal (ThreeSAT.literalDigits ψ i true) ∧
      (nums ψ).getD (2 * i + 1) 0 = ThreeSAT.octal (ThreeSAT.literalDigits ψ i false) := by
  unfold nums
  rw [List.getD_append _ _ _ _ (by rw [pair_length]; omega),
    List.getD_append _ _ _ _ (by rw [pair_length]; omega)]
  exact pair_getD _ _ _ i hi

theorem nums_slack {j : ℕ} (hj : j < ψ.length) :
    (nums ψ).getD (2 * ψ.distinctVars.length + 2 * j) 0 = 8 ^ (ψ.distinctVars.length + j) ∧
      (nums ψ).getD (2 * ψ.distinctVars.length + 2 * j + 1) 0 = 2 * 8 ^ (ψ.distinctVars.length + j) := by
  unfold nums
  rw [List.getD_append_right _ _ _ _ (by rw [pair_length]; omega),
    List.getD_append_right _ _ _ _ (by rw [pair_length]; omega), pair_length,
    show 2 * ψ.distinctVars.length + 2 * j - 2 * ψ.distinctVars.length = 2 * j by omega,
    show 2 * ψ.distinctVars.length + 2 * j + 1 - 2 * ψ.distinctVars.length = 2 * j + 1 by omega]
  exact pair_getD _ _ _ j hj

theorem octal_literalDigits (i : ℕ) (b : Bool) :
    ThreeSAT.octal (ThreeSAT.literalDigits ψ i b) =
      8 ^ i + ∑ j ∈ range (ψ.length), cov ψ i b j * 8 ^ (ψ.distinctVars.length + j) := by
  unfold ThreeSAT.octal ThreeSAT.literalDigits
  simp only [List.map_cons, List.sum_cons, add_right_inj]
  show _ = ∑ j ∈ range ψ.length, cov ψ i b j * 8 ^ (ψ.distinctVars.length + j)
  generalize ψ.length = C
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.map_append, List.sum_append,
      ih, sum_range_succ]
    congr 1
    unfold cov
    by_cases h : ThreeSAT.covers ψ i b C <;> simp [h]


/-- The sum of the numbers selected by `u` (a `0/1` vector indexed by `ℕ`). -/
def xs (u : ℕ → ℕ) : ℕ := ∑ k ∈ range (nums ψ).length, u k * (nums ψ).getD k 0

/-- Number of selected literal numbers with digit one at clause position `j`. -/
def litPart (u : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range ψ.distinctVars.length, (u (2 * i) * cov ψ i true j + u (2 * i + 1) * cov ψ i false j)

/-- Digit at clause position `j`. -/
def cd (u : ℕ → ℕ) (j : ℕ) : ℕ :=
  litPart ψ u j + u (2 * ψ.distinctVars.length + 2 * j) +
    2 * u (2 * ψ.distinctVars.length + 2 * j + 1)

theorem xs_eq (u : ℕ → ℕ) :
    xs ψ u = ∑ i ∈ range ψ.distinctVars.length, (u (2 * i) + u (2 * i + 1)) * 8 ^ i +
      ∑ j ∈ range ψ.length, cd ψ u j * 8 ^ (ψ.distinctVars.length + j) := by
  set V := ψ.distinctVars.length with hV
  unfold xs
  rw [length_nums, sum_range_add, sum_range_two_mul, sum_range_two_mul]
  have h1 : ∑ i ∈ range V, (u (2 * i) * (nums ψ).getD (2 * i) 0 +
      u (2 * i + 1) * (nums ψ).getD (2 * i + 1) 0) =
      ∑ i ∈ range V, (u (2 * i) + u (2 * i + 1)) * 8 ^ i +
      ∑ j ∈ range ψ.length, litPart ψ u j * 8 ^ (V + j) := by
    rw [sum_congr rfl fun i hi => by
      rw [(nums_lit ψ (mem_range.1 hi)).1, (nums_lit ψ (mem_range.1 hi)).2,
        octal_literalDigits, octal_literalDigits]]
    unfold litPart
    simp only [mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm (s := range V) (t := range ψ.length)
      (f := fun i j => u (2 * i) * (cov ψ i true j * 8 ^ (V + j))),
      sum_comm (s := range V) (t := range ψ.length)
      (f := fun i j => u (2 * i + 1) * (cov ψ i false j * 8 ^ (V + j)))]
    simp only [mul_assoc]
    ring
  have h2 : ∑ j ∈ range ψ.length, (u (2 * V + 2 * j) * (nums ψ).getD (2 * V + 2 * j) 0 +
      u (2 * V + (2 * j + 1)) * (nums ψ).getD (2 * V + (2 * j + 1)) 0) =
      ∑ j ∈ range ψ.length, (u (2 * V + 2 * j) + 2 * u (2 * V + 2 * j + 1)) * 8 ^ (V + j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [show 2 * V + (2 * j + 1) = 2 * V + 2 * j + 1 by ring,
      (nums_slack ψ (mem_range.1 hj)).1, (nums_slack ψ (mem_range.1 hj)).2]
    ring
  rw [h1, h2]
  unfold cd
  simp only [add_mul, sum_add_distrib]
  ring


theorem tgt_eq : tgt ψ = ∑ i ∈ range ψ.distinctVars.length, 1 * 8 ^ i +
    ∑ j ∈ range ψ.length, 4 * 8 ^ (ψ.distinctVars.length + j) := by
  unfold tgt
  rw [List.sum_map_range_eq_sum_range, List.sum_map_range_eq_sum_range]
  simp

/-- Two-block digit sums. -/
theorem two_block (V C : ℕ) (a c : ℕ → ℕ) :
    ∑ i ∈ range V, a i * 8 ^ i + ∑ j ∈ range C, c j * 8 ^ (V + j) =
      ∑ p ∈ range (V + C), (if p < V then a p else c (p - V)) * 8 ^ p := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun p hp => by simp [mem_range.1 hp]
  · exact sum_congr rfl fun j _ => by simp

theorem mem_vars_of_mem {j : ℕ} {l : Literal ℕ} (hl : l ∈ ψ.getD j []) :
    l.1 ∈ ψ.distinctVars := by
  refine CNF.mem_distinctVars.2 ?_
  rcases Nat.lt_or_ge j ψ.length with hj | hj
  · exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getD_mem [] hj, hl⟩, rfl⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj] at hl
    simp at hl

theorem covers_iff {i : ℕ} {b : Bool} {j : ℕ} :
    ThreeSAT.covers ψ i b j = true ↔
      ∃ l ∈ ψ.getD j [], ψ.distinctVars.idxOf l.1 = i ∧ l.2 = b := by
  simp [ThreeSAT.covers]

/-- A clause covers at most as many literal numbers as it has literals. -/
theorem sum_cov_le (j : ℕ) :
    ∑ i ∈ range ψ.distinctVars.length, (cov ψ i true j + cov ψ i false j) ≤
      (ψ.getD j []).length := by
  classical
  have h : ∑ i ∈ range ψ.distinctVars.length, (cov ψ i true j + cov ψ i false j) =
      #{p ∈ range ψ.distinctVars.length ×ˢ (univ : Finset Bool) |
        ThreeSAT.covers ψ p.1 p.2 j = true} := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [cov]
  rw [h]
  calc #{p ∈ range ψ.distinctVars.length ×ˢ (univ : Finset Bool) |
        ThreeSAT.covers ψ p.1 p.2 j = true}
      ≤ #(((ψ.getD j []).map fun l => (ψ.distinctVars.idxOf l.1, l.2)).toFinset) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨l, hl, hi, hb⟩ := (covers_iff ψ).1 (mem_filter.1 hp).2
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, by rw [hi, hb]⟩)
    _ ≤ _ := (List.toFinset_card_le _).trans (List.length_map ..).le

theorem cov_le_one (i : ℕ) (b : Bool) (j : ℕ) : cov ψ i b j ≤ 1 := by
  unfold cov; split <;> omega

/-- **No carries.** For a `0/1` selection and clauses of at most three literals, the selected
numbers sum to the target exactly when every variable position holds one selected literal
number and every clause position has digit four. -/
theorem xs_eq_tgt_iff (hψ : ∀ c ∈ ψ, c.length ≤ 3) {u : ℕ → ℕ} (hu : ∀ k, u k ≤ 1) :
    xs ψ u = tgt ψ ↔ (∀ i < ψ.distinctVars.length, u (2 * i) + u (2 * i + 1) = 1) ∧
      ∀ j < ψ.length, cd ψ u j = 4 := by
  rw [xs_eq, tgt_eq, two_block, two_block, Nat.sum_range_mul_pow_inj]
  · constructor
    · intro h
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have := h i (by omega)
        simpa [hi] using this
      · have := h (ψ.distinctVars.length + j) (by omega)
        simpa using this
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpV : p < ψ.distinctVars.length
      · simp [hpV, h1 p hpV]
      · simp only [hpV, ite_false]
        exact h2 _ (by omega)
  · intro p hp
    split
    · have := hu (2 * p); have := hu (2 * p + 1); omega
    · have hlit : litPart ψ u (p - ψ.distinctVars.length) ≤ 3 := by
        unfold litPart
        refine le_trans (sum_le_sum fun i _ => ?_) ((sum_cov_le ψ (p - ψ.distinctVars.length)).trans
          (hψ _ (List.getD_mem [] (by omega))))
        have := hu (2 * i); have := hu (2 * i + 1)
        have := cov_le_one ψ i true (p - ψ.distinctVars.length); have := cov_le_one ψ i false (p - ψ.distinctVars.length)
        nlinarith
      unfold cd
      have := hu (2 * ψ.distinctVars.length + 2 * (p - ψ.distinctVars.length)); have := hu (2 * ψ.distinctVars.length + 2 * (p - ψ.distinctVars.length) + 1)
      omega
  · intro p hp
    split <;> omega


/-! ### Satisfying assignments and selections -/

theorem idxOf_getD {i : ℕ} (hi : i < ψ.distinctVars.length) :
    ψ.distinctVars.idxOf (ψ.distinctVars.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  simp [CNF.nodup_distinctVars ψ]

theorem getD_idxOf {v : ℕ} (hv : v ∈ ψ.distinctVars) :
    ψ.distinctVars.getD (ψ.distinctVars.idxOf v) 0 = v := by
  have hidx : ψ.distinctVars.idxOf v < ψ.distinctVars.length := List.idxOf_lt_length_iff.2 hv
  rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]

theorem getD_mem {i : ℕ} (hi : i < ψ.distinctVars.length) :
    ψ.distinctVars.getD i 0 ∈ ψ.distinctVars := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- Number of literal numbers made true by `σ` covering clause `j`. -/
def cnt (σ : ℕ → Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ range ψ.distinctVars.length, cov ψ i (σ (ψ.distinctVars.getD i 0)) j

/-- The selection of an assignment: the true literal of each variable, and the slack numbers
completing each clause digit to four. -/
def F (σ : ℕ → Bool) (k : ℕ) : ℕ :=
  if k < 2 * ψ.distinctVars.length then
    (if σ (ψ.distinctVars.getD (k / 2) 0) = (k % 2 == 0) then 1 else 0)
  else if k % 2 = 0 then (4 - cnt ψ σ ((k - 2 * ψ.distinctVars.length) / 2)) % 2
  else (4 - cnt ψ σ ((k - 2 * ψ.distinctVars.length) / 2)) / 2 % 2

theorem F_le_one (σ : ℕ → Bool) (k : ℕ) : F ψ σ k ≤ 1 := by
  unfold F
  split
  · split <;> omega
  · split <;> omega

theorem F_lit (σ : ℕ → Bool) {i : ℕ} (hi : i < ψ.distinctVars.length) :
    F ψ σ (2 * i) = (if σ (ψ.distinctVars.getD i 0) = true then 1 else 0) ∧
      F ψ σ (2 * i + 1) = (if σ (ψ.distinctVars.getD i 0) = false then 1 else 0) := by
  have h1 : 2 * i < 2 * ψ.distinctVars.length := by omega
  have h2 : 2 * i + 1 < 2 * ψ.distinctVars.length := by omega
  have h3 : 2 * i / 2 = i := by omega
  have h4 : (2 * i + 1) / 2 = i := by omega
  have h5 : 2 * i % 2 = 0 := by omega
  have h6 : (2 * i + 1) % 2 = 1 := by omega
  simp only [F, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  cases σ (ψ.distinctVars.getD i 0) <;> simp

theorem F_slack (σ : ℕ → Bool) (j : ℕ) :
    F ψ σ (2 * ψ.distinctVars.length + 2 * j) = (4 - cnt ψ σ j) % 2 ∧
      F ψ σ (2 * ψ.distinctVars.length + 2 * j + 1) = (4 - cnt ψ σ j) / 2 % 2 := by
  have h1 : ¬ 2 * ψ.distinctVars.length + 2 * j < 2 * ψ.distinctVars.length := by omega
  have h2 : ¬ 2 * ψ.distinctVars.length + 2 * j + 1 < 2 * ψ.distinctVars.length := by omega
  have h3 : (2 * ψ.distinctVars.length + 2 * j) % 2 = 0 := by omega
  have h4 : ¬ (2 * ψ.distinctVars.length + 2 * j + 1) % 2 = 0 := by omega
  have h5 : (2 * ψ.distinctVars.length + 2 * j - 2 * ψ.distinctVars.length) / 2 = j := by omega
  have h6 : (2 * ψ.distinctVars.length + 2 * j + 1 - 2 * ψ.distinctVars.length) / 2 = j := by
    omega
  simp only [F, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  simp

theorem litPart_of {σ : ℕ → Bool} {u : ℕ → ℕ}
    (h : ∀ i < ψ.distinctVars.length,
      u (2 * i) = (if σ (ψ.distinctVars.getD i 0) = true then 1 else 0) ∧
      u (2 * i + 1) = (if σ (ψ.distinctVars.getD i 0) = false then 1 else 0)) (j : ℕ) :
    litPart ψ u j = cnt ψ σ j := by
  unfold litPart cnt
  refine sum_congr rfl fun i hi => ?_
  rw [(h i (mem_range.1 hi)).1, (h i (mem_range.1 hi)).2]
  cases σ (ψ.distinctVars.getD i 0) <;> simp

theorem cnt_le (hψ : ∀ c ∈ ψ, c.length ≤ 3) (σ : ℕ → Bool) {j : ℕ} (hj : j < ψ.length) :
    cnt ψ σ j ≤ 3 := by
  refine le_trans (sum_le_sum fun i _ => ?_) ((sum_cov_le ψ j).trans
    (hψ _ (List.getD_mem [] hj)))
  cases σ (ψ.distinctVars.getD i 0) <;> simp

theorem cnt_pos_iff (σ : ℕ → Bool) (j : ℕ) :
    0 < cnt ψ σ j ↔ ∃ l ∈ ψ.getD j [], σ l.1 = l.2 := by
  unfold cnt
  rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨i, hi, hpos⟩
    have hc : ThreeSAT.covers ψ i (σ (ψ.distinctVars.getD i 0)) j = true := by
      by_contra h
      simp only [cov, h] at hpos
      simp at hpos
    obtain ⟨l, hl, hli, hlb⟩ := (covers_iff ψ).1 hc
    refine ⟨l, hl, ?_⟩
    rw [hlb, ← hli, getD_idxOf ψ (mem_vars_of_mem ψ hl)]
  · rintro ⟨l, hl, hσ⟩
    have hv := mem_vars_of_mem ψ hl
    refine ⟨ψ.distinctVars.idxOf l.1, mem_range.2 (List.idxOf_lt_length_iff.2 hv), ?_⟩
    have hc : ThreeSAT.covers ψ (ψ.distinctVars.idxOf l.1)
        (σ (ψ.distinctVars.getD (ψ.distinctVars.idxOf l.1) 0)) j = true := by
      rw [getD_idxOf ψ hv]
      exact (covers_iff ψ).2 ⟨l, hl, rfl, hσ.symm⟩
    simp only [cov, hc]
    simp

theorem eval_iff_cnt (σ : ℕ → Bool) :
    ψ.eval σ = true ↔ ∀ j < ψ.length, 0 < cnt ψ σ j := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h j hj
    rw [cnt_pos_iff]
    exact (Clause.eval_eq_true_iff _ _).1 (h _ (List.getD_mem [] hj))
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have := (cnt_pos_iff ψ σ j).1 (h j hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    exact (Clause.eval_eq_true_iff _ _).2 this


theorem k_cases {V C k : ℕ} (hk : k < 2 * V + 2 * C) :
    (∃ i < V, k = 2 * i ∨ k = 2 * i + 1) ∨ (∃ j < C, k = 2 * V + 2 * j ∨ k = 2 * V + 2 * j + 1) := by
  rcases Nat.lt_or_ge k (2 * V) with h | h
  · exact Or.inl ⟨k / 2, by omega, by omega⟩
  · exact Or.inr ⟨(k - 2 * V) / 2, by omega, by omega⟩

end

/-- Extension by zero of a `0/1` vector. -/
def ext {n : ℕ} (u : Fin n → Fin 2) (k : ℕ) : ℕ := if h : k < n then (u ⟨k, h⟩ : ℕ) else 0

theorem ext_le_one {n : ℕ} (u : Fin n → Fin 2) (k : ℕ) : ext u k ≤ 1 := by
  unfold ext
  split
  · have := (u ⟨k, by assumption⟩).isLt; omega
  · omega

/-- **The digit construction is parsimonious**: the selections of the numbers summing to the
target are as many as the satisfying assignments. -/
theorem card_eq_modelCount (ψ : CNF ℕ) (hψ : ∀ c ∈ ψ, c.length ≤ 3) :
    #{u : Fin (nums ψ).length → Fin 2 | xs ψ (ext u) = tgt ψ} = ψ.modelCount := by
  classical
  have hℓ := length_nums ψ
  let f : (ℕ → Bool) → (Fin (nums ψ).length → Fin 2) := fun σ k =>
    ⟨F ψ σ k, by have := F_le_one ψ σ k; omega⟩
  have hext : ∀ σ k, k < (nums ψ).length → ext (f σ) k = F ψ σ k := by
    intro σ k hk
    simp [ext, hk, f]
  have hfeq : ∀ σ (u : Fin (nums ψ).length → Fin 2), f σ = u ↔
      ∀ k < (nums ψ).length, F ψ σ k = ext u k := by
    intro σ u
    constructor
    · rintro rfl k hk
      rw [hext σ k hk]
    · intro h
      funext k
      apply Fin.ext
      have := h k k.isLt
      simp only [ext, k.isLt, dite_true] at this
      exact this
  symm
  refine CNF.modelCount_eq_card_filter f (fun u => xs ψ (ext u) = tgt ψ) ?_ ?_
  · intro σ τ _ _
    rw [hfeq]
    constructor
    · intro h v hv
      have hv' : v ∈ ψ.distinctVars := CNF.mem_distinctVars.2 hv
      have hi := List.idxOf_lt_length_iff.2 hv'
      have h1 := h (2 * ψ.distinctVars.idxOf v) (by omega)
      rw [hext τ _ (by omega), (F_lit ψ σ hi).1, (F_lit ψ τ hi).1, getD_idxOf ψ hv'] at h1
      cases hσ : σ v <;> cases hτ : τ v <;> simp_all
    · intro h k hk
      rw [hext τ k hk]
      have hag : ∀ i < ψ.distinctVars.length,
          σ (ψ.distinctVars.getD i 0) = τ (ψ.distinctVars.getD i 0) := fun i hi =>
        h _ (CNF.mem_distinctVars.1 (getD_mem ψ hi))
      have hcnt : ∀ j, cnt ψ σ j = cnt ψ τ j := fun j =>
        sum_congr rfl fun i hi => by rw [hag i (mem_range.1 hi)]
      unfold F
      split
      · rw [hag _ (by omega)]
      · rw [hcnt]
  · intro u
    have hu := ext_le_one u
    rw [xs_eq_tgt_iff ψ hψ hu]
    constructor
    · rintro ⟨h1, h2⟩
      let σ : ℕ → Bool := fun v => decide (ext u (2 * ψ.distinctVars.idxOf v) = 1)
      have hσ : ∀ i < ψ.distinctVars.length,
          σ (ψ.distinctVars.getD i 0) = decide (ext u (2 * i) = 1) := by
        intro i hi
        simp only [σ, idxOf_getD ψ hi]
      have hlit : ∀ i < ψ.distinctVars.length,
          ext u (2 * i) = (if σ (ψ.distinctVars.getD i 0) = true then 1 else 0) ∧
          ext u (2 * i + 1) = (if σ (ψ.distinctVars.getD i 0) = false then 1 else 0) := by
        intro i hi
        rw [hσ i hi]
        have := h1 i hi; have := hu (2 * i); have := hu (2 * i + 1)
        by_cases h : ext u (2 * i) = 1
        · simp [h]; omega
        · simp [h]; omega
      have hslack : ∀ j < ψ.length, ext u (2 * ψ.distinctVars.length + 2 * j) +
          2 * ext u (2 * ψ.distinctVars.length + 2 * j + 1) = 4 - cnt ψ σ j := by
        intro j hj
        have := h2 j hj
        unfold cd at this
        rw [litPart_of ψ hlit] at this
        omega
      refine ⟨σ, (eval_iff_cnt ψ σ).2 fun j hj => ?_, (hfeq σ u).2 fun k hk => ?_⟩
      · have := hslack j hj
        have := hu (2 * ψ.distinctVars.length + 2 * j)
        have := hu (2 * ψ.distinctVars.length + 2 * j + 1)
        omega
      · rcases k_cases (hℓ ▸ hk) with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩
        · rw [(F_lit ψ σ hi).1, (hlit i hi).1]
        · rw [(F_lit ψ σ hi).2, (hlit i hi).2]
        · rw [(F_slack ψ σ j).1]
          have := hslack j hj
          have := hu (2 * ψ.distinctVars.length + 2 * j)
          have := hu (2 * ψ.distinctVars.length + 2 * j + 1)
          omega
        · rw [(F_slack ψ σ j).2]
          have := hslack j hj
          have := hu (2 * ψ.distinctVars.length + 2 * j)
          have := hu (2 * ψ.distinctVars.length + 2 * j + 1)
          omega
    · rintro ⟨σ, hsat, rfl⟩
      have hlit : ∀ i < ψ.distinctVars.length,
          ext (f σ) (2 * i) = (if σ (ψ.distinctVars.getD i 0) = true then 1 else 0) ∧
          ext (f σ) (2 * i + 1) = (if σ (ψ.distinctVars.getD i 0) = false then 1 else 0) := by
        intro i hi
        rw [hext σ _ (by omega), hext σ _ (by omega)]
        exact F_lit ψ σ hi
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [(hlit i hi).1, (hlit i hi).2]
        cases σ (ψ.distinctVars.getD i 0) <;> simp
      · unfold cd
        rw [litPart_of ψ hlit, hext σ _ (by omega), hext σ _ (by omega), (F_slack ψ σ j).1,
          (F_slack ψ σ j).2]
        have := cnt_le ψ hψ σ hj
        have := (eval_iff_cnt ψ σ).1 hsat j hj
        omega

end Proof
