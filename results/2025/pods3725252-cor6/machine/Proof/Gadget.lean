import Proof.Hypergraph
import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# A hypergraph whose independent sets count satisfying assignments modulo `2^(m+1)`

For a formula `ψ` whose variables are `0, …, m-1`, the hypergraph `PK m ψ` on
`nK m = m (m+3) + 2` vertices has, for each variable `i`, a block of `s = m + 3` vertices
`aᵢ = i s` ("`xᵢ` is true"), `bᵢ = i s + 1` ("`xᵢ` is false") and `yᵢⱼ = i s + 2 + j`
(`j ≤ m`), plus two dummy vertices `m s` and `m s + 1`. Its hyperedges are `{aᵢ, bᵢ}`,
`{aᵢ, yᵢⱼ}`, `{bᵢ, yᵢⱼ}`, for each clause the set of vertices of its false literals, and the
singletons of the dummy vertices.

An independent set is a partial assignment falsifying no clause, together with any set of
`y`-vertices of the unassigned variables. Those with every variable assigned correspond to the
satisfying assignments; the others come in groups of `2^(m+1)` (the `y`-vertices of an unassigned
variable are free). Hence the number of independent sets is `#SAT(ψ)` modulo `2^(m+1)`.
-/

namespace MCSProof

open Finset Cslib.Logic.PL

/-- Size of a variable block. -/
def bsz (m : ℕ) : ℕ := m + 3

/-- Number of vertices. -/
def nK (m : ℕ) : ℕ := m * bsz m + 2

def pairE (s i : ℕ) : ℕ → Bool := fun k => k / s == i && decide (k % s < 2)

def gadE (s c i j : ℕ) : ℕ → Bool := fun k => k / s == i && (k % s == c || k % s == j + 2)

def clauseE (s : ℕ) (C : Clause ℕ) : ℕ → Bool :=
  fun k => decide (k % s < 2) && C.contains (k / s, k % s == 1)

def dumE (N : ℕ) : ℕ → Bool := fun k => k == N

/-- The hyperedges of the gadget hypergraph, with blocks of size `s`. -/
def PKs (m s : ℕ) (ψ : CNF ℕ) : List (ℕ → Bool) :=
  (List.range m).map (pairE s) ++
  (List.range m).flatMap (fun i => (List.range (m + 1)).flatMap fun j =>
    [gadE s 0 i j, gadE s 1 i j]) ++
  ψ.map (clauseE s) ++ [dumE (m * s), dumE (m * s + 1)]

/-- The hyperedges of the gadget hypergraph. -/
def PK (m : ℕ) (ψ : CNF ℕ) : List (ℕ → Bool) := PKs m (bsz m) ψ

/-! ### Arithmetic of blocks -/

theorem div_mod_block {s i r : ℕ} (hr : r < s) : (i * s + r) / s = i ∧ (i * s + r) % s = r := by
  have hs : 0 < s := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem block_lt {m s i r : ℕ} (hi : i < m) (hr : r < s) : i * s + r < m * s := by
  have : (i + 1) * s ≤ m * s := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem eq_block (s k : ℕ) : k = k / s * s + k % s := (Nat.div_add_mod' k s).symm

theorem div_lt_of_lt_mul {m s k : ℕ} (h : k < m * s) : k / s < m := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h'
    · simp at h
    · exact h'
  exact (Nat.div_lt_iff_lt_mul hs).2 h

theorem lt_mul_of_div_lt {m s k : ℕ} (hs : 0 < s) (h : k / s < m) : k < m * s :=
  (Nat.div_lt_iff_lt_mul hs).1 h

/-! ### Independence in the gadget hypergraph -/

theorem indepS_append (L₁ L₂ : List (ℕ → Bool)) (n : ℕ) (V : Finset ℕ) :
    IndepS (L₁ ++ L₂) n V ↔ IndepS L₁ n V ∧ IndepS L₂ n V := by
  simp only [IndepS, List.mem_append]
  exact ⟨fun h => ⟨fun E hE => h E (Or.inl hE), fun E hE => h E (Or.inr hE)⟩,
    fun h E hE => hE.elim (h.1 E) (h.2 E)⟩

/-- The vertex of the false literal of `l`: `bᵥ` for `v`, `aᵥ` for `¬v`. -/
def litV (s : ℕ) (l : Literal ℕ) : ℕ := l.1 * s + if l.2 then 1 else 0

section

variable {m s : ℕ} {ψ : CNF ℕ}

/-- **Independent sets of the gadget hypergraph**, explicitly. -/
theorem indepS_PKs_iff (hs3 : m + 3 ≤ s) (hψ : ∀ v ∈ ψ.vars, v < m) (V : Finset ℕ) :
    IndepS (PKs m s ψ) (m * s + 2) V ↔
      (m * s ∉ V ∧ m * s + 1 ∉ V) ∧
      (∀ i < m, ¬ (i * s ∈ V ∧ i * s + 1 ∈ V)) ∧
      (∀ i < m, ∀ j < m + 1, i * s + 2 + j ∈ V → i * s ∉ V ∧ i * s + 1 ∉ V) ∧
      (∀ C ∈ ψ, ∃ l ∈ C, litV s l ∉ V) := by
  have hs : 0 < s := by omega
  simp only [PKs, indepS_append]
  -- pairs
  have hpair : IndepS ((List.range m).map (pairE s)) (m * s + 2) V ↔
      ∀ i < m, ¬ (i * s ∈ V ∧ i * s + 1 ∈ V) := by
    simp only [IndepS, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun i hi => ?_
    constructor
    · rintro ⟨k, hk, hE, hkV⟩ ⟨h1, h2⟩
      simp only [pairE, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
      have := eq_block s k
      rw [hE.1] at this
      have : k % s = 0 ∨ k % s = 1 := by omega
      rcases this with h | h
      · apply hkV; rw [‹k = i * s + k % s›, h, Nat.add_zero]; exact h1
      · apply hkV; rw [‹k = i * s + k % s›, h]; exact h2
    · intro h
      by_cases h1 : i * s ∈ V
      · have h2 : i * s + 1 ∉ V := fun h2 => h ⟨h1, h2⟩
        refine ⟨i * s + 1, by have := block_lt hi (show 1 < s by omega); omega, ?_, h2⟩
        have := div_mod_block (i := i) (show 1 < s by omega)
        simp [pairE, this.1, this.2]
      · refine ⟨i * s, by have := block_lt hi (show 0 < s by omega); omega, ?_, h1⟩
        have := div_mod_block (i := i) (show 0 < s by omega)
        simp only [Nat.add_zero] at this
        simp [pairE, this.1, this.2]
  -- gadgets
  have hgad : IndepS ((List.range m).flatMap (fun i => (List.range (m + 1)).flatMap fun j =>
      [gadE s 0 i j, gadE s 1 i j])) (m * s + 2) V ↔
      ∀ i < m, ∀ j < m + 1, i * s + 2 + j ∈ V → i * s ∉ V ∧ i * s + 1 ∉ V := by
    have hone : ∀ c < 2, ∀ i < m, ∀ j < m + 1,
        ((∃ k < m * s + 2, gadE s c i j k = true ∧ k ∉ V) ↔
          (i * s + 2 + j ∈ V → i * s + c ∉ V)) := by
      intro c hc i hi j hj
      have hyl : i * s + (2 + j) < m * s := block_lt hi (by omega)
      have hcl : i * s + c < m * s := block_lt hi (by omega)
      constructor
      · rintro ⟨k, hk, hE, hkV⟩ hy hc'
        simp only [gadE, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hE
        have := eq_block s k
        rw [hE.1] at this
        rcases hE.2 with h | h
        · rw [h] at this; exact hkV (this ▸ hc')
        · rw [h] at this; exact hkV (by rw [this, Nat.add_comm j 2, ← Nat.add_assoc]; exact hy)
      · intro h
        by_cases hy : i * s + 2 + j ∈ V
        · refine ⟨i * s + c, by omega, ?_, h hy⟩
          have := div_mod_block (i := i) (show c < s by omega)
          simp [gadE, this.1, this.2]
        · refine ⟨i * s + (2 + j), by omega, ?_, by rwa [← Nat.add_assoc]⟩
          have := div_mod_block (i := i) (show 2 + j < s by omega)
          simp only [gadE, this.1, this.2]
          simp; omega
    simp only [IndepS, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro h i hi j hj hy
      have h0 := (hone 0 (by omega) i hi j hj).1 (h _ ⟨i, hi, j, hj, Or.inl rfl⟩) hy
      have h1 := (hone 1 (by omega) i hi j hj).1 (h _ ⟨i, hi, j, hj, Or.inr rfl⟩) hy
      exact ⟨by simpa using h0, h1⟩
    · rintro h E ⟨i, hi, j, hj, rfl | rfl⟩
      · exact (hone 0 (by omega) i hi j hj).2 fun hy => by simpa using (h i hi j hj hy).1
      · exact (hone 1 (by omega) i hi j hj).2 fun hy => (h i hi j hj hy).2
  -- clauses
  have hcl : IndepS (ψ.map (clauseE s)) (m * s + 2) V ↔ ∀ C ∈ ψ, ∃ l ∈ C, litV s l ∉ V := by
    simp only [IndepS, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun C hC => ?_
    constructor
    · rintro ⟨k, hk, hE, hkV⟩
      simp only [clauseE, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hE
      refine ⟨_, hE.2, ?_⟩
      have hkb := eq_block s k
      have : k % s = 0 ∨ k % s = 1 := by omega
      simp only [litV]
      rcases this with h | h
      · simp only [h, beq_iff_eq, zero_ne_one, decide_false, Bool.false_eq_true, ite_false,
          Nat.add_zero]
        rw [h, Nat.add_zero] at hkb; rwa [← hkb]
      · simp only [h, beq_self_eq_true, ite_true]
        rw [h] at hkb; rwa [← hkb]
    · rintro ⟨⟨v, b⟩, hl, hlV⟩
      have hv : v < m := hψ v (CNF.mem_vars.2 ⟨C, hC, b, hl⟩)
      have hr : (if b then 1 else 0) < s := by split_ifs <;> omega
      have := div_mod_block (i := v) hr
      refine ⟨litV s (v, b), ?_, ?_, hlV⟩
      · have := block_lt hv hr; simp only [litV]; omega
      · simp only [clauseE, litV, this.1, this.2, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem]
        refine ⟨by split_ifs <;> omega, ?_⟩
        cases b <;> simpa using hl
  -- dummies
  have hdum : IndepS [dumE (m * s), dumE (m * s + 1)] (m * s + 2) V ↔
      (m * s ∉ V ∧ m * s + 1 ∉ V) := by
    simp only [IndepS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      dumE, beq_iff_eq]
    constructor
    · rintro ⟨⟨k, -, rfl, h1⟩, ⟨k', -, rfl, h2⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, by omega, rfl, h1⟩, ⟨_, by omega, rfl, h2⟩⟩
  rw [hpair, hgad, hcl, hdum]
  tauto

end

end MCSProof
