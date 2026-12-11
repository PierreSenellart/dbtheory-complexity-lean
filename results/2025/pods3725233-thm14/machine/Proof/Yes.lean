import Proof.Sets

namespace NormalBoundHardness

open Problem Cslib.Logic.PL

section yes

open Classical

variable (φ : CNF ℕ) (σ : ℕ → Bool)

/-- The value of slot `k` under `σ` (the dummy slot gets `false`). -/
def tau (k : ℕ) : Bool := if h : k < (vlist φ).length then σ (vlist φ)[k] else false

/-- Position `i` (slot `i / 2`, polarity `i % 2 = 0`) is true under `σ`. -/
def inT (i : ℕ) : Prop := (i % 2 = 0 ↔ tau φ σ (i / 2) = true)

/-- The positions true under `σ`. -/
noncomputable def W1 : Finset (Fin (slots φ + slots φ)) := Finset.univ.filter (fun i => inT φ σ i)

/-- The positions false under `σ`. -/
noncomputable def W2 : Finset (Fin (slots φ + slots φ)) := Finset.univ.filter (fun i => ¬ inT φ σ i)

/-- The witness function: `s_{W1} + s_{W2}`. -/
noncomputable def hyes (X : Finset (Fin (slots φ + slots φ))) : ℝ :=
  stepFn (W1 φ σ) X + stepFn (W2 φ σ) X

noncomputable def coefYes (W : Finset (Fin (slots φ + slots φ))) : ℝ :=
  (if W = W1 φ σ then 1 else 0) + (if W = W2 φ σ then 1 else 0)

theorem two_le_n : 2 ≤ slots φ + slots φ := by unfold slots; omega

theorem inT_zero : inT φ σ 0 ↔ tau φ σ 0 = true := by simp [inT]

theorem inT_one : inT φ σ 1 ↔ ¬ tau φ σ 0 = true := by simp [inT]

theorem W1_mem_S : W1 φ σ ∈ S (slots φ + slots φ) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  have h0 : (⟨0, by have := two_le_n φ; omega⟩ : Fin (slots φ + slots φ)) ∈ W1 φ σ := by
    rw [h]; exact Finset.mem_univ _
  have h1 : (⟨1, by have := two_le_n φ; omega⟩ : Fin (slots φ + slots φ)) ∈ W1 φ σ := by
    rw [h]; exact Finset.mem_univ _
  simp only [W1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  rw [inT_zero] at h0
  rw [inT_one] at h1
  exact h1 h0

theorem W2_mem_S : W2 φ σ ∈ S (slots φ + slots φ) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  have h0 : (⟨0, by have := two_le_n φ; omega⟩ : Fin (slots φ + slots φ)) ∈ W2 φ σ := by
    rw [h]; exact Finset.mem_univ _
  have h1 : (⟨1, by have := two_le_n φ; omega⟩ : Fin (slots φ + slots φ)) ∈ W2 φ σ := by
    rw [h]; exact Finset.mem_univ _
  simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  rw [inT_zero] at h0
  rw [inT_one] at h1
  exact h1 h0

theorem hyes_normal : IsNormal (hyes φ σ) := by
  refine ⟨coefYes φ σ, fun W => ?_, fun X => ?_⟩
  · unfold coefYes; split_ifs <;> norm_num
  · simp only [coefYes, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ _ (fun W => stepFn W X), Finset.sum_ite_eq' _ _ (fun W => stepFn W X)]
    have h1 := W1_mem_S φ σ
    have h2 := W2_mem_S φ σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1, h2, hyes]

theorem hyes_univ : hyes φ σ Finset.univ = 2 := by
  rw [hyes, stepFn_univ (W1_mem_S φ σ), stepFn_univ (W2_mem_S φ σ)]; norm_num

theorem hyes_empty : hyes φ σ ∅ = 0 := by
  simp [hyes, stepFn_empty]

/-- A zero constraint is met when `X` meets both the true and the false positions. -/
theorem hyes_zero {X : Finset (Fin (slots φ + slots φ))}
    (ha : ∃ a ∈ X, ¬ inT φ σ a) (hb : ∃ b ∈ X, inT φ σ b) :
    hyes φ σ Finset.univ - hyes φ σ X ≤ 0 := by
  obtain ⟨a, ha, ha'⟩ := ha
  obtain ⟨b, hb, hb'⟩ := hb
  have h1 : stepFn (W1 φ σ) X = 1 := by
    simp only [stepFn, ite_eq_right_iff]
    intro hs
    have := hs ha
    simp [W1, ha'] at this
  have h2 : stepFn (W2 φ σ) X = 1 := by
    simp only [stepFn, ite_eq_right_iff]
    intro hs
    have := hs hb
    simp [W2, hb'] at this
  rw [hyes_univ, hyes, h1, h2]; norm_num

theorem tau_idxOf {v : ℕ} (hv : v ∈ vlist φ) :
    tau φ σ ((vlist φ).idxOf v) = σ v := by
  have hlt : (vlist φ).idxOf v < (vlist φ).length := List.idxOf_lt_length_of_mem hv
  simp [tau, hlt, List.getElem_idxOf hlt]

theorem setOf_replicate_false :
    setOf (slots φ + slots φ) (List.replicate (slots φ + slots φ) false) = ∅ := by
  ext i; simp

theorem setOf_replicate_true :
    setOf (slots φ + slots φ) (List.replicate (slots φ + slots φ) true) = Finset.univ := by
  ext i; simp

theorem clause_elem {C : Clause ℕ} (hC : C ∈ φ) {l : Literal ℕ} (hl : l ∈ C) (pol : Bool) :
    ∃ e : Fin (slots φ + slots φ), e ∈ setOf (slots φ + slots φ) (clauseVec φ C pol) ∧
      (inT φ σ e ↔ (l.2 = pol ↔ σ l.1 = true)) := by
  have hv := mem_vlist_of_mem φ hC hl
  set k := (vlist φ).idxOf l.1 with hk
  have hlt : k < (vlist φ).length := List.idxOf_lt_length_of_mem hv
  have hget : (vlist φ)[k] = l.1 := List.getElem_idxOf hlt
  refine ⟨⟨2 * k + (if l.2 = pol then 0 else 1), by unfold slots; split_ifs <;> omega⟩, ?_, ?_⟩
  · rw [mem_setOf_clauseVec]
    have h2 : (2 * k + (if l.2 = pol then 0 else 1)) / 2 = k := by split_ifs <;> omega
    refine ⟨by simp only [h2]; exact hlt, ?_⟩
    simp only [h2, hget]
    obtain ⟨v, b⟩ := l
    cases b <;> cases pol <;> simpa using hl
  · have h2 : (2 * k + (if l.2 = pol then 0 else 1)) / 2 = k := by split_ifs <;> omega
    have h3 : (2 * k + (if l.2 = pol then 0 else 1)) % 2 = 0 ↔ l.2 = pol := by
      split_ifs with h <;> simp [h]
    simp only [inT]
    rw [h3, h2, tau_idxOf φ σ hv]

theorem nae_iff : φ.evalNAE σ = true ↔
    ∀ C ∈ φ, (∃ l ∈ C, σ l.1 = l.2) ∧ (∃ l ∈ C, σ l.1 ≠ l.2) := by
  have key : ∀ a b : Bool, ((!a) = b ↔ a ≠ b) := by decide
  simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff, Clause.eval_eq_true_iff, key]
  constructor
  · rintro ⟨h1, h2⟩ C hC
    exact ⟨h1 C hC, h2 C hC⟩
  · intro h
    exact ⟨fun C hC => (h C hC).1, fun C hC => (h C hC).2⟩

theorem isYes_red (hσ : φ.evalNAE σ = true) : IsYes (red φ) := by
  have hcl := (nae_iff φ σ).mp hσ
  refine ⟨?_, by simp [red], ?_⟩
  · intro d hd
    rw [mem_red_DC'] at hd
    rcases hd with ⟨j, hj, p, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨C, hC, p, rfl⟩
    · refine ⟨?_, by simp [ofRawDC]⟩
      simp only [ofRawDC, setOf_replicate_false]; exact Finset.empty_subset _
    · refine ⟨?_, by simp [ofRawDC]⟩
      simp only [ofRawDC, setOf_replicate_true]; exact Finset.subset_univ _
    · refine ⟨?_, by simp [ofRawDC]⟩
      simp only [ofRawDC, setOf_replicate_true]; exact Finset.subset_univ _
  · apply le_sSup
    refine ⟨hyes φ σ, hyes_normal φ σ, ?_, ?_⟩
    · intro d hd
      rw [mem_red_DC'] at hd
      rcases hd with ⟨j, hj, p, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨C, hC, p, rfl⟩
      · -- capacity constraint
        simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_false, hyes_empty]
        have hsub : setOf (slots φ + slots φ) (unitVec (slots φ) j p) ⊆ W1 φ σ ∨
            setOf (slots φ + slots φ) (unitVec (slots φ) j p) ⊆ W2 φ σ := by
          by_cases hp : (p = true ↔ tau φ σ j = true)
          · left
            intro i hi
            rw [mem_setOf_unitVec] at hi
            have : inT φ σ i := by unfold inT; rw [hi.1, hi.2]; exact hp
            simpa [W1] using this
          · right
            intro i hi
            rw [mem_setOf_unitVec] at hi
            have : ¬ inT φ σ i := by unfold inT; rw [hi.1, hi.2]; exact hp
            simpa [W2] using this
        have hs1 : stepFn (W1 φ σ) (setOf (slots φ + slots φ) (unitVec (slots φ) j p)) ≤ 1 := by
          unfold stepFn; split_ifs <;> norm_num
        have hs2 : stepFn (W2 φ σ) (setOf (slots φ + slots φ) (unitVec (slots φ) j p)) ≤ 1 := by
          unfold stepFn; split_ifs <;> norm_num
        rw [hyes]
        rcases hsub with h | h
        · rw [show stepFn (W1 φ σ) _ = 0 by simp [stepFn, h]]; norm_num; linarith
        · rw [show stepFn (W2 φ σ) _ = 0 by simp [stepFn, h]]; norm_num; linarith
      · -- pair constraint
        simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_true]
        rw [show ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 by norm_num]
        have h0 : 2 * j < slots φ + slots φ := by omega
        have h1 : 2 * j + 1 < slots φ + slots φ := by omega
        have m0 : (⟨2 * j, h0⟩ : Fin _) ∈ setOf (slots φ + slots φ) (pairVec (slots φ) j) := by
          rw [mem_setOf_pairVec]; simp only; omega
        have m1 : (⟨2 * j + 1, h1⟩ : Fin _) ∈ setOf (slots φ + slots φ) (pairVec (slots φ) j) := by
          rw [mem_setOf_pairVec]; simp only; omega
        have e1 : (2 * j + 1) % 2 = 1 := by omega
        have e2 : (2 * j + 1) / 2 = j := by omega
        have e3 : (2 * j) % 2 = 0 := by omega
        have e4 : (2 * j) / 2 = j := by omega
        have i0 : inT φ σ (2 * j) ↔ tau φ σ j = true := by simp only [inT, e3, e4, true_iff]
        have i1 : inT φ σ (2 * j + 1) ↔ ¬ tau φ σ j = true := by
          simp only [inT, e1, e2]; simp
        by_cases ht : tau φ σ j = true
        · exact hyes_zero φ σ ⟨_, m1, fun h => (i1.mp h) ht⟩ ⟨_, m0, i0.mpr ht⟩
        · exact hyes_zero φ σ ⟨_, m0, fun h => ht (i0.mp h)⟩ ⟨_, m1, i1.mpr ht⟩
      · -- clause constraint
        simp only [SatisfiesDC, ofRawDC, DegreeConstraint.c, setOf_replicate_true]
        rw [show ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 by norm_num]
        obtain ⟨⟨l, hl, hlσ⟩, ⟨l', hl', hl'σ⟩⟩ := hcl C hC
        obtain ⟨e, he, hie⟩ := clause_elem φ σ hC hl p
        obtain ⟨e', he', hie'⟩ := clause_elem φ σ hC hl' p
        have hb1 : ∀ a b : Bool, a = b → ((b = true ↔ a = true)) := by decide
        have hb2 : ∀ a b : Bool, a ≠ b → ¬ ((b = true ↔ a = true)) := by decide
        have hb3 : ∀ a b : Bool, a = b → ¬ ((b = false ↔ a = true)) := by decide
        have hb4 : ∀ a b : Bool, a ≠ b → ((b = false ↔ a = true)) := by decide
        cases p
        · exact hyes_zero φ σ ⟨e, he, fun h => hb3 _ _ hlσ (hie.mp h)⟩
            ⟨e', he', hie'.mpr (hb4 _ _ hl'σ)⟩
        · exact hyes_zero φ σ ⟨e', he', fun h => hb2 _ _ hl'σ (hie'.mp h)⟩
            ⟨e, he, hie.mpr (hb1 _ _ hlσ)⟩
    · have := hyes_univ φ σ
      change _ = ((hyes φ σ (Finset.univ : Finset (Fin (slots φ + slots φ))) : ℝ) : EReal)
      rw [this]; simp [red]

end yes

end NormalBoundHardness
