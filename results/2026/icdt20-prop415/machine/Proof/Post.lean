import Proof.Gadget
import Proof.Sorted

/-!
# The post-processing of the oracle answers

For a formula `φ`, the queries are the instances `inst φ j` for `j ≤ m + 1` (`m = mo φ`): the
database of the graph of `φ` with `j` pendants, and the fact `α`. From their counts,
`postVals` forms the interpolation system, solves it with `ratSolve`, adds up the solution (the
number of independent sets) and reads off the digit that is `#SAT(φ)` (`postVals_correct`).
-/

open Finset Problem Cslib.LinearAlgebra Cslib.Logic.PL Cslib.Complexity ShapleyComb

namespace Reduction

/-- The size of `U`. -/
def nUo (φ : CNF ℕ) : ℕ := 2 * nv φ

/-- The size of `W`. -/
def nWo (φ : CNF ℕ) : ℕ := (wList φ).length

/-- The number of vertices of the graph. -/
abbrev mo (φ : CNF ℕ) : ℕ := nUo φ + nWo φ

/-- The `j`-th query. -/
def inst (φ : CNF ℕ) (j : ℕ) : Instance := ⟨db (nUo φ) (nWo φ) j (adjOf φ), alpha⟩

/-- The number of facts of the `j`-th query. -/
def dbLen (φ : CNF ℕ) (j : ℕ) : ℕ := (factList (nUo φ) (nWo φ) j (adjOf φ)).length

/-- The Shapley value read from the answers. -/
def shOf (φ : CNF ℕ) (vals : List ℕ) (j : ℕ) : ℚ :=
  (vals.getD j 0 : ℚ) / ((dbLen φ j).factorial : ℚ)

/-- The right-hand side of the interpolation system. -/
def rhsOf (φ : CNF ℕ) (vals : List ℕ) : List ℚ :=
  (List.range (nUo φ + nWo φ + 1)).map fun j => shOf φ vals (j + 1) - shOf φ vals j

/-- The number of independent sets, from the answers. -/
def isOf (φ : CNF ℕ) (vals : List ℕ) : ℕ :=
  (((ratSolve (sysOf (nUo φ + nWo φ) (rhsOf φ vals))).solution.getD []).map
    fun q => q.num.toNat).sum

/-- The post-processing. -/
def postVals (φ : CNF ℕ) (vals : List ℕ) : ℕ :=
  isOf φ vals / 2 ^ (mm φ * nv φ) % 2 ^ mm φ

theorem shOf_eq (φ : CNF ℕ) {j : ℕ} (hj : j < mo φ + 2) :
    shOf φ ((List.range (mo φ + 2)).map fun j => count (inst φ j)) j =
      shap (nUo φ) (nWo φ) (adjOf φ) j := by
  unfold shOf shap dbLen
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
    card_db]
  rfl

theorem isOf_eq (φ : CNF ℕ) :
    isOf φ ((List.range (mo φ + 2)).map fun j => count (inst φ j)) =
      ((Gf (nUo φ) (nWo φ)).powerset.filter
        fun B => Indep (adjOf φ) (nUo φ) (nWo φ) B).card := by
  unfold isOf
  rw [ratSolve_sysOf_eq (mo φ) (yvec (adjOf φ) (nUo φ) (nWo φ))]
  · simp only [Option.getD_some]
    rw [List.map_ofFn, List.sum_ofFn]
    have h1 : ∀ r : Fin (mo φ + 1), ((fun q : ℚ => q.num.toNat) ∘ yvec (adjOf φ) (nUo φ) (nWo φ)) r
        = icount (adjOf φ) (nUo φ) (nWo φ) (nUo φ + nWo φ - r) := by
      intro r
      simp [yvec]
    rw [Fintype.sum_congr _ _ h1]
    have h2 := sum_y (adj := adjOf φ) (nU := nUo φ) (nW := nWo φ)
    simp only [yvec] at h2
    exact_mod_cast h2
  · intro j
    rw [rhsOf, List.getD_eq_getElem _ _ (by simp; have := j.isLt; simp [mo] at this; omega),
      List.getElem_map, List.getElem_range,
      shOf_eq φ (by have := j.isLt; omega), shOf_eq φ (by have := j.isLt; omega)]
    exact diff_eq j

/-- **Correctness of the post-processing.** -/
theorem postVals_correct (φ : CNF ℕ) :
    postVals φ ((List.range (mo φ + 2)).map fun j => count (inst φ j)) = SharpSAT φ := by
  unfold postVals
  rw [isOf_eq, sharpSAT_eq_digit, pow_mul]
  rfl

/-! ### Bounds on the answers -/

theorem count_le_factorial (I : Instance) : count I ≤ I.db.card.factorial := by
  unfold count
  have h : shapleyNumerator I.db I.fact ≤ (I.db.card.factorial : ℤ) := by
    unfold shapleyNumerator
    split
    · rename_i hα
      calc _ ≤ ∑ _e : (I.db ≃ Fin I.db.card), (1 : ℤ) := by
            refine sum_le_sum fun e _ => ?_
            dsimp only
            unfold xiPdr
            split_ifs <;> simp
        _ = (I.db.card.factorial : ℤ) := by
            rw [sum_const, card_univ, Fintype.card_equiv (I.db.equivFin), Fintype.card_coe]
            simp
    · positivity
  omega

theorem length_sRow_le (nW j : ℕ) (adj : ℕ → ℕ → Bool) (i : ℕ) :
    (sRow nW j adj i).length ≤ nW + j := by
  unfold sRow
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_factList_le (nU nW j : ℕ) (adj : ℕ → ℕ → Bool) :
    (factList nU nW j adj).length ≤ (nU + 2) * (nW + j + 1) := by
  unfold factList
  simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have : ((List.range (nU + 1)).map fun i => (sRow nW j adj i).length).sum ≤
      (nU + 1) * (nW + j) := by
    have := List.sum_le_card_nsmul ((List.range (nU + 1)).map fun i => (sRow nW j adj i).length)
      (nW + j) (by
        intro x hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact length_sRow_le nW j adj i)
    simpa using this
  nlinarith

/-- The bound on the number of facts of the queries. -/
def nb (φ : CNF ℕ) : ℕ := (nUo φ + 2) * (nWo φ + mo φ + 2)

/-- The number of bits read per query. -/
def pb (φ : CNF ℕ) : ℕ := nb φ * nb φ + 1

theorem count_inst_lt (φ : CNF ℕ) {j : ℕ} (hj : j < mo φ + 2) :
    count (inst φ j) < 2 ^ pb φ := by
  have h1 := count_le_factorial (inst φ j)
  have h2 : (inst φ j).db.card ≤ nb φ := by
    show (db _ _ _ _).card ≤ _
    rw [card_db]
    refine (length_factList_le _ _ _ _).trans ?_
    unfold nb
    exact Nat.mul_le_mul_left _ (by omega)
  calc count (inst φ j) ≤ (inst φ j).db.card.factorial := h1
    _ ≤ (nb φ).factorial := Nat.factorial_le h2
    _ ≤ nb φ ^ nb φ := Nat.factorial_le_pow _
    _ ≤ (2 ^ nb φ) ^ nb φ := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ (nb φ * nb φ) := by rw [← pow_mul]
    _ < 2 ^ pb φ := Nat.pow_lt_pow_right (by norm_num) (by simp [pb])

end Reduction
