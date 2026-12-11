import Spec
import Proof.MultiQuery
import Proof.Encode
import Proof.Recover
import Proof.Count
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT

/-!
# Proof of Proposition 7.3 (claim on `q`)

We follow the structure of the paper's proof of Proposition 60 (full version): the query is
`q₀ = q' ∧ P(z)` with a single endogenous `P`-fact `μ`, so that
`ξ^R_{q₀}(X ∪ {μ}) - ξ^R_{q₀}(X) = [X ∪ Dx ⊨ q']`; dummy endogenous facts that satisfy `q'` on
their own are added (`i` of them, for `i = 0, …, n`), and the `n + 1` Shapley values are combined
to recover a hard count. Two departures from the paper: the hard count is `#3SAT`, encoded
directly by the component `q'` of the query (so the reduction does not go through
`SVC^dr_{q₁}` and [LBKS21]); and instead of inverting the matrix `(c(j, n+i+1))`, the count of the
satisfying assignments, i.e. of the consistent sets of size `n` falsifying no clause, is read off
by Lagrange extrapolation of the polynomial `i ↦ Z_i / (n+i)!` at `i = -(n+1)`
(`Proof.recover_eq`).
-/

open Cslib Cslib.Complexity Turing.MultiTapeTM Cslib.Logic.PL Proof

namespace Proof

theorem count_formula (φ : CNF ℕ) (i : ℕ) :
    Problem.count param (inst (φ, i)) + Zsum φ.numVars (hcnt φ) i =
      (2 * φ.numVars + i + 1).factorial := by
  classical
  have h := count_add_good φ i
  rw [filter_good, sum_good, card_Eset] at h
  exact h

theorem count_le (φ : CNF ℕ) (i : ℕ) :
    Problem.count param (inst (φ, i)) ≤ (2 * φ.numVars + i + 1).factorial := by
  have := count_formula φ i; omega

/-- Number of queries. -/
def nQueries (φ : CNF ℕ) : ℕ := φ.numVars + 1

/-- Number of bits per query. -/
def nBits (φ : CNF ℕ) : ℕ := (3 * φ.numVars + 1) * (3 * φ.numVars + 1) + 1

theorem count_lt (φ : CNF ℕ) {i : ℕ} (hi : i < nQueries φ) :
    Problem.count param (inst (φ, i)) < 2 ^ nBits φ := by
  have hi : i ≤ φ.numVars := Nat.lt_succ_iff.mp hi
  set m := 3 * φ.numVars + 1
  calc Problem.count param (inst (φ, i)) ≤ (2 * φ.numVars + i + 1).factorial := count_le φ i
    _ ≤ m.factorial := Nat.factorial_le (by omega)
    _ ≤ m ^ m := Nat.factorial_le_pow m
    _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
    _ = 2 ^ (m * m) := by rw [← pow_mul]
    _ < 2 ^ nBits φ := Nat.pow_lt_pow_right (by norm_num) (by simp [nBits, m])

theorem modelCount_eq_zero_of_nil_mem {φ : CNF ℕ} (h : [] ∈ φ) : φ.modelCount = 0 := by
  by_contra hne
  obtain ⟨σ, hσ⟩ := CNF.modelCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
  rw [CNF.eval, List.all_eq_true] at hσ
  simpa [Clause.eval] using hσ [] h

theorem sharpThreeSAT_eq_post (φ : CNF ℕ) :
    SharpThreeSAT φ = post (φ, (List.range (nQueries φ)).map fun i =>
      Problem.count param (inst (φ, i))) := by
  by_cases hg : goodSyntax φ = true
  · have hw : ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ [] := by
      intro c hc
      have := List.all_eq_true.mp hg c hc
      simpa using this
    have hall : (φ.all fun c => decide (c.length ≤ 3)) = true :=
      List.all_eq_true.mpr fun c hc => by simpa using (hw c hc).1
    simp only [SharpThreeSAT, hall, ↓reduceIte, SharpSAT, post, hg]
    rw [recover_eq φ.numVars (hcnt φ) _ (fun i hi => ?_), hcnt_numVars φ hw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
      simp [nQueries]; omega)]
    simpa using count_formula φ i
  · simp only [post, hg, Bool.false_eq_true, ↓reduceIte]
    unfold SharpThreeSAT
    split_ifs with hall
    · rw [SharpSAT]
      have : ∃ c ∈ φ, c = [] := by
        by_contra hne
        push Not at hne
        apply hg
        refine List.all_eq_true.mpr fun c hc => ?_
        have := List.all_eq_true.mp hall c hc
        simp only [decide_eq_true_eq] at this
        simp [this, hne c hc]
      obtain ⟨c, hc, rfl⟩ := this
      exact modelCount_eq_zero_of_nil_mem hc
    · rfl

theorem sharpThreeSAT_oracle :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (Problem.count param)) SharpThreeSAT
      encCNF encNat := by
  have hn := CNF.computableInPolyTime_numVars encNat
  refine computableInPolyTimeWithOracle_of_multiQuery (encA := encCNF) (encB := Spec.enc)
    (encY := encNat) inst nQueries nBits post inst_pt ?_ ?_ ?_ (fun φ i hi => count_lt φ hi)
    sharpThreeSAT_eq_post
  · exact ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  · have h3 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 3) hn) (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h3 h3)
      (ComputableInPolyTime.const 1)
  · exact post_pt

end Proof

theorem main : MainStatement := by
  intro c
  cases c
  refine ⟨param, rfl, ?_⟩
  intro α enc f hf
  obtain ⟨r, hr, hfr⟩ := SharpThreeSAT_sharpPComplete.2 enc f hf
  have h := sharpThreeSAT_oracle.preprocess hr
  have hfeq : f = fun a => SharpThreeSAT (r a) := funext hfr
  rw [hfeq]
  exact h
