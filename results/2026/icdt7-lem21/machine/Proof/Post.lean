import Proof.Counting
import Proof.PolyTime

/-!
# Recovering the number of satisfying assignments from the oracle answers

The oracle answers `cs = [count (inst ψ 0), …, count (inst ψ n)]`. The `n`-th finite difference
`Σ_j (-1)^(n-j) C(n,j) (n!/j!) cs_j` is `(n!)³ · #SAT(ψ)` (`alternating_sum`). It is computed as
the difference of the sums of its positive and of its negative terms, then divided by `(n!)³`.
-/

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

namespace Lemma21

/-- The coefficient `C(n, j) · n! / j!`. -/
def coef (n j : ℕ) : ℕ := n.choose j * (n.factorial / j.factorial)

/-- A term of the finite difference with sign `+`, or `0`. -/
def plusTerm (n : ℕ) (cs : List ℕ) (j : ℕ) : ℕ :=
  if (n - j) % 2 == 0 then coef n j * cs.getD j 0 else 0

/-- A term of the finite difference with sign `-`, or `0`. -/
def minusTerm (n : ℕ) (cs : List ℕ) (j : ℕ) : ℕ :=
  if (n - j) % 2 == 0 then 0 else coef n j * cs.getD j 0

/-- The recovery map. -/
def post (x : CNF ℕ × List ℕ) : ℕ :=
  (((List.range ((dv x.1).length + 1)).map (plusTerm (dv x.1).length x.2)).sum -
    ((List.range ((dv x.1).length + 1)).map (minusTerm (dv x.1).length x.2)).sum) /
    ((dv x.1).length.factorial * (dv x.1).length.factorial * (dv x.1).length.factorial)

/-- The oracle answers. -/
def answers (ψ : CNF ℕ) : List ℕ :=
  (List.range ((dv ψ).length + 1)).map fun j => Problem.count (inst ψ j)

theorem post_answers (ψ : CNF ℕ) : post (ψ, answers ψ) = SharpSAT ψ := by
  have hA := alternating_sum ψ
  set n := (dv ψ).length with hn
  have hget : ∀ j ∈ range (n + 1), (answers ψ).getD j 0 = Problem.count (inst ψ j) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [answers, List.getD_eq_getElem _ _ (by simpa using hj')]
    simp
  have hterm : ∀ j ∈ range (n + 1),
      ((plusTerm n (answers ψ) j : ℕ) : ℤ) - ((minusTerm n (answers ψ) j : ℕ) : ℤ) =
      (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * ((n.factorial / j.factorial : ℕ) : ℤ) *
        (Problem.count (inst ψ j) : ℤ) := by
    intro j hj
    simp only [plusTerm, minusTerm, coef, hget j hj]
    rcases Nat.even_or_odd (n - j) with h | h
    · have h2 : (n - j) % 2 = 0 := Nat.even_iff.1 h
      simp only [h2, beq_self_eq_true, ite_true, h.neg_one_pow, Nat.cast_mul, Nat.cast_zero]
      ring
    · have h2 : (n - j) % 2 = 1 := Nat.odd_iff.1 h
      simp only [h2, Nat.reduceBEq, Bool.false_eq_true, ite_false, h.neg_one_pow, Nat.cast_mul,
        Nat.cast_zero]
      ring
  have hdiff : ((((List.range (n + 1)).map (plusTerm n (answers ψ))).sum : ℕ) : ℤ) -
      ((((List.range (n + 1)).map (minusTerm n (answers ψ))).sum : ℕ) : ℤ) =
      ((n.factorial ^ 3 * SharpSAT ψ : ℕ) : ℤ) := by
    rw [← hA]
    have e1 : (((List.range (n + 1)).map (plusTerm n (answers ψ))).sum : ℕ) =
        ∑ j ∈ range (n + 1), plusTerm n (answers ψ) j := rfl
    have e2 : (((List.range (n + 1)).map (minusTerm n (answers ψ))).sum : ℕ) =
        ∑ j ∈ range (n + 1), minusTerm n (answers ψ) j := rfl
    rw [e1, e2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  have hnat : ((List.range (n + 1)).map (plusTerm n (answers ψ))).sum -
      ((List.range (n + 1)).map (minusTerm n (answers ψ))).sum = n.factorial ^ 3 * SharpSAT ψ := by
    omega
  simp only [post, ← hn, hnat]
  rw [show n.factorial * n.factorial * n.factorial = n.factorial ^ 3 by ring]
  exact Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos n) 3)

/-! ### The number of bits of the oracle answers -/

theorem count_lt (ψ : CNF ℕ) {j : ℕ} (hj : j < (dv ψ).length + 1) :
    Problem.count (inst ψ j) <
      2 ^ (2 * (dv ψ).length + (3 * (dv ψ).length) * (3 * (dv ψ).length) + 1) := by
  set n := (dv ψ).length with hn
  rw [count_inst]
  have hterm : ∀ S ∈ models ψ, S.card.factorial * (2 * n + j - S.card).factorial ≤
      (3 * n).factorial := by
    intro S hS
    have hle := card_le ψ hS
    calc S.card.factorial * (2 * n + j - S.card).factorial
        ≤ (S.card + (2 * n + j - S.card)).factorial :=
          Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
      _ ≤ (3 * n).factorial := Nat.factorial_le (by omega)
  have hcard : (models ψ).card ≤ 2 ^ (2 * n) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel]
  have hfact : (3 * n).factorial ≤ 2 ^ ((3 * n) * (3 * n)) := by
    calc (3 * n).factorial ≤ (3 * n) ^ (3 * n) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (3 * n)) ^ (3 * n) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ ((3 * n) * (3 * n)) := by rw [← pow_mul]
  calc ∑ S ∈ models ψ, S.card.factorial * (2 * n + j - S.card).factorial
      ≤ ∑ S ∈ models ψ, (3 * n).factorial := Finset.sum_le_sum hterm
    _ = (models ψ).card * (3 * n).factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ (2 * n) * 2 ^ ((3 * n) * (3 * n)) := Nat.mul_le_mul hcard hfact
    _ < 2 ^ (2 * n + (3 * n) * (3 * n) + 1) := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-! ### Polynomial time -/

section PolyTime

attribute [local irreducible] dv

theorem polytime_coef :
    ComputableInPolyTime (fun p : ℕ × ℕ => coef p.1 p.2) (encPair encUnary encUnary) encNat := by
  unfold coef
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.choose p.2) (encPair encUnary encUnary)
      encNat := ComputableInPolyTime.binary_choose
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.factorial) (encPair encUnary encUnary)
      encNat := ComputableInPolyTime.binary_factorial.comp (ComputableInPolyTime.fst _ _)
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2.factorial) (encPair encUnary encUnary)
      encNat := ComputableInPolyTime.binary_factorial.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.binary_mul' h1 (ComputableInPolyTime.binary_div' h2 h3)

/-- The input of a term: the formula, the answers and the index `j`. -/
abbrev encTermIn : (CNF ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encCNF (encList encNat)) encUnary

theorem polytime_terms :
    ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => plusTerm (dv q.1.1).length q.1.2 q.2)
        encTermIn encNat ∧
      ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ =>
        minusTerm (dv q.1.1).length q.1.2 q.2) encTermIn encNat := by
  have hn : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => (dv q.1.1).length) encTermIn
      encUnary := polytime_n.comp (ComputableInPolyTime.fst _ _).fst'
  have hj : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => q.2) encTermIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hcoef := polytime_coef.comp (hn.prod hj)
  have hget := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.fst (encPair encCNF (encList encNat)) encUnary).snd' hj 0
  have hprod := ComputableInPolyTime.binary_mul' hcoef hget
  have hsub := ComputableInPolyTime.unary_sub' hn hj
  have hmod := ComputableInPolyTime.unary_mod' hsub (ComputableInPolyTime.const 2)
  have hc := ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 0)
  have h0 : ComputableInPolyTime (fun _ : (CNF ℕ × List ℕ) × ℕ => (0 : ℕ)) encTermIn encNat :=
    ComputableInPolyTime.const 0
  exact ⟨ComputableInPolyTime.ite hc hprod h0, ComputableInPolyTime.ite hc h0 hprod⟩

attribute [local irreducible] plusTerm minusTerm coef

theorem polytime_post : ComputableInPolyTime post (encPair encCNF (encList encNat)) encNat := by
  have hn : ComputableInPolyTime (fun x : CNF ℕ × List ℕ => (dv x.1).length)
      (encPair encCNF (encList encNat)) encUnary :=
    polytime_n.comp (ComputableInPolyTime.fst _ _)
  have hrange := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
  have hplus := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (f := fun x j => plusTerm (dv x.1).length x.2 j) hrange
      polytime_terms.1)
  have hminus := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (f := fun x j => minusTerm (dv x.1).length x.2 j) hrange
      polytime_terms.2)
  have hf := ComputableInPolyTime.binary_factorial.comp hn
  have h := ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_sub' hplus hminus)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hf hf) hf)
  exact h

end PolyTime

end Lemma21
