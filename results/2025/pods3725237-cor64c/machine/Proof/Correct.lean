import Proof.Eval

/-!
# Correctness of the reduction from `Π₂`-quantified Boolean formulas
-/

namespace Proof
open Problem Cslib.Logic.PL Cslib.Complexity

theorem atom1_letters (j : ℕ) :
    (∃ c, (atom1 j).2.1 = [c]) ∨ ∃ i, (atom1 j).2.1 = [25 + 8 * i, 26 + 8 * i] := by
  unfold atom1
  split_ifs
  · exact .inl ⟨_, rfl⟩
  · unfold readerTri
    split_ifs
    · exact .inr ⟨_, rfl⟩
    all_goals exact .inl ⟨_, rfl⟩

/-- The choice of letters on `D1` given by the values `w1` of the universal variables. -/
def chiOf (w1 : List Bool) (a : Tri) : ℕ :=
  if a.2.1.length = 2 then
    (if w1.getD ((a.2.1.headD 0 - 25) / 8) false then a.2.1.headD 0 else a.2.1.headD 0 + 1)
  else a.2.1.headD 0

theorem chiOf_valid (n1 : ℕ) (w1 : List Bool) : Valid n1 (chiOf w1) := by
  intro a ha
  obtain ⟨j, _, rfl⟩ := mem_D1.1 ha
  rcases atom1_letters j with ⟨c, hc⟩ | ⟨i, hi⟩
  · simp [chiOf, hc]
  · simp only [chiOf, hi, List.length_cons, List.length_nil, List.headD_cons]
    split_ifs <;> simp <;> omega

theorem atom1_univ (i : ℕ) : atom1 (24 + 7 * i) = (22 + 6 * i, [25 + 8 * i, 26 + 8 * i], 4) := by
  rw [show 24 + 7 * i = 24 + 7 * i + 0 by rfl, atom1_reader i 0 (by omega),
    readerTri_eq i 0 (by omega)]
  rfl

theorem sig_chiOf {n1 : ℕ} (w1 : List Bool) {i : ℕ} :
    sig (chiOf w1) i = w1.getD i false := by
  unfold sig
  rw [atom1_univ]
  have : (25 + 8 * i - 25) / 8 = i := by omega
  simp only [chiOf, List.length_cons, List.length_nil, List.headD_cons, this, Nat.reduceAdd,
    ite_true]
  cases w1.getD i false <;> simp

theorem holds_iff_qbf {n1 : ℕ} {L : List ℕ} {φ : QBF ℕ} (hφ : φ.QuantifierFree)
    (hn1 : n1 ≤ L.length) :
    Holds (D1 n1) (D2 n1 L φ.tokens.reverse) ↔
      ∀ w1 : List Bool, w1.length = n1 → ∃ w2 : List Bool, w2.length = L.length - n1 ∧
        φ.eval (QBF.updates (fun _ => false) L (w1 ++ w2)) = false := by
  constructor
  · intro hH w1 hw1
    have hv := chiOf_valid n1 w1
    obtain ⟨β, hβ, hσ⟩ := (holdsFor_iff_csp hv L _).1 (hH _ hv)
    refine (csp_iff hφ hw1 hn1).1 ⟨β, hβ, fun i hi => ?_⟩
    rw [hσ i hi, sig_chiOf (n1 := n1)]
  · intro hQ χ hχ
    let w1 := (List.range n1).map (sig χ)
    have hw1 : w1.length = n1 := by simp [w1]
    obtain ⟨β, hβ, hσ⟩ := (csp_iff hφ hw1 hn1).2 (hQ w1 hw1)
    refine (holdsFor_iff_csp hχ L _).2 ⟨β, hβ, fun i hi => ?_⟩
    rw [hσ i hi]
    simp [w1, List.getD_eq_getElem?_getD, hi]

/-! ## The reduction on prenex formulas -/

def nOne (P : PrenexQBF) : ℕ := (P.blocks.headD []).length

def reduce (P : PrenexQBF) : Instance :=
  mkInstance (alpha (nOne P)) (D1 (nOne P)) (D2 (nOne P) P.blocks.flatten P.matrix.tokens.reverse)

theorem reduce_correct (P : PrenexQBF) (hP : P.WellFormed 2) (q : Param) :
    IsYes q (reduce P) ↔ ¬ (P.formula true).eval (fun _ => false) = true := by
  obtain ⟨hlen, hqf, _⟩ := hP
  obtain ⟨b1, b2, hb⟩ := List.length_eq_two.1 hlen
  have hn1 : nOne P = b1.length := by simp [nOne, hb]
  have hL : P.blocks.flatten = b1 ++ b2 := by simp [hb]
  rw [reduce, isYes_iff (good _ _ _), holds_iff_qbf hqf (by rw [hL, hn1]; simp),
    PrenexQBF.eval_formula, hn1, hL, hb]
  simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
    alternation_nil, List.append_nil, not_exists, not_and, not_forall, exists_prop,
    List.length_append, List.flatten_cons, List.flatten_nil]
  refine forall_congr' fun w1 => imp_congr_right fun _ => exists_congr fun w2 => ?_
  simp only [Nat.add_sub_cancel_left, Bool.not_eq_true]

end Proof
