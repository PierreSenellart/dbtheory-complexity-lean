import Proof.HardU
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT
import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree

/-!
# Hardness, part 2: tokens of formulas

Facts about the prefix tokens of a formula: the length of the subformula starting at a position,
and the value of that subformula, read off the tokens.
-/

namespace Problem.Hard

open Cslib.Logic.PL Cslib.Complexity

abbrev Tok := QBF.Kind × ℕ

/-- The number of immediate subformulas of a node. -/
def arity : QBF.Kind → ℕ
  | .not => 1
  | .and => 2
  | .or => 2
  | .ex => 1
  | .all => 1
  | _ => 0

def arSum (l : List Tok) : ℕ := (l.map fun t => arity t.1).sum

/-- The length of the subformula starting at position `j` of the token list `T`. -/
def subLen (T : List Tok) (j : ℕ) : ℕ :=
  ((List.range (T.length + 1)).find? fun m =>
    decide (1 ≤ m ∧ m = 1 + arSum ((T.drop j).take m))).getD 0

lemma arSum_append (a b : List Tok) : arSum (a ++ b) = arSum a + arSum b := by
  simp [arSum]

lemma arSum_cons (t : Tok) (a : List Tok) : arSum (t :: a) = arity t.1 + arSum a := by
  simp [arSum]

/-- Proper prefixes of the tokens of a formula are incomplete, and all tokens are complete. -/
theorem tokens_count (ψ : QBF ℕ) :
    1 + arSum ψ.tokens = ψ.tokens.length ∧
      ∀ m < ψ.tokens.length, m < 1 + arSum (ψ.tokens.take m) := by
  induction ψ with
  | var v => simp [QBF.tokens, arSum, arity]
  | top => simp [QBF.tokens, arSum, arity]
  | bot => simp [QBF.tokens, arSum, arity]
  | not ψ ih | ex _ ψ ih | all _ ψ ih =>
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [QBF.tokens, arSum_cons, List.length_cons, arity]; omega
    · rcases m with _ | m
      · omega
      · simp only [QBF.tokens, List.take_succ_cons, arSum_cons, arity, List.length_cons] at hm ⊢
        have := ih.2 m (by omega)
        omega
  | and ψ χ ih₁ ih₂ | or ψ χ ih₁ ih₂ =>
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [QBF.tokens, arSum_cons, arSum_append, List.length_cons, List.length_append,
        arity]
      omega
    · rcases m with _ | m
      · omega
      · simp only [QBF.tokens, List.take_succ_cons, arSum_cons, arity, List.length_cons,
          List.length_append] at hm ⊢
        by_cases hm' : m < ψ.tokens.length
        · rw [List.take_append_of_le_length (by omega)]
          have := ih₁.2 m hm'
          omega
        · rw [List.take_append, List.take_of_length_le (l := ψ.tokens) (by omega), arSum_append]
          have := ih₂.2 (m - ψ.tokens.length) (by omega)
          have := ih₁.1
          omega

lemma find?_range_eq_some {n k : ℕ} {p : ℕ → Bool} (hk : k < n) (hp : p k = true)
    (hlt : ∀ i < k, p i = false) : (List.range n).find? p = some k := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, k, by simpa using hk, by simp, fun j hj => ?_⟩
  simp [hlt j hj]

/-- The length of the subformula starting at a position. -/
theorem subLen_eq {T : List Tok} {j : ℕ} {ψ : QBF ℕ} {rest : List Tok}
    (h : T.drop j = ψ.tokens ++ rest) : subLen T j = ψ.tokens.length := by
  unfold subLen
  have hlen : ψ.tokens.length ≤ T.length := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_append] at this
    omega
  have hpos := QBF.tokens_ne_nil ψ
  have hpos' : 1 ≤ ψ.tokens.length := List.length_pos_iff.2 hpos
  rw [find?_range_eq_some (k := ψ.tokens.length) (by omega)]
  · rfl
  · rw [h, List.take_left' rfl]
    simp [hpos', (tokens_count ψ).1]
  · intro i hi
    rw [h, List.take_append_of_le_length (by omega)]
    have := (tokens_count ψ).2 i hi
    simp only [decide_eq_false_iff_not, not_and]
    omega

/-- The value of the subformula starting at position `k`, read off the tokens. -/
def subVal (σ : ℕ → Bool) (T : List Tok) (k : ℕ) : Bool :=
  ((T.drop k).reverse.foldl (QBF.evalStep σ) []).headD false

theorem subVal_eq {σ : ℕ → Bool} {T : List Tok} {k : ℕ} {ψ : QBF ℕ} {rest : List Tok}
    (h : T.drop k = ψ.tokens ++ rest) (hψ : ψ.QuantifierFree) : subVal σ T k = ψ.eval σ := by
  unfold subVal
  rw [h, List.reverse_append, List.foldl_append, QBF.foldl_evalStep hψ]
  rfl

lemma drop_succ_of_drop {T : List Tok} {k : ℕ} {t : Tok} {L : List Tok}
    (h : T.drop k = t :: L) : T.drop (k + 1) = L := by
  rw [← List.drop_drop, h]; rfl

lemma getElem?_of_drop {T : List Tok} {k : ℕ} {t : Tok} {L : List Tok}
    (h : T.drop k = t :: L) : T[k]? = some t := by
  have := congrArg (fun l => l[0]?) h
  simpa using this

end Problem.Hard
