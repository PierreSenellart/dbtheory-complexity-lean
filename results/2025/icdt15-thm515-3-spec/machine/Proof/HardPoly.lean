import Proof.HardCorrect
import Proof.Enc

/-!
# The gates of a formula computed by a scan of its tokens
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- Clamp a stack entry. -/
def clampN (a n : ℕ) : ℕ := if a ≤ n then a else n

/-- The second entry of a stack. -/
def second (l : List ℕ) : ℕ := l.tail.headD 0

/-- One step of the right-to-left scan: the stack holds the nodes of the subformulas read so
far (their roots); `n` clamps the stack entries. -/
def stepAt (n : ℕ) : QBF.Kind → ℕ → ℕ → List ℕ × List (QBF.Kind × Atom) →
    List ℕ × List (QBF.Kind × Atom)
  | .var, v, i, st => (i :: st.1, (.var, ⟨relNode i, [2 * i, 2 * v + 1]⟩) :: st.2)
  | .top, _, i, st => (i :: st.1, (.top, ⟨relNode i, [2 * i]⟩) :: st.2)
  | .bot, _, i, st => (i :: st.1, (.bot, ⟨relNode i, [2 * i]⟩) :: st.2)
  | .not, _, i, st => (i :: st.1.tail,
      (.not, ⟨relNode i, [2 * i, 2 * clampN (st.1.headD 0) n]⟩) :: st.2)
  | .and, _, i, st => (i :: st.1.tail.tail,
      (.and, ⟨relNode i, [2 * i, 2 * clampN (st.1.headD 0) n,
        2 * clampN (second st.1) n]⟩) :: st.2)
  | .or, _, i, st => (i :: st.1.tail.tail,
      (.or, ⟨relNode i, [2 * i, 2 * clampN (st.1.headD 0) n,
        2 * clampN (second st.1) n]⟩) :: st.2)
  | .ex, _, _, st => st
  | .all, _, _, st => st

def stepG (n : ℕ) (st : List ℕ × List (QBF.Kind × Atom)) (e : (QBF.Kind × ℕ) × ℕ) :
    List ℕ × List (QBF.Kind × Atom) :=
  stepAt n e.1.1 e.1.2 e.2 st

def gatesFold (toks : List (QBF.Kind × ℕ)) : List (QBF.Kind × Atom) :=
  (toks.zipIdx.reverse.foldl (stepG toks.length) ([], [])).2

lemma fold_gateList {φ : QBF ℕ} (hφ : φ.QuantifierFree) (n off : ℕ) (s : List ℕ)
    (o : List (QBF.Kind × Atom)) (hn : off + φ.tokens.length ≤ n) :
    (φ.tokens.zipIdx off).reverse.foldl (stepG n) (s, o) = (off :: s, gateList φ off ++ o) := by
  induction φ generalizing off s o with
  | var v => rfl
  | top => rfl
  | bot => rfl
  | not φ ih =>
    simp only [QBF.tokens, List.zipIdx_cons, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at hn ⊢
    simp only [List.length_cons] at hn
    rw [ih hφ (off + 1) s o (by omega)]
    simp only [stepG, stepAt, List.tail_cons, List.headD_cons, gateList, List.cons_append]
    have h1 : off + 1 ≤ n := by omega
    simp only [clampN, h1, ite_true]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.zipIdx_cons, List.zipIdx_append, List.reverse_cons,
      List.reverse_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at hn ⊢
    simp only [List.length_cons, List.length_append] at hn
    rw [ihψ hφ.2 _ s o (by omega), ihφ hφ.1 (off + 1) _ _ (by omega)]
    simp only [stepG, stepAt, List.tail_cons, List.headD_cons, gateList, List.cons_append,
      List.append_assoc]
    have h1 : off + 1 ≤ n := by omega
    have h2 : off + 1 + φ.tokens.length ≤ n := by omega
    simp only [clampN, second, List.tail_cons, List.headD_cons, h1, h2, ite_true]
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

theorem gatesFold_eq {φ : QBF ℕ} (hφ : φ.QuantifierFree) : gatesFold φ.tokens = gateList φ 0 := by
  unfold gatesFold
  rw [fold_gateList hφ _ 0 [] [] (by omega)]
  simp

end Hard
