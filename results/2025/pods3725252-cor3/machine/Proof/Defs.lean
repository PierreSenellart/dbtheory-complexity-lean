import Spec
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The reduction from EU3SAT to MCS Assessment: definitions

This follows Section 3 of Buzzega, Conte, Kobayashi, Kurita, Punzi (PODS 2025), with the
following representation choices.

* The variables of the (padded) formula are listed without repetition in `Vs`
  (order of first occurrence); they play the role of `x₁, …, x_v`.
* The literal `x_y` is the symbol `4 * y`, the literal `x̄_y` is `4 * y + 2`.
* `S0 Vs = x₁ x̄₁ … x_v x̄_v` and `R Vs = x_v x̄_v … x₁ x̄₁`.
* For a clause `c`, `clauseStr Vs c` is `R^{α-1} ℓ₁ R^{β-α} ℓ₂ R^{γ-β} ℓ₃ R^{v-γ}`, written
  as `L(y₁) (R L(y₂)) … (R L(y_v))`, where `L(y)` is the literal of `c` on variable `y`, if any.
* The paper assumes that no variable occurs in every clause; we enforce this by `pad`, which
  shifts every variable by `6` and adds the clauses `x₀ ∨ x₁ ∨ x₂` and `x₃ ∨ x₄ ∨ x₅`.
* Each string is prefixed by its own odd symbol (`1` for `S0`, `2 i + 3` for clause `i`): such a
  symbol occurs in no other string, so this does not change the common subsequences, and it makes
  the list of strings strictly increasing in lexicographic order, i.e. already sorted as
  `Spec.enc` requires.
-/

open Cslib.Logic.PL Cslib.Complexity

namespace MCSRed

/-- Shift all variables by `6` and add two clauses over the fresh variables `0, …, 5`. -/
def pad (φ : CNF ℕ) : CNF ℕ :=
  [(0, true), (1, true), (2, true)] :: [(3, true), (4, true), (5, true)] ::
    φ.map (fun c => c.map fun l => (l.1 + 6, l.2))

/-- The variables of a formula, without repetitions. -/
def vars (ψ : CNF ℕ) : List ℕ :=
  (ψ.flatMap fun c => c.map Prod.fst).eraseDupsBy fun a b => decide (a = b)

/-- The two literals `x_y x̄_y`. -/
def pr (y : ℕ) : List ℕ := [4 * y, 4 * y + 2]

/-- `S₀ = x₁ x̄₁ … x_v x̄_v`. -/
def S0 (Vs : List ℕ) : List ℕ := Vs.flatMap pr

/-- `R = x_v x̄_v … x₁ x̄₁`. -/
def R (Vs : List ℕ) : List ℕ := Vs.reverse.flatMap pr

/-- The literal of clause `c` on variable `y`, as a string of length at most one. -/
def lit (c : Clause ℕ) (y : ℕ) : List ℕ :=
  if decide ((y, true) ∈ c) then [4 * y] else if decide ((y, false) ∈ c) then [4 * y + 2] else []

/-- The string `S_i` of a clause. -/
def clauseStr (Vs : List ℕ) (c : Clause ℕ) : List ℕ :=
  lit c (Vs.headD 0) ++ Vs.tail.flatMap (fun y => R Vs ++ lit c y)

/-- The strings of the instance, each with its distinct odd prefix symbol. -/
def stringsOf (Vs : List ℕ) (ψ : CNF ℕ) : List (List ℕ) :=
  (1 :: S0 Vs) :: ψ.zipIdx.map (fun p => (2 * p.2 + 3) :: clauseStr Vs p.1)

/-- The reduction, as a pair (list of strings, threshold). Ill-formed inputs go to a fixed
no-instance. -/
def out (φ : CNF ℕ) : List (List ℕ) × ℤ :=
  if EUThreeSAT.syntaxCheck φ then (stringsOf (vars (pad φ)) (pad φ), ((vars (pad φ)).length : ℤ))
  else ([], 1)

/-- The reduction. -/
def red (φ : CNF ℕ) : Problem.Instance := ⟨(out φ).1.toFinset, (out φ).2⟩

end MCSRed
