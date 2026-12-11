import Spec
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # The reduction from SAT, as plain functions, and its polynomial-time certificate -/

namespace ProofRed
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- The bits of the entry of variable `v` in clause `c`. -/
def entBits (c : Clause ℕ) (v : ℕ) : List Bool :=
  [false, decide ((v, true) ∈ c) == decide ((v, false) ∈ c), decide ((v, false) ∈ c)]

/-- The implicit representation of a formula, as bits. -/
def Ibits (φ : CNF ℕ) : List Bool :=
  (φ.distinctVars.flatMap fun _ => [false, true, false]) ++ [true, true, true] ++
    φ.flatMap fun c => (φ.distinctVars.flatMap fun v => entBits c v) ++ [true, true, false]

/-- The tuple of fields of the target instance. -/
def redFields (φ : CNF ℕ) : List Bool × ℕ × ℤ × ℕ :=
  (Ibits φ, φ.distinctVars.length + 2, ((4 ^ (φ.distinctVars.length + 1) + 2 : ℕ) : ℤ),
    3 * 4 ^ φ.distinctVars.length)

theorem polyTime_Ibits_list : ComputableInPolyTime Ibits encCNF (encList encBool) := by
  have hdv : ComputableInPolyTime CNF.distinctVars
      (encList (encList (encPair encNat encBool))) (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  unfold Ibits entBits
  fun_prop

theorem polyTime_Ibits : ComputableInPolyTime Ibits encCNF encBits :=
  (bits_encList_polyTime encBool).2.comp polyTime_Ibits_list

theorem polyTime_n : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
  (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)

theorem polyTime_redFields : ComputableInPolyTime redFields encCNF Spec.encFields := by
  have hn := polyTime_n
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length + 2) encCNF encNat :=
    binary_add' (unary_to_binary.comp hn) (const 2)
  have hpow : ComputableInPolyTime (fun φ : CNF ℕ => 4 ^ φ.distinctVars.length) encCNF encNat :=
    binary_pow' (const 4) hn
  have hpow1 : ComputableInPolyTime (fun φ : CNF ℕ => 4 ^ (φ.distinctVars.length + 1)) encCNF
      encNat := binary_pow' (const 4) (unary_add' hn (const 1))
  have hnum : ComputableInPolyTime (fun φ : CNF ℕ => ((4 ^ (φ.distinctVars.length + 1) + 2 : ℕ) : ℤ))
      encCNF encIntBin := intBin_natCast.comp (binary_add' hpow1 (const 2))
  have hden : ComputableInPolyTime (fun φ : CNF ℕ => 3 * 4 ^ φ.distinctVars.length) encCNF encNat :=
    binary_mul.comp ((const 3).prod hpow)
  exact polyTime_Ibits.prod (hk.prod (hnum.prod hden))

/-- The reduction. -/
def red (φ : CNF ℕ) : Problem.Instance :=
  ⟨(redFields φ).1, (redFields φ).2.1, (redFields φ).2.2.1, (redFields φ).2.2.2⟩

theorem polyTime_red : ComputableInPolyTime red encCNF Spec.enc := by
  have hmk : ComputableInPolyTime (fun t : List Bool × ℕ × ℤ × ℕ =>
      (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Problem.Instance)) Spec.encFields Spec.enc :=
    of_eq fun _ => rfl
  exact hmk.comp polyTime_redFields

end ProofRed
