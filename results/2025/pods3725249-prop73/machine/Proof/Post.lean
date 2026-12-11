import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives

/-! # The post-processing: recovering `#SAT` from the `n + 1` oracle values -/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL Cslib.Complexity

/-- The `i`-th term of the alternating sum, computed from the value `v` of the `i`-th query. -/
def bigT (n i v : ℕ) : ℕ :=
  n.choose i * ((2 * n + 1).factorial / (n + 1 + i)) *
    (((2 * n + i + 1).factorial - v) / (n + i).factorial)

/-- The sum of the terms of parity `par`. -/
def sumParity (n : ℕ) (vals : List ℕ) (par : ℕ) : ℕ :=
  ((List.range (n + 1)).map fun i => if (i % 2 == par) then bigT n i (vals.getD i 0) else 0).sum

/-- The recovered count. -/
def recover (n : ℕ) (vals : List ℕ) : ℕ :=
  (sumParity n vals 0 - sumParity n vals 1) / n.factorial ^ 3

/-- The syntactic condition under which the reduction is used. -/
def goodSyntax (φ : CNF ℕ) : Bool := φ.all fun c => decide (c.length ≤ 3) && !c.isEmpty

/-- The post-processing. -/
def post (p : CNF ℕ × List ℕ) : ℕ := if goodSyntax p.1 then recover p.1.numVars p.2 else 0

abbrev encPost : CNF ℕ × List ℕ ↪ List Bool := encPair encCNF (encList encNat)

theorem goodSyntax_pt : ComputableInPolyTime goodSyntax encCNF encBool := by
  unfold goodSyntax
  fun_prop

theorem sumParity_pt (par : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × List ℕ => sumParity p.1.numVars p.2 par)
      encPost encNat := by
  unfold sumParity
  have hn : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.1.numVars) encPost encUnary :=
    (CNF.computableInPolyTime_numVars encNat).comp (fst _ _)
  refine binary_sum.comp (mapWithInput (range.comp (unary_add' hn (const 1))) ?_)
  -- context: (p, i)
  let E := encPair encPost encUnary
  have hN : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => q.1.1.numVars) E encUnary :=
    hn.comp (fst _ _)
  have hI : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => q.2) E encUnary := snd _ _
  have hv : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0) E encNat :=
    listGetDWithInput ((snd _ _).comp (fst _ _)) hI 0
  have htest : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => (q.2 % 2 == par)) E
      encBool := unary_beq (unary_mod' hI (const 2)) (const par)
  refine ite' htest ?_ (const 0)
  unfold bigT
  have hfac : ∀ {m : (CNF ℕ × List ℕ) × ℕ → ℕ}, ComputableInPolyTime m E encUnary →
      ComputableInPolyTime (fun q => (m q).factorial) E encNat :=
    fun h => binary_factorial.comp h
  have hbin : ∀ {m : (CNF ℕ × List ℕ) × ℕ → ℕ}, ComputableInPolyTime m E encUnary →
      ComputableInPolyTime m E encNat := fun h => unary_to_binary.comp h
  have h2n1 : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => 2 * q.1.1.numVars + 1) E
      encUnary := unary_add' (unary_mul' (const 2) hN) (const 1)
  refine binary_mul' (binary_mul' (binary_choose' hN hI) (binary_div' (hfac h2n1)
    (hbin (unary_add' (unary_add' hN (const 1)) hI)))) (binary_div' (binary_sub' ?_ hv)
      (hfac (unary_add' hN hI)))
  exact hfac (unary_add' (unary_add' (unary_mul' (const 2) hN) hI) (const 1))

theorem post_pt : ComputableInPolyTime post encPost encNat := by
  unfold post recover
  have hn : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.1.numVars) encPost encUnary :=
    (CNF.computableInPolyTime_numVars encNat).comp (fst _ _)
  refine ite' (goodSyntax_pt.comp (fst _ _)) ?_ (const 0)
  exact binary_div' (binary_sub' (sumParity_pt 0) (sumParity_pt 1))
    (binary_pow' (binary_factorial.comp hn) (const 3))

end Proof
