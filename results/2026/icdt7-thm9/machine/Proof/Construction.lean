import Spec
import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# The reduction from #3SAT to `Problem.count`

A parsimonious variant of Sipser's digit construction (slack numbers `1` and `2` at each clause
digit, target digit `4`), followed by the threshold construction of the paper (Lemma 10), with
`K` extra unit columns so that the exact count can be read off modulo `2 ^ K`.
-/

namespace Thm9

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The numbers of the parsimonious digit construction. -/
def nums (φ : CNF ℕ) : List ℕ :=
  ((List.range φ.distinctVars.length).flatMap fun i =>
      [ThreeSAT.octal (ThreeSAT.literalDigits φ i true),
        ThreeSAT.octal (ThreeSAT.literalDigits φ i false)]) ++
    (List.range φ.length).flatMap fun j =>
      [8 ^ (φ.distinctVars.length + j), 2 * 8 ^ (φ.distinctVars.length + j)]

/-- The target of the parsimonious digit construction. -/
def tgt (φ : CNF ℕ) : ℕ :=
  ((List.range φ.distinctVars.length).map (8 ^ ·)).sum +
    ((List.range φ.length).map fun j => 4 * 8 ^ (φ.distinctVars.length + j)).sum

/-- Width at most three. -/
def guard (φ : CNF ℕ) : Bool := φ.all fun c => decide (c.length ≤ 3)

/-- Guarded numbers. -/
def gNums (φ : CNF ℕ) : List ℕ := if guard φ then nums φ else []

/-- Guarded target. -/
def gTgt (φ : CNF ℕ) : ℕ := if guard φ then tgt φ else 1

/-- Number of unit columns. -/
def K (φ : CNF ℕ) : ℕ := (gNums φ).length + 2

/-- The instance built from a formula. -/
def red (φ : CNF ℕ) : Problem.Instance :=
  ((0 : ℚ), (((K φ + 1) * gTgt φ : ℕ) : ℚ)) ::
    (List.replicate (K φ) ((1 : ℚ), (0 : ℚ)) ++
      (gNums φ).map (fun v => ((((K φ + 1) * v : ℕ) : ℚ), (0 : ℚ))))

/-- The recovery map. -/
def post (p : CNF ℕ × ℕ) : ℕ := p.2 % 2 ^ K p.1 - 1

/-! ### Polynomial time -/

@[local fun_prop]
private theorem eight_pow : ComputableInPolyTime (fun p : ℕ => 8 ^ p) encUnary encNat := by
  fun_prop

theorem poly_nums : ComputableInPolyTime nums encCNF (encList encNat) := by
  unfold nums
  apply listAppend'
  · apply flatMapWithInput (by fun_prop)
    fun_prop
  · apply flatMapWithInput (by fun_prop)
    fun_prop

theorem poly_tgt : ComputableInPolyTime tgt encCNF encNat := by
  unfold tgt
  fun_prop

theorem poly_guard : ComputableInPolyTime guard encCNF encBool :=
  computableInPolyTime_all_length_le 3

theorem poly_gNums : ComputableInPolyTime gNums encCNF (encList encNat) := by
  unfold gNums
  exact poly_guard.ite poly_nums (by fun_prop)

theorem poly_gTgt : ComputableInPolyTime gTgt encCNF encNat := by
  unfold gTgt
  exact poly_guard.ite poly_tgt (by fun_prop)

theorem poly_K : ComputableInPolyTime K encCNF encUnary := by
  unfold K
  have := poly_gNums
  fun_prop


theorem poly_natCastRat : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat := by
  have h := rat_intCast.comp intBin_natCast
  simpa only [Function.comp_def, Int.cast_natCast] using h

theorem poly_red : ComputableInPolyTime red encCNF Spec.enc := by
  have hK := poly_K
  have hN := poly_gNums
  have hT := poly_gTgt
  have hc := poly_natCastRat
  have hc' : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat := hc
  unfold red Spec.enc Spec.encColumn
  apply cons'
  · fun_prop
  apply listAppend'
  · fun_prop
  · apply mapWithInput hN
    fun_prop

theorem poly_post : ComputableInPolyTime post (encPair encCNF encNat) encNat := by
  have hK := poly_K
  unfold post
  apply binary_sub' _ (by fun_prop)
  apply binary_mod' (by fun_prop)
  have := binary_two_pow.comp (hK.comp (fst encCNF encNat))
  exact this

end Thm9
