import Spec
import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Logics.Propositional.CNF.PolyTime

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The numbers of the parsimonious digit construction. -/
def nums (φ : CNF ℕ) : List ℕ :=
  ((List.range φ.distinctVars.length).flatMap fun i =>
      [ThreeSAT.octal (ThreeSAT.literalDigits φ i true),
        ThreeSAT.octal (ThreeSAT.literalDigits φ i false)]) ++
    (List.range φ.length).flatMap fun j =>
      [8 ^ (φ.distinctVars.length + j), 2 * 8 ^ (φ.distinctVars.length + j)]

/-- The target: digit one at each variable position and four at each clause position. -/
def tgt (φ : CNF ℕ) : ℕ :=
  ((List.range φ.distinctVars.length).map (8 ^ ·)).sum +
    ((List.range φ.length).map fun j => 4 * 8 ^ (φ.distinctVars.length + j)).sum

def total (φ : CNF ℕ) : ℕ := (nums φ).sum

def thrT (φ : CNF ℕ) : ℕ := tgt φ + ((total φ - tgt φ) - tgt φ) + 1

def thrE (φ : CNF ℕ) : ℕ := (total φ - (tgt φ + tgt φ)) + ((tgt φ + tgt φ) - total φ)

def rowB (φ : CNF ℕ) : List ℕ := thrE φ :: 0 :: thrT φ :: nums φ

def rowA (φ : CNF ℕ) : List ℕ := 0 :: thrT φ :: 0 :: List.replicate (nums φ).length 0

def toEntry (n : ℕ) : ℤ × ℤ := ((n : ℤ), 1)

def matrixOf (K : ℕ) (φ : CNF ℕ) : List (List (ℤ × ℤ)) :=
  List.replicate K ((rowA φ).map toEntry) ++ [(rowB φ).map toEntry]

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

theorem poly_total : ComputableInPolyTime total encCNF encNat := by
  unfold total
  exact binary_sum.comp poly_nums

attribute [local fun_prop] poly_nums poly_tgt poly_total

theorem poly_thrT : ComputableInPolyTime thrT encCNF encNat := by
  unfold thrT
  exact binary_add' (binary_add' poly_tgt (binary_sub' (binary_sub' poly_total poly_tgt) poly_tgt))
    (const 1)

theorem poly_thrE : ComputableInPolyTime thrE encCNF encNat := by
  unfold thrE
  exact binary_add' (binary_sub' poly_total (binary_add' poly_tgt poly_tgt))
    (binary_sub' (binary_add' poly_tgt poly_tgt) poly_total)

attribute [local fun_prop] poly_thrT poly_thrE

theorem poly_rowB : ComputableInPolyTime rowB encCNF (encList encNat) := by
  unfold rowB
  fun_prop

theorem poly_rowA : ComputableInPolyTime rowA encCNF (encList encNat) := by
  unfold rowA
  fun_prop

theorem poly_toEntry : ComputableInPolyTime toEntry encNat Spec.encEntry := by
  unfold toEntry Spec.encEntry
  fun_prop


attribute [local fun_prop] poly_rowA poly_rowB poly_toEntry

theorem poly_matrixOf (K : ℕ) :
    ComputableInPolyTime (matrixOf K) encCNF Spec.encMatrix := by
  unfold matrixOf Spec.encMatrix Spec.encRow
  fun_prop

/-- The instance built from a formula: the matrix with `K` copies of the row `A` and the row `B`,
and the row number `row`. -/
def red (K row : ℕ) (φ : CNF ℕ) : Problem.Instance :=
  ⟨matrixOf K (toSharpThreeSAT φ), row⟩

theorem poly_mk : ComputableInPolyTime (fun p : List (List (ℤ × ℤ)) × ℕ =>
    (⟨p.1, p.2⟩ : Problem.Instance)) Spec.encData Spec.enc :=
  of_eq fun _ => rfl

attribute [local fun_prop] poly_matrixOf

theorem poly_red (K row : ℕ) : ComputableInPolyTime (red K row) encCNF Spec.enc := by
  have h : ComputableInPolyTime (fun φ => (matrixOf K (toSharpThreeSAT φ), row)) encCNF
      Spec.encData := by
    unfold Spec.encData
    fun_prop
  exact poly_mk.comp h


/-- The number of items of the digit construction of `toSharpThreeSAT φ`. -/
def ell (φ : CNF ℕ) : ℕ := (nums (toSharpThreeSAT φ)).length

theorem poly_ell : ComputableInPolyTime ell encCNF encUnary := by
  unfold ell
  fun_prop

attribute [local fun_prop] poly_ell

theorem poly_pow_ell : ComputableInPolyTime (fun φ => 2 ^ ell φ) encCNF encNat :=
  binary_two_pow.comp poly_ell

theorem poly_pow_ell3 : ComputableInPolyTime (fun φ => 2 ^ (ell φ + 3)) encCNF encNat := by
  have : ComputableInPolyTime (fun φ => ell φ + 3) encCNF encUnary := by fun_prop
  exact binary_two_pow.comp this

/-- Recovery `N - 2 ^ ℓ`. -/
def post1 (p : CNF ℕ × ℕ) : ℕ := p.2 - 2 ^ ell p.1

/-- Recovery `N / 2 - 2 ^ ℓ`. -/
def post2 (p : CNF ℕ × ℕ) : ℕ := p.2 / 2 - 2 ^ ell p.1

/-- Recovery `N - 2 ^ (ℓ + 3) - 2 ^ ℓ`. -/
def post3 (p : CNF ℕ × ℕ) : ℕ := p.2 - 2 ^ (ell p.1 + 3) - 2 ^ ell p.1

theorem poly_post1 : ComputableInPolyTime post1 (encPair encCNF encNat) encNat := by
  unfold post1
  exact binary_sub' (snd encCNF encNat) (poly_pow_ell.comp (fst encCNF encNat))

theorem poly_post2 : ComputableInPolyTime post2 (encPair encCNF encNat) encNat := by
  unfold post2
  exact binary_sub' (binary_div' (snd encCNF encNat) (const 2))
    (poly_pow_ell.comp (fst encCNF encNat))

theorem poly_post3 : ComputableInPolyTime post3 (encPair encCNF encNat) encNat := by
  unfold post3
  exact binary_sub' (binary_sub' (snd encCNF encNat) (poly_pow_ell3.comp (fst encCNF encNat)))
    (poly_pow_ell.comp (fst encCNF encNat))

end Proof
