import Proof.Decode
import Proof.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

/-! The post-processing of the bits read from the oracle. -/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity Cslib.LinearAlgebra
open scoped RatTable LinearSystemInput LinearSolveResult

variable {γ : Type} {input : γ ↪ List Bool}

/-- The `m`-th value read from the bits. -/
@[irreducible] def valueAt (A : List (List Bool)) (bits : List Bool) (m : ℕ) : ℚ :=
  decodeRat (ofBits ((bits.drop (m * Lbits A)).take (Lbits A)))

/-- The right-hand side of the system. -/
def rhsOf (A : List (List Bool)) (bits : List Bool) : List ℚ :=
  (List.range (Dval A + 1)).map (valueAt A bits) ++ [0]

/-- The coefficient of the last equation, written with machine operations. -/
def coefC' (A : List (List Bool)) (j : ℕ) : ℚ :=
  if 2 * A.length * reps A ≤ j then
    ((if A.length % 2 = 0 then ((j - 2 * A.length * reps A).choose A.length : ℤ)
      else -((j - 2 * A.length * reps A).choose A.length : ℤ) : ℤ) : ℚ)
  else 0

lemma coefC'_eq (A : List (List Bool)) (j : ℕ) : coefC' A j = coefC A j := by
  unfold coefC' coefC
  split_ifs with h1 h2
  · rw [Even.neg_one_pow (Nat.even_iff.2 h2)]; push_cast; ring
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; push_cast; ring
  · rfl

/-- The entries of the matrix, written with machine operations. -/
def matEntry' (A : List (List Bool)) (m j : ℕ) : ℚ :=
  if m ≤ Dval A then (if j ≤ Dval A then Rat.divInt 1 ((m + j + 1 : ℕ) : ℤ) else 0)
  else (if j ≤ Dval A then -coefC' A j else 1)

lemma matEntry'_eq (A : List (List Bool)) (m j : ℕ) : matEntry' A m j = matEntry A m j := by
  unfold matEntry' matEntry
  rw [coefC'_eq, Rat.divInt_eq_div]
  push_cast
  rfl

/-- The system, written with machine operations. -/
def sysOf' (A : List (List Bool)) (rhs : List ℚ) : LinearSystemInput :=
  ⟨⟨Dval A + 2, Dval A + 2,
    (List.range (Dval A + 2)).map fun m => (List.range (Dval A + 2)).map fun j => matEntry' A m j⟩,
    rhs⟩

lemma sysOf'_eq (A : List (List Bool)) (rhs : List ℚ) : sysOf' A rhs = sysOf A rhs := by
  simp only [sysOf', sysOf, matEntry'_eq]

/-- The post-processing: the number of perfect matchings. -/
def post (A : List (List Bool)) (bits : List Bool) : ℕ :=
  (((ratSolve (sysOf' A (rhsOf A bits))).solution.getD []).getD (Dval A + 1) 0).num.toNat



theorem Lbits_polyTime : ComputableInPolyTime Lbits encBoolTable encUnary := by
  unfold Lbits
  fun_prop

@[fun_prop]
theorem Lbits_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => Lbits (t x)) input encUnary :=
  Lbits_polyTime.comp ht

@[fun_prop]
theorem decodeRat_polyTime' {v : γ → ℕ} (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun x => decodeRat (v x)) input encRat :=
  decodeRat_polyTime.comp hv

theorem valueAt_polyTime :
    ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ => valueAt p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolTable encBits) encUnary) encRat := by
  unfold valueAt
  have := ComputableInPolyTime.bitsToNat
  fun_prop


@[fun_prop]
theorem valueAt_polyTime' {t : γ → List (List Bool)} {b : γ → List Bool} {m : γ → ℕ}
    (ht : ComputableInPolyTime t input encBoolTable) (hb : ComputableInPolyTime b input encBits)
    (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun x => valueAt (t x) (b x) (m x)) input encRat := by
  have h := valueAt_polyTime.comp ((ht.prod hb).prod hm)
  exact h

theorem rhsOf_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => rhsOf p.1 p.2)
      (encPair encBoolTable encBits) (encList encRat) := by
  unfold rhsOf
  fun_prop

theorem coefC'_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => coefC' p.1 p.2)
      (encPair encBoolTable encUnary) encRat := by
  unfold coefC'
  have hc : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ => (p.2 - 2 * p.1.length * reps p.1).choose p.1.length)
      (encPair encBoolTable encUnary) encNat := ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop)
  have hpar : ComputableInPolyTime (fun p : List (List Bool) × ℕ => decide (p.1.length % 2 = 0))
      (encPair encBoolTable encUnary) encBool := by fun_prop
  fun_prop


@[fun_prop]
theorem coefC'_polyTime' {t : γ → List (List Bool)} {j : γ → ℕ}
    (ht : ComputableInPolyTime t input encBoolTable) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => coefC' (t x) (j x)) input encRat := by
  have h := coefC'_polyTime.comp (ht.prod hj)
  exact h

theorem matEntry'_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => matEntry' p.1 p.2.1 p.2.2)
      (encPair encBoolTable (encPair encUnary encUnary)) encRat := by
  unfold matEntry'
  fun_prop

@[fun_prop]
theorem matEntry'_polyTime' {t : γ → List (List Bool)} {m j : γ → ℕ}
    (ht : ComputableInPolyTime t input encBoolTable) (hm : ComputableInPolyTime m input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => matEntry' (t x) (m x) (j x)) input encRat := by
  have h := matEntry'_polyTime.comp (ht.prod (hm.prod hj))
  exact h

theorem sysOf'_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List ℚ => sysOf' p.1 p.2)
      (encPair encBoolTable (encList encRat)) LinearSystemInput.enc := by
  unfold sysOf'
  fun_prop

theorem post_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => post p.1 p.2)
      (encPair encBoolTable encBits) encNat := by
  unfold post
  have h1 : ComputableInPolyTime (fun p : List (List Bool) × List Bool => sysOf' p.1 (rhsOf p.1 p.2))
      (encPair encBoolTable encBits) LinearSystemInput.enc := by
    have := sysOf'_polyTime.comp ((ComputableInPolyTime.fst _ _).prod rhsOf_polyTime)
    exact this
  have h2 := ratSolve_computableInPolyTime.comp h1
  fun_prop

end Proof
