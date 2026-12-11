import Proof.Verifier
import CslibFrontier.Computability.Complexity.Problems.Partition

/-!
# The reduction from Partition

For a list `a` of natural numbers with sum `A > 0` (the items of the half-value knapsack problem
of the paper with weights `2 aᵢ` and values `aᵢ`), the instance has dimension `|a| + 1`,
`x̄ = 0`, `ℓ = A²`, the positive point `ḡ = (M, 2A·a₁, …)`, the negative point
`h̄ = (M, (2A - 1)·a₁, …)` with `M = 2A² + k`, and `(k - 1)/2` filler points on each side,
`(-j, 0, …, 0)` for `j = 1, …, k - 1`. The first coordinate is the extra coordinate of the paper's
reduction from `k = 1` to general `k`; both steps are done at once.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

/-- The positive point `ḡ`. -/
def gvec (k : ℕ) (a : List ℕ) : List ℚ :=
  ((2 * a.sum * a.sum + k : ℕ) : ℚ) :: a.map (fun ai => ((2 * a.sum * ai : ℕ) : ℚ))

/-- The negative point `h̄`. -/
def hvec (k : ℕ) (a : List ℕ) : List ℚ :=
  ((2 * a.sum * a.sum + k : ℕ) : ℚ) :: a.map (fun ai => ((2 * a.sum * ai - ai : ℕ) : ℚ))

/-- The filler point `(-j, 0, …, 0)`. -/
def filler (a : List ℕ) (j : ℕ) : List ℚ := (-(j : ℚ)) :: a.map (fun _ => (0 : ℚ))

/-- The data of the reduced instance. -/
def redData (k : ℕ) (a : List ℕ) : Data :=
  (gvec k a :: (List.range (k / 2)).map (fun j => filler a (j + 1)),
   hvec k a :: (List.range (k / 2)).map (fun j => filler a (j + k / 2 + 1)),
   (0 : ℚ) :: a.map (fun _ => (0 : ℚ)),
   ((a.sum * a.sum : ℕ) : ℚ))

/-- The instance with the given data. -/
def ofData (d : Data) : Problem.Instance := ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩

/-- The reduced instance. -/
def red (k : ℕ) (a : List ℕ) : Problem.Instance := ofData (redData k a)

theorem natRat_poly {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => ((f x : ℕ) : ℚ)) enc encRat := by
  have h := rat_intCast.comp' (intBin_natCast.comp' hf)
  simpa only [Int.cast_natCast] using h

theorem cons_poly {γ α : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool} {h : γ → α}
    {t : γ → List α} (hh : ComputableInPolyTime h enc encA)
    (ht : ComputableInPolyTime t enc (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) enc (encList encA) :=
  (cons encA).comp' (g := fun x => (h x, t x)) (hh.prod ht)

theorem filler_poly (j : ℕ) :
    ComputableInPolyTime (fun a : List ℕ => filler a j) (encList encNat) (encList encRat) := by
  unfold filler
  refine cons_poly (const _) ?_
  exact mapWithInput id' (const _)

theorem redData_poly (k : ℕ) :
    ComputableInPolyTime (redData k) (encList encNat) encData' := by
  have hA : ComputableInPolyTime (fun a : List ℕ => a.sum) (encList encNat) encNat := binary_sum
  have hM : ComputableInPolyTime (fun a : List ℕ => ((2 * a.sum * a.sum + k : ℕ) : ℚ))
      (encList encNat) encRat :=
    natRat_poly (binary_add' (binary_mul' (binary_mul' (const 2) hA) hA) (const k))
  have hg : ComputableInPolyTime (gvec k) (encList encNat) (encList encRat) := by
    unfold gvec
    refine cons_poly hM ?_
    refine mapWithInput id' (natRat_poly ?_)
    exact binary_mul' (binary_mul' (const 2) (hA.comp' (fst _ _))) (snd _ _)
  have hh : ComputableInPolyTime (hvec k) (encList encNat) (encList encRat) := by
    unfold hvec
    refine cons_poly hM ?_
    refine mapWithInput id' (natRat_poly ?_)
    exact binary_sub' (binary_mul' (binary_mul' (const 2) (hA.comp' (fst _ _))) (snd _ _))
      (snd _ _)
  unfold redData
  refine ComputableInPolyTime.prod ?_ (ComputableInPolyTime.prod ?_
    (ComputableInPolyTime.prod ?_ ?_))
  · exact cons_poly hg (mapConst _ fun j _ => filler_poly (j + 1))
  · exact cons_poly hh (mapConst _ fun j _ => filler_poly (j + k / 2 + 1))
  · exact cons_poly (const _) (mapWithInput id' (const _))
  · exact natRat_poly (binary_mul' hA hA)

theorem red_poly (k : ℕ) : ComputableInPolyTime (red k) (encList encNat) Spec.enc := by
  have h : ComputableInPolyTime ofData encData' Spec.enc :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  exact h.comp' (redData_poly k)

end Proof
