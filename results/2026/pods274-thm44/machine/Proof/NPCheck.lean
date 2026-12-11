import Proof.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-!
# The NP verifier and its running time

The witness of a yes-instance `(D, Dr, θ, τ)` consists of
* for every fact of `D` (in the order of the encoding), the values of its tuple, listed along the
  sorted variables of its atom; idem for `Dr`. Re-encoding these facts and comparing them with the
  encoded facts checks that `D` and `Dr` are databases for `Q`;
* a list of distinct assignments (values along the sorted variables of `Q`), at least `τ` many,
  whose facts all lie in `D ∪ Dr`, and adding at most `θ` facts to `D`.
The repair is then `D` plus the facts of `Dr` used by the assignments.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

variable (Q : Problem.Query)

/-- The atoms, with their sorted variable lists. -/
def atomPairs : List (ℕ × List ℕ) :=
  (List.finRange Q.atoms.length).map (fun j => (j.val, Xs Q j))

/-- The sorted variables of `Q`. -/
def VL : List ℕ := Q.vars.sort (· ≤ ·)

/-- The pairs of a tuple over `X` whose values are listed in `vals`. -/
def tupOf (X vals : List ℕ) : List (ℕ × ℕ) := X.map (fun v => (v, vals.getD (X.idxOf v) 0))

/-- The word `f` encodes the fact of some atom with the values `vals`. -/
def wfWord (f : List Bool) (vals : List ℕ) : Bool :=
  (atomPairs Q).any (fun jX => decide (factWord jX.1 (tupOf jX.2 vals) = f))

/-- The encoded facts used by the assignment whose values are listed in `w`. -/
def needed (w : List ℕ) : List (List Bool) :=
  (atomPairs Q).map (fun jX => factWord jX.1 (jX.2.map (fun v => (v, w.getD ((VL Q).idxOf v) 0))))

/-- The raw view of an instance: the sorted encoded facts of `D` and `Dr`, `θ`, `τ`. -/
abbrev Raw : Type := List (List Bool) × List (List Bool) × ℕ × ℕ

/-- Witnesses. -/
abbrev Wit : Type := List (List ℕ) × List (List ℕ) × List (List ℕ)

abbrev encRaw : Raw ↪ List Bool :=
  encPair (encList encBits) (encPair (encList encBits) (encPair encNat encNat))

abbrev encLL : List (List ℕ) ↪ List Bool := encList (encList encNat)

abbrev encWit : Wit ↪ List Bool := encPair encLL (encPair encLL encLL)

/-- The part of the check concerning the facts of `D` and `Dr`. -/
def checkDB (x : Raw × Wit) : Bool :=
  decide (x.2.1.length = x.1.1.length) && (x.1.1.zip x.2.1).all (fun p => wfWord Q p.1 p.2) &&
  (decide (x.2.2.1.length = x.1.2.1.length) &&
    (x.1.2.1.zip x.2.2.1).all (fun p => wfWord Q p.1 p.2))

/-- The part of the check concerning the assignments. -/
def checkAsg (x : Raw × Wit) : Bool :=
  decide x.2.2.2.Nodup && x.2.2.2.all (fun w => decide (w.length = (VL Q).length)) &&
  (x.2.2.2.all (fun w => (needed Q w).all (fun f => decide (f ∈ x.1.1) || decide (f ∈ x.1.2.1))) &&
  (decide ((sortDedupBits ((x.2.2.2.flatMap (needed Q)).filter
      (fun f => !decide (f ∈ x.1.1)))).length ≤ x.1.2.2.1) &&
    decide (x.1.2.2.2 ≤ x.2.2.2.length)))

def checkRaw (x : Raw × Wit) : Bool := checkDB Q x && checkAsg Q x

/-! ### Polynomial time -/

theorem computableInPolyTime_tupOf (X : List ℕ) :
    ComputableInPolyTime (fun vals : List ℕ => tupOf X vals) (encList encNat)
      (encList (encPair encNat encNat)) := by
  unfold tupOf
  refine mapConst X (f := fun (vals : List ℕ) v => (v, vals.getD (X.idxOf v) 0)) fun v _ => ?_
  exact prod (const v) (listGetDWithInput id' (const _) 0)

theorem computableInPolyTime_wfWord :
    ComputableInPolyTime (fun p : List Bool × List ℕ => wfWord Q p.1 p.2)
      (encPair encBits (encList encNat)) encBool := by
  unfold wfWord
  refine anyConst (atomPairs Q) fun jX _ => ?_
  refine decide_eq' ?_ (fst _ _)
  exact computableInPolyTime_factWord.comp' (f := fun p : ℕ × List (ℕ × ℕ) => factWord p.1 p.2)
    (g := fun p : List Bool × List ℕ => (jX.1, tupOf jX.2 p.2))
    (prod (const _) ((computableInPolyTime_tupOf jX.2).comp (snd _ _)))

theorem computableInPolyTime_needed :
    ComputableInPolyTime (needed Q) (encList encNat) (encList encBits) := by
  unfold needed
  refine mapConst (atomPairs Q) fun jX _ => ?_
  have h : ComputableInPolyTime
      (fun w : List ℕ => jX.2.map (fun v => (v, w.getD ((VL Q).idxOf v) 0)))
      (encList encNat) (encList (encPair encNat encNat)) :=
    mapConst jX.2 (f := fun (w : List ℕ) v => (v, w.getD ((VL Q).idxOf v) 0)) fun v _ =>
      prod (const v) (listGetDWithInput id' (const _) 0)
  exact computableInPolyTime_factWord.comp' (f := fun p : ℕ × List (ℕ × ℕ) => factWord p.1 p.2)
    (g := fun w : List ℕ => (jX.1, jX.2.map (fun v => (v, w.getD ((VL Q).idxOf v) 0))))
    (prod (const _) h)

end Proof
