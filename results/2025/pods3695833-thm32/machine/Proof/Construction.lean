import Spec
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from 3SAT-3 to DiversityComputation[δ_W] on 5-tuples

The paper reduces Independent Set on graphs of maximum degree `3` to DiversityComputation[δ_W],
turning the graph into a set of 5-tuples whose Hamming distances are `4` on edges and `5`
otherwise (Appendix A.2). The library has no degree-bounded Independent Set, so we start from
3SAT-3 (`Cslib.Complexity.ThreeSATThree`: clauses of width at most `3`, at most `3` occurrences
per variable) and use Karp's graph (`Cslib.Complexity.SAT.toIndependentSet`): one vertex per
literal occurrence, adjacent when in the same clause or complementary. After removing tautological
clauses, this graph is realised by 5-tuples in the paper's manner, one tuple per occurrence `o`
of clause `i`, position `j`, literal `(x, s)`, with `r` the number of earlier occurrences of `x`
(`r < 3`):

* component 0: `4 (4 i + j + 1)`, a value proper to the occurrence;
* component 1: `4 i + 1`, shared by the occurrences of a clause (the clause clique);
* components `2 + p` for `p < 3`: the occurrences of `x` with ranks other than `p` share the value
  `4 ⟨x, p, flag⟩ + 2` exactly when they are complementary (the flag combines the sign with which
  of the two ranks the occurrence has); the occurrence of rank `p` has a proper value there.

Two distinct occurrences thus agree on one component when they conflict and on none otherwise.
An additional all-zero tuple, at distance `5` from all others, makes the set non-empty and handles
formulas without clauses.
-/

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A clause containing a literal and its complement. -/
def isTaut (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => decide (l.1 = l'.1 ∧ l.2 ≠ l'.2)

/-- Remove the tautological clauses. -/
def removeTaut (φ : CNF ℕ) : CNF ℕ := φ.filter fun c => !isTaut c

/-- Occurrence `o'` comes before `o` in a formula. -/
def before (o' o : Occurrence ℕ) : Bool :=
  decide (o'.clause < o.clause) || (decide (o'.clause = o.clause) && decide (o'.pos < o.pos))

/-- The number of occurrences of the variable of `o` before `o`. -/
def rank (ψ : CNF ℕ) (o : Occurrence ℕ) : ℕ :=
  ((occurrences ψ).filter fun o' => decide (o'.lit.1 = o.lit.1) && before o' o).length

/-- Component `2 + p` of the tuple of an occurrence of clause `i`, position `j`, literal `(x, s)`
and rank `r`. -/
def slot (p r i j x : ℕ) (s : Bool) : ℕ :=
  if r = p then 4 * (4 * i + j) + 3
  else 4 * Nat.pair x (Nat.pair p (xor s (decide (r = (p + 1) % 3))).toNat) + 2

/-- The tuple of an occurrence, from its data. -/
def tupN (i j x : ℕ) (s : Bool) (r : ℕ) : Problem.Tuple :=
  ![4 * (4 * i + j + 1), 4 * i + 1, slot 0 r i j x s, slot 1 r i j x s, slot 2 r i j x s]

/-- The tuple of an occurrence with a given rank. -/
def tup (o : Occurrence ℕ) (r : ℕ) : Problem.Tuple := tupN o.clause o.pos o.lit.1 o.lit.2 r

/-- The extra tuple, at distance `5` from all others. -/
def dummy : Problem.Tuple := ![0, 0, 0, 0, 0]

/-- The tuple of an occurrence, as a list. -/
def row (o : Occurrence ℕ) (r : ℕ) : List ℕ :=
  [4 * (4 * o.clause + o.pos + 1), 4 * o.clause + 1,
    slot 0 r o.clause o.pos o.lit.1 o.lit.2, slot 1 r o.clause o.pos o.lit.1 o.lit.2,
    slot 2 r o.clause o.pos o.lit.1 o.lit.2]

/-- The tuples, as lists, in increasing lexicographic order (for 3SAT-3 formulas). -/
def tupList (ψ : CNF ℕ) : List (List ℕ) :=
  [0, 0, 0, 0, 0] :: (occurrences ψ).map fun o => row o (rank ψ o)

/-- The set of tuples. -/
def tupSet (ψ : CNF ℕ) : Finset Problem.Tuple :=
  (dummy :: (occurrences ψ).map fun o => tup o (rank ψ o)).toFinset

/-- The threshold `4 n + m`, for `n` occurrences and `m` clauses: with the extra tuple, this is
the paper's `4 (N - K) + 5 (K - 1)` for `N = n + 1` tuples and target `K = m + 1`. -/
def thresh (ψ : CNF ℕ) : ℕ := 4 * (occurrences ψ).length + ψ.length

/-- The reduction. -/
def reduce (φ : CNF ℕ) : Problem.Instance :=
  if ThreeSATThree.syntaxCheck φ then ⟨tupSet (removeTaut φ), thresh (removeTaut φ)⟩
  else ⟨∅, 0⟩

/-- The reduction, as the raw data of its encoding. -/
def reduceRaw (φ : CNF ℕ) : List (List ℕ) × ℕ :=
  if ThreeSATThree.syntaxCheck φ then (tupList (removeTaut φ), thresh (removeTaut φ))
  else ([], 0)

/-! ### Polynomial time -/

@[fun_prop] theorem slot_polyTime (p : ℕ) :
    ComputableInPolyTime (fun q : Occurrence ℕ × ℕ => slot p q.2 q.1.clause q.1.pos q.1.lit.1 q.1.lit.2)
      (encPair (encOccurrence encNat) encUnary) encNat := by
  unfold slot
  fun_prop

@[fun_prop] theorem e0_polyTime :
    ComputableInPolyTime (fun q : Occurrence ℕ × ℕ => 4 * (4 * q.1.clause + q.1.pos + 1))
      (encPair (encOccurrence encNat) encUnary) encNat := by
  fun_prop

@[fun_prop] theorem e1_polyTime :
    ComputableInPolyTime (fun q : Occurrence ℕ × ℕ => 4 * q.1.clause + 1)
      (encPair (encOccurrence encNat) encUnary) encNat := by
  fun_prop

@[fun_prop] theorem row_polyTime :
    ComputableInPolyTime (fun p : Occurrence ℕ × ℕ => row p.1 p.2)
      (encPair (encOccurrence encNat) encUnary) (encList encNat) := by
  unfold row
  fun_prop

@[fun_prop] theorem rank_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × Occurrence ℕ => rank p.1 p.2)
      (encPair encCNF (encOccurrence encNat)) encUnary := by
  fun_prop [rank, before]

@[fun_prop] theorem removeTaut_polyTime : ComputableInPolyTime removeTaut encCNF encCNF := by
  fun_prop [removeTaut, isTaut]

@[fun_prop] theorem thresh_polyTime : ComputableInPolyTime thresh encCNF encNat := by
  unfold thresh
  fun_prop

@[fun_prop] theorem tupList_polyTime :
    ComputableInPolyTime tupList encCNF (encList (encList encNat)) := by
  unfold tupList
  fun_prop

theorem reduceRaw_polyTime : ComputableInPolyTime reduceRaw encCNF Spec.encRaw := by
  unfold reduceRaw Spec.encRaw
  fun_prop

/-- Computability depends only on the encoded outputs. -/
theorem ComputableInPolyTime.of_enc_eq {α β γ : Type} {f : α → β} {g : α → γ}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (h : ComputableInPolyTime f encIn encB) (he : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encC := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by rw [he a]; exact htm a⟩

end Proof
