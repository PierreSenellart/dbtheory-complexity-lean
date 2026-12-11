import Problem
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# The universe, the ultrametric and the diversity function

Every natural number `n` is read as a pair `(blk n, ix n) = Nat.unpair n`. The elements with
block `x` and index `ix < 5 * NN x` form the block `x`: `NN x` clusters of five points each
(cluster `ix / 5`, point `ix % 5`). Points `0, 1` of a cluster are the "a" points, points
`2, 3, 4` the "c" points. All other numbers are isolated.

Distances (all relative to the block `x`, with `Qd x` as common denominator):
* different blocks or isolated points: `1`;
* same block, different clusters: `Mn x / Qd x = 1/2 + 1/(x+3)`;
* same cluster `i`: `(base x + 2 * (3 i + kind)) / Qd x`, in the band
  `(1/2 - 1/(x+3), 1/2 - 1/(x+4))`.
-/

open Cslib.Complexity Cslib.Logic.PL

namespace Thm57

/-- The block of an element. -/
def blk (n : ℕ) : ℕ := n.unpair.1
/-- The index of an element in its block. -/
def ix (n : ℕ) : ℕ := n.unpair.2
/-- The number of clusters of block `x`. -/
def NN (x : ℕ) : ℕ := Nat.size x + 2
/-- The cluster of an element. -/
def cl (n : ℕ) : ℕ := ix n / 5
/-- The position of an element in its cluster. -/
def pt (n : ℕ) : ℕ := ix n % 5

/-- An element of a block (not isolated). -/
def valid (n : ℕ) : Prop := ix n < 5 * NN (blk n)

instance : DecidablePred valid := fun _ => inferInstanceAs (Decidable (_ < _))

/-- Two elements of the same block. -/
def same (a b : ℕ) : Prop := valid a ∧ valid b ∧ blk a = blk b

instance : DecidableRel same := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The type of a pair inside a cluster: `1` for the two a's, `2` for two c's, `3` mixed. -/
def kind (j j' : ℕ) : ℕ := if j < 2 ∧ j' < 2 then 1 else if 2 ≤ j ∧ 2 ≤ j' then 2 else 3

def Qd (x : ℕ) : ℕ := 2 * (x + 3) * (x + 4) * (3 * NN x + 1)
def Mn (x : ℕ) : ℕ := (x + 5) * (x + 4) * (3 * NN x + 1)
def base (x : ℕ) : ℕ := (x + 1) * (x + 4) * (3 * NN x + 1)

/-- Numerator of the distance inside a block. -/
def Unum (a b : ℕ) : ℕ :=
  if a = b then 0 else if cl a = cl b then base (blk a) + 2 * (3 * cl a + kind (pt a) (pt b))
  else Mn (blk a)

/-- The ultrametric. -/
def u (a b : ℕ) : ℚ≥0 :=
  if a = b then 0 else if same a b then (Unum a b : ℚ≥0) / (Qd (blk a) : ℚ≥0) else 1

/-- Twice the target sum of numerators of distances, over ordered pairs. -/
def sig2 (x : ℕ) : ℕ :=
  16 * Mn x * NN x * (NN x - 1) + 12 * NN x * base x + 36 * NN x ^ 2 + 24 * NN x

/-- The sum of numerators over ordered pairs of a set. -/
def SigN (S : Finset ℕ) : ℕ := ∑ a ∈ S, ∑ b ∈ S, Unum a b

/-- The formula of a block. -/
def decKey (x : ℕ) : CNF ℕ := cnfDecoder.decode (Nat.bits x).dropLast

/-- The certificate read off a set: bit `i` is false iff both a's of cluster `i` are present. -/
def wbits (x : ℕ) (S : Finset ℕ) : List Bool :=
  (List.range (NN x)).map fun i =>
    !(decide (Nat.pair x (5 * i) ∈ S) && decide (Nat.pair x (5 * i + 1) ∈ S))

/-- The verification predicate. -/
def Pv (x : ℕ) (S : Finset ℕ) : Prop := SAT.verifier (decKey x, wbits x S) = true

/-- The sets with diversity `|S|` (for `|S| ≥ 3`). -/
def good (S : Finset ℕ) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, u a b = 1) ∨
    ∃ x, (∀ a ∈ S, valid a ∧ blk a = x) ∧ S.card = 4 * NN x ∧
      (sig2 x < SigN S ∨ (SigN S = sig2 x ∧ Pv x S))

open Classical in
/-- The diversity function. -/
noncomputable def δ (S : Finset ℕ) : ℚ≥0 :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then
    u ((S.sort (· ≤ ·)).headD 0) ((S.sort (· ≤ ·)).tail.headD 0)
  else ((S.card - 1 : ℕ) : ℚ≥0) + if good S then 1 else 0

end Thm57
