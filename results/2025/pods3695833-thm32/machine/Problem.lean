import Mathlib

/-!
# DiversityComputation[δ_W] for sets of 5-tuples under the Hamming distance (decision variant)

Input: a finite set `S` of tuples of arity 5 over the data values (modelled as natural
numbers) and a threshold `th`. Question: is the Weitzman diversity `δ_W(S)`, computed with
the Hamming distance between tuples, at least `th`?
-/

namespace Problem

/-- A tuple of arity 5 whose components are data values, modelled as natural numbers. -/
abbrev Tuple : Type := Fin 5 → ℕ

/-- The Hamming distance between two tuples: the number of positions where they differ. -/
def dist (s t : Tuple) : ℕ := hammingDist s t

/-- The distance of an element `a` to a set `T`: `d(a, T) = min_{b ∈ T} d(a, b)`.
It is only used for non-empty `T`; the value `0` for the empty set is a convention. -/
def distToSet (a : Tuple) (T : Finset Tuple) : ℕ :=
  if h : T.Nonempty then T.inf' h (dist a) else 0

/-- The Weitzman diversity function, defined recursively by
`δ_W(S) = max_{a ∈ S} (δ_W(S ∖ {a}) + d(a, S ∖ {a}))`, with base case `δ_W({a}) = 0`.
(The paper only defines `δ_W` on non-empty sets; the value `0` on the empty set is a
convention and is never used for a yes-instance.) -/
def weitzman (S : Finset Tuple) : ℕ :=
  if S.card ≤ 1 then 0
  else S.attach.sup fun a => weitzman (S.erase a.1) + distToSet a.1 (S.erase a.1)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem a.2

/-- An instance: a finite set `S` of 5-tuples and a threshold `th`. -/
structure Instance : Type where
  /-- The finite set of tuples whose diversity is computed. -/
  S : Finset Tuple
  /-- The threshold. -/
  th : ℕ

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: the total binary length of all components of all tuples of `S`,
plus the binary length of the threshold. -/
def size (I : Instance) : ℕ :=
  (I.S.sum fun t => ∑ i : Fin 5, bitLength (t i)) + bitLength I.th

/-- Yes-instances: `S` is non-empty (the paper only considers non-empty finite sets) and
`δ_W(S) ≥ th` for the Hamming distance. -/
def IsYes (I : Instance) : Prop :=
  I.S.Nonempty ∧ I.th ≤ weitzman I.S

end Problem
