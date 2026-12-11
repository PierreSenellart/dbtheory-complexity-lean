import Proof.Basic

/-!
# Hardness gadgets

A (completed) gadget for a language `Lg` over an alphabet `Σ`: a database `D` with two
endpoint facts `F_in = sIn -a-> tIn` and `F_out = sOut -a-> tOut`, such that

* `sIn`, `sOut` occur only as tails of their endpoint facts, and `tIn`, `tOut` are heads of
  their endpoint facts only (the pre-gadget conditions of the paper);
* lower bound: `c + 1` pairwise disjoint sets of facts each containing an `Lg`-walk, and `c`
  pairwise disjoint ones avoiding both endpoint facts;
* upper bound: removing `F_in` together with a set `Sin` of at most `c` other facts leaves no
  `Lg`-walk, and likewise for `F_out` with a set `Sout`.

This is the paper's notion (Definition 4.9) in the form used by the reduction from vertex
cover: the condensed hypergraph of matches being an odd path of length `2c+1` gives both
properties.
-/

namespace Res

open Problem

/-- A hardness gadget for the language `Lg` over the alphabet `Sg`. -/
structure Gadget (Sg : Finset ℕ) (Lg : Finset (List ℕ)) where
  D : Finset Fact
  a : ℕ
  sIn : ℕ
  tIn : ℕ
  sOut : ℕ
  tOut : ℕ
  c : ℕ
  sIn_ne_tIn : sIn ≠ tIn
  sIn_ne_sOut : sIn ≠ sOut
  sIn_ne_tOut : sIn ≠ tOut
  tIn_ne_sOut : tIn ≠ sOut
  tIn_ne_tOut : tIn ≠ tOut
  sOut_ne_tOut : sOut ≠ tOut
  fin_mem : (sIn, a, tIn) ∈ D
  fout_mem : (sOut, a, tOut) ∈ D
  tail_sIn : ∀ f ∈ D, f.1 = sIn → f = (sIn, a, tIn)
  tail_sOut : ∀ f ∈ D, f.1 = sOut → f = (sOut, a, tOut)
  head_sIn : ∀ f ∈ D, f.2.2 ≠ sIn
  head_sOut : ∀ f ∈ D, f.2.2 ≠ sOut
  head_tIn : ∀ f ∈ D, f.2.2 = tIn → f = (sIn, a, tIn)
  head_tOut : ∀ f ∈ D, f.2.2 = tOut → f = (sOut, a, tOut)
  label_mem : ∀ f ∈ D, f.2.1 ∈ Sg
  packA : Fin (c + 1) → Finset Fact
  packA_sub : ∀ i, packA i ⊆ D
  packA_walk : ∀ i, ∃ v, ∃ w ∈ Lg, WalkFrom (packA i) v w
  packA_disj : ∀ i j, i ≠ j → Disjoint (packA i) (packA j)
  packB : Fin c → Finset Fact
  packB_sub : ∀ i, packB i ⊆ D
  packB_walk : ∀ i, ∃ v, ∃ w ∈ Lg, WalkFrom (packB i) v w
  packB_disj : ∀ i j, i ≠ j → Disjoint (packB i) (packB j)
  packB_fin : ∀ i, (sIn, a, tIn) ∉ packB i
  packB_fout : ∀ i, (sOut, a, tOut) ∉ packB i
  Sin : Finset Fact
  Sout : Finset Fact
  Sin_sub : Sin ⊆ D
  Sout_sub : Sout ⊆ D
  Sin_card : Sin.card ≤ c
  Sout_card : Sout.card ≤ c
  Sin_fin : (sIn, a, tIn) ∉ Sin
  Sin_fout : (sOut, a, tOut) ∉ Sin
  Sout_fin : (sIn, a, tIn) ∉ Sout
  Sout_fout : (sOut, a, tOut) ∉ Sout
  safeIn : ¬ Satisfies (D \ insert (sIn, a, tIn) Sin) Lg
  safeOut : ¬ Satisfies (D \ insert (sOut, a, tOut) Sout) Lg

end Res
