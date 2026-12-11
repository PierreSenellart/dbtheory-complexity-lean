import Spec
import Proof.PolyTime

/-!
# Corollary 6.4, item 1: CRPQ and UCRPQ minimization are EXPSPACE-hard on path-width ≤ 1

Every problem in `EXPSPACE` is decided by a multi-tape machine within space `c₁ 2^(n^d) + c₂`.
Its runs on an input `x` are encoded as tilings of width `2^m` (`ProofMachine.tiles_iff`), with
`m = |x|^d + |x| + c₁ + c₂ + 8`; tilings are encoded as words with `m`-bit cell addresses, and
the absence of a tiling is the property that every word of a regular expression `K` has a factor
lying in all of the regular expressions `L₀, …, L_m` (`ProofTiling.cf_iff`). That property holds
iff the path-width-1 CRPQ `(0 —K→ 1) ∧ ⋀ⱼ (2 —Lⱼ + ♯→ 3)` is equivalent to a (U)CRPQ with at most
one atom per disjunct (`ProofCRPQ.isYes_theInstance_iff`). The instance is computed in polynomial
time (`ProofPolyTime.red_polytime`).
-/

open Turing ProofGlue ProofPolyTime

theorem main : MainStatement := by
  intro q α enc A hA
  obtain ⟨d, hd⟩ := Cslib.Complexity.mem_EXPSPACE_iff.1 hA
  obtain ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩ := hd
  haveI := Fintype.ofFinite State
  classical
  refine ⟨fun a => red tm d (c₁ + c₂ + 8) (enc a), red_polytime tm d _ enc, fun a => ?_⟩
  have h := red_correct tm d c₁ c₂ (enc a) _ (htm a) q
  show a ∈ A ↔ Problem.IsYes q _
  rw [h]
  simp [MultiTapeTM.indicator]
