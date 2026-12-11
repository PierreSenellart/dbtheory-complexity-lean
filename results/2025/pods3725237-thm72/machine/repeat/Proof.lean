import Proof.Glue
import Proof.PolyComp
import Proof.CompEquiv4

/-!
# Theorem 7.2 (lower bounds): variable minimization is `EXPSPACE`-hard

Following the paper (Theorem E.7, via Proposition 6.1 / Figueira's Lemma 8):

* **Part B** (`PartB.accepts_iff`): a machine deciding the complement of the given problem
  within space `c₁ * 2 ^ (n ^ d) + c₂` accepts its input `x` exactly when some word of the
  automaton `K` has no factor lying in all the automata `G j ∪ F` (`j < N`), which encode the
  errors of a run with `2 ^ N` cells written with `N`-bit counters.
* **Part A** (`PartA.isYes_inst_iff`): for such `K` and `Ls`, the query
  `x —K→ y ∧ x —{A}→ x ∧ y —{B}→ y ∧ ⋀_{L ∈ Ls} x' —L→ y'` is equivalent to a CRPQ (resp. a
  UCRPQ) with at most `2` variables exactly when every word of `K` has a factor in all the
  `L ∈ Ls` (the containment `γ₁ ⊆ γ₂` of the paper).
* The reduction is computed in polynomial time (`PartB.reduceC_polyTime`), through automata
  with the same languages as the specified ones (`PartB.isYes_reduceC_iff`).
-/

open Turing Turing.MultiTapeTM PartB Cslib.Complexity

theorem main : MainStatement := by
  intro q α enc A hA
  have hAc := compl_mem_EXPSPACE hA
  obtain ⟨d, hd⟩ := mem_EXPSPACE_iff.mp hAc
  obtain ⟨c₁, c₂, t, k, Q, hfin, M, hM⟩ := hd
  have := Fintype.ofFinite Q
  classical
  refine ⟨fun a => reduceC M (enc a) ((enc a).length ^ d + (c₁ + c₂ + 2)), ?_, fun a => ?_⟩
  · have h1 := reduceC_polyTime M d (c₁ + c₂ + 2)
    have h2 : ComputableInPolyTime (fun a => enc a) enc encBits := by fun_prop
    exact h1.comp h2
  · obtain ⟨hc, -, hsp⟩ := hM a
    have hN : 0 < (enc a).length ^ d + (c₁ + c₂ + 2) := by omega
    have hZ : c₁ * 2 ^ ((enc a).length ^ d) + c₂ + 1 ≤ Z ((enc a).length ^ d + (c₁ + c₂ + 2)) := by
      have := Glue.space_le_Z c₁ c₂ ((enc a).length ^ d)
      unfold Z
      rwa [show (enc a).length ^ d + (c₁ + c₂ + 2) = (enc a).length ^ d + c₁ + c₂ + 2 by omega]
    have hacc := accepts_iff M (enc a) hN hsp hZ
    rw [Glue.accepts_iff_of_computes M (enc a) hc] at hacc
    show a ∈ A ↔ Problem.IsYes q (reduceC M (enc a) _)
    rw [isYes_reduceC_iff M (enc a) hN q]
    have hind : indicator Aᶜ a = true ↔ a ∉ A := by
      unfold indicator; split_ifs with h <;> simp_all
    rw [hind] at hacc
    tauto
