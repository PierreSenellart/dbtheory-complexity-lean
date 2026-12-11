import Proof.Deriv

/-!
# Characterization of whyminimal-provenance by derivability (Lemma 4.3, for every class PT)
-/

namespace WM
open Problem

variable {prog : Program} {D : Database}

theorem mem_of_good {pt : Case} {T : LabeledTree} (h1 : T.NonRecursive) (h2 : T.Unambiguous) :
    pt.Mem T := by
  cases pt
  · trivial
  · exact h1
  · exact h2

/-- **Lemma 4.3** (with Proposition 4.1): `D' ∈ whymin_PT` iff `R(t̄)` is derivable from `D'` but
from no `D' \ {α}`. -/
theorem inWhyMin_iff (hwf : prog.WellFormed) (pt : Case) (R : Pred) (t : List Const)
    (D' : Finset Fact) :
    InWhyMin pt prog R D t D' ↔ Deriv prog D (D' : Set Fact) ⟨R, t⟩ ∧
      ∀ a ∈ D', ¬ Deriv prog D ((D' : Set Fact) \ {a}) ⟨R, t⟩ := by
  constructor
  · rintro ⟨T, hT, -, hmin, hsupp⟩
    refine ⟨hsupp ▸ deriv_of_isProofTree hT, fun a ha hd => ?_⟩
    obtain ⟨T', hT', hnr, hun, hsub⟩ := exists_good_tree hwf hd
    refine hmin ⟨T', hT', mem_of_good hnr hun, ?_⟩
    rw [hsupp]
    refine ⟨hsub.trans Set.diff_subset, fun h => ?_⟩
    have := hsub (h (Finset.mem_coe.mpr ha))
    simp at this
  · rintro ⟨hd, hmin⟩
    obtain ⟨T, hT, hnr, hun, hsub⟩ := exists_good_tree hwf hd
    have key : ∀ T' : LabeledTree, T'.IsProofTree prog D ⟨R, t⟩ → T'.support ⊆ D' →
        T'.support = D' := by
      intro T' hT' hs
      refine Set.Subset.antisymm hs fun a ha => ?_
      by_contra hna
      refine hmin a ha ((deriv_of_isProofTree hT').mono fun x hx => ?_)
      refine ⟨hs hx, fun e => hna ?_⟩
      rw [Set.mem_singleton_iff.mp e] at hx; exact hx
    refine ⟨T, hT, mem_of_good hnr hun, ?_, key T hT hsub⟩
    rintro ⟨T', hT', -, hlt⟩
    rw [key T hT hsub] at hlt
    exact hlt.2 (key T' hT' hlt.1).symm.subset
