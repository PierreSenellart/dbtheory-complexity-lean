import Spec
import Proof.Count

/-!
# Theorem 12 (first claim, `k` a parameter): `EXP⟨r, e^k_top⟩` is one-call `#P`-hard

Following the paper (proof of Theorem 12 from Lemma 14), we reduce counting the models of a
positive CNF formula to the count of `Problem.lean`. The source is the special case of the
monotone 2-CNF formulas given by graphs: the models of the formula with one clause `x ∨ y` per
edge are the vertex covers, and counting them is one-call `#P`-hard in the library
(`sharpAllVertexCovers_sharpP_oneCallComplete`).

The matrix is the one of Lemma 14 (`Proof.interp`): `k - 1` zero rows, one incidence row per
edge (as a clause), and a last zero row, the selected row `i = n`. For a weight vector
`u ∈ {0,1}^m`, i.e., a set `C` of vertices, the last row is among the first `k` of `r(M ∘ u)`
exactly when no clause row is zero, i.e., when `C` is a vertex cover (`Proof.inTop_iff_cover`).
Since `u = (1, …, 1)` covers every edge, the original ranking has the last row among the first
`k`, so the count `∑_u (1 + e^k_top(i, r(M ∘ u)))` is the number of vertex covers
(`Proof.count_B`), and the post-processing is the identity.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

theorem exists_min (A : Type) [LinearOrder A] [Finite A] [Nonempty A] :
    ∃ a : A, ∀ z, a ≤ z := by
  have := Fintype.ofFinite A
  exact ⟨Finset.univ.min' Finset.univ_nonempty, fun z => Finset.min'_le _ _ (Finset.mem_univ _)⟩

/-- The one-call (here: parsimonious) reduction from counting vertex covers. -/
noncomputable def reduction (q : Problem.Param) :
    SharpAllVertexCovers ≤ᶜ[≤] Spec.problem q where
  Tag := Tg ((q.k : ℕ) - 1)
  dim := 2
  toRelInterpretation := interp ((q.k : ℕ) - 1)
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a, ha⟩ := exists_min A
    exact ⟨.target, ![a, a], realize_minDomF.mpr ⟨rfl, ha⟩⟩
  post := .oracle
  correct := fun A _ _ _ _ => by
    change SharpAllVertexCovers A = Spec.count (B ((q.k : ℕ) - 1) A) q.ranking q.k
    have hk : (q.k : ℕ) = ((q.k : ℕ) - 1) + 1 := (Nat.sub_add_cancel q.k.pos).symm
    have h := count_B (n := (q.k : ℕ) - 1) (A := A) q.ranking
    rw [← hk] at h
    exact h.symm

end Proof

theorem main : MainStatement := by
  intro q
  refine CountingClass.OneCallHard.of_oneCall
    ((Proof.reduction q).restrict (Spec.wfSentence q) fun A _ _ _ _ => ?_)
    sharpAllVertexCovers_sharpP_oneCallComplete.oneCallHard
  exact (Spec.realize_wfSentence q _).mpr Proof.wf_B
