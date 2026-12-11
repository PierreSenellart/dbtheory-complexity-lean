import Spec
import Proof.PolyTime

/-!
# Corollary 6.4 (3): CRPQ and UCRPQ minimization over simple regular expressions is `Π^p_2`-hard

Every `Π₂` problem reduces, through the tableau reduction of the library, to `∀∃`-quantified
Boolean formulas (`Cslib.Complexity.QuantifiedSAT.exists_tableauReduction`, applied to the
complement). Such a formula is mapped (`Proof.reduce`) to a Boolean CRPQ over simple regular
expressions `γ = δ₁ ∧ δ₂` and the bound `k = ‖δ₁‖`, where `δ₁` encodes the universal choices and
`δ₂` the existential part (the stack evaluation of the matrix). Then (`Proof.isYes_iff`) `γ` is
equivalent to a (U)CRPQ with at most `k` atoms iff `δ₁ ⊆ δ₂`, iff the formula is true
(`Proof.reduce_correct`); the reduction is computable in polynomial time (`Proof.reduce_pt`).
-/

open Problem Cslib.Complexity Proof

theorem main : MainStatement := by
  intro q α enc A hA
  obtain ⟨f, hf, hspec⟩ := QuantifiedSAT.exists_tableauReduction (by norm_num : 1 ≤ 2)
    (compl_mem_SigmaP_of_mem_PiP hA)
  refine ⟨fun a => reduce (f a), Turing.MultiTapeTM.ComputableInPolyTime.comp reduce_pt hf,
    fun a => ?_⟩
  have h := hspec a
  show a ∈ A ↔ IsYes q (reduce (f a))
  rw [reduce_correct _ h.1 q, ← h.2.2]
  simp
