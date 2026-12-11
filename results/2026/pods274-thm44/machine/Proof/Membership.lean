import Proof.NPComplete
import Proof.NPSound
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! # Membership in NP (Proposition 4.3) -/

open Problem Turing.MultiTapeTM Cslib.Complexity

namespace Proof

/-- The decoder of witnesses. -/
def witDecoder : Decoder encWit :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.pair (Decoder.list (Decoder.list Decoder.nat)) (Decoder.list (Decoder.list Decoder.nat)))

/-- The polynomial bounding the witness length. -/
noncomputable def witPoly (K m : ℕ) : Polynomial ℕ :=
  4 * Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1) +
    Polynomial.X ^ m * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1) + 2

theorem eval_witPoly (K m L : ℕ) : (witPoly K m).eval L = witBound K m L := by
  simp [witPoly, witBound]

theorem mem_NP (q : Param) : {i | IsYes q i} ∈ NP Spec.enc := by
  refine mem_NP_of_check witDecoder (p := witPoly (VL q.1).length q.1.atoms.length)
    (check := fun p : Instance × Wit => checkRaw q.1 (rawView p.1, p.2)) ?_ ?_ ?_
  · exact (computableInPolyTime_checkRaw q.1).comp'
      (g := fun p : Instance × Wit => (rawView p.1, p.2))
      (ComputableInPolyTime.of_eq fun _ => rfl)
  · intro I x h
    exact sound q I x h
  · intro I hI
    obtain ⟨x, hx, hlen⟩ := complete q I hI
    exact ⟨x, hx, by rw [eval_witPoly]; exact hlen⟩

end Proof
