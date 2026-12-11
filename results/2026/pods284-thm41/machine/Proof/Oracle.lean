import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle

/-! Reading bits from the oracle, then post-processing them. -/

namespace Proof

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

open Classical in
theorem readBits_post {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (O : Set (List Bool)) {req : α → ℕ → List Bool} {cnt : α → ℕ} {post : α → List Bool → β}
    (hreq : ComputableInPolyTime (fun p : α × ℕ => req p.1 p.2) (encPair encA encUnary) encBits)
    (hcnt : ComputableInPolyTime cnt encA encUnary)
    (hpost : ComputableInPolyTime (fun p : α × List Bool => post p.1 p.2) (encPair encA encBits) encB) :
    ComputableInPolyTimeWithOracle O
      (fun a => post a (List.ofFn fun i : Fin (cnt a) => decide (req a i ∈ O))) encA encB := by
  have hread := isOraclePPTOn_readBitsProgram hreq hcnt
  refine ⟨fun a => post a <$> readBitsProgram req cnt a, ?_, fun a => ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hread.map_with hpost
  · rw [Cslib.OracleComp.interpret_map, interpret_readBitsProgram]
    rfl

end Proof
