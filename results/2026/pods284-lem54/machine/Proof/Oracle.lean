import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-time computations asking a fixed list of oracle questions
-/

namespace Proof

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

open Classical in

/-- **Non-adaptive oracle computations.** If `f a` is computed in polynomial time from `a` and
the answers of the oracle to the words `req (a, 0), …, req (a, cnt a - 1)`, then `f` is computable
in polynomial time relative to the oracle. -/
theorem oracle_of_bits {α : Type} {encA : α ↪ List Bool} (S : Set (List Bool)) (f : α → ℕ)
    (req : α × ℕ → List Bool)
    (hreq : ComputableInPolyTime req (encPair encA encUnary) encBits)
    (cnt : α → ℕ) (hcnt : ComputableInPolyTime cnt encA encUnary)
    (post : α × List Bool → ℕ) (hpost : ComputableInPolyTime post (encPair encA encBits) encNat)
    (hf : ∀ a, f a = post (a, List.ofFn fun i : Fin (cnt a) => decide (req (a, i) ∈ S))) :
    ComputableInPolyTimeWithOracle S f encA encNat := by
  classical
  have hread := isOraclePPTOn_readBitsProgram (req := fun a i => req (a, i)) hreq hcnt
  refine ⟨fun a => (fun bits => post (a, bits)) <$> readBitsProgram (fun a i => req (a, i)) cnt a,
    ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using
      hread.map_with (f := fun a bits => post (a, bits)) hpost
  · rw [OracleComp.interpret_map, interpret_readBitsProgram, hf a]
    rfl

end Proof
