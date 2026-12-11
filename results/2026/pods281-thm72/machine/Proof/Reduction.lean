import Spec
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

open Turing.MultiTapeTM Cslib.Complexity Spec

/-! # The reduction map from `DirHamPathAny` and its polynomial-time certificate

`red th G` is the instance `(D, Q, ∅, th k)` with `D = mkDb G`, `Q = mkQuery k`, where
`k + 1` is the number of distinct declared vertices of `G` (or `k = 0` if there are none). -/

namespace Proof

def mkDb (G : Graph) : List Problem.Fact :=
  G.edges.map (fun e => ⟨0, [e.1, e.2]⟩) ++ G.distinctVertices.map (fun v => ⟨1, [v]⟩)

def mkQuery (k : ℕ) : Problem.CQ :=
  ⟨List.range (k + 1), (List.range k).map (fun i => ⟨0, [i, i + 1]⟩) ++
    (List.range (k + 1)).map (fun i => ⟨1, [i]⟩)⟩

def red (th : ℕ → ℕ) (G : Graph) : Problem.Instance :=
  ⟨mkDb G, mkQuery (G.distinctVertices.length - 1), [],
    ((th (G.distinctVertices.length - 1) : ℤ) : ℚ)⟩

theorem range_bin : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encNat) := by
  simpa only [Function.comp_def, List.map_id_fun', id_eq] using
        ComputableInPolyTime.unary_to_binary.map.comp ComputableInPolyTime.range

theorem mkDb_polyTime : ComputableInPolyTime mkDb encGraph (encList encFact) := by
  unfold mkDb
  have := Graph.computableInPolyTime_distinctVertices
  fun_prop

theorem mkQuery_polyTime : ComputableInPolyTime mkQuery encUnary encCQ := by
  unfold mkQuery
  have := range_bin
  fun_prop

theorem red_polyTime (th : ℕ → ℕ) (hth : ComputableInPolyTime th encUnary encUnary) :
    ComputableInPolyTime (red th) encGraph enc := by
  unfold red enc
  have hL := Graph.computableInPolyTime_distinctVertices
  have hk : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length - 1)
      encGraph encUnary := by fun_prop
  refine encInstance_mk_polyTime mkDb_polyTime (mkQuery_polyTime.comp hk)
    (ComputableInPolyTime.const _) ?_
  exact ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.unary_to_binary.comp (hth.comp hk)))

example : ComputableInPolyTime (fun k : ℕ => 2 * k + 1) encUnary encUnary := by fun_prop
example : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary := by fun_prop

end Proof
