import Spec
import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace ProofW

/-- The table entry for the pair of vertices `(u, v)`. -/
def entryOf (G : Graph) (u v : ℕ) : ℕ × ℕ :=
  (if G.adjBool u v then 1 else if u = v then 0 else 2, 1)

/-- The reduction from independent set. -/
def toInst (x : IndependentSetInstance) : Problem.Instance :=
  if x.graph.distinctVertices.length = 0 then ⟨[[(0, 1)]], (x.m : ℤ), 1⟩
  else
    ⟨x.graph.distinctVertices.map fun u => x.graph.distinctVertices.map fun v =>
        entryOf x.graph u v,
      ((x.graph.distinctVertices.length + x.m - 2 : ℕ) : ℤ), 1⟩

theorem computableInPolyTime_toInst :
    ComputableInPolyTime toInst encIndependentSetInstance Spec.enc := by
  have hG : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance
      encGraph := by fun_prop
  have hm : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance
      encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := (length_list _).comp hV
  have hent : ComputableInPolyTime
      (fun p : (IndependentSetInstance × ℕ) × ℕ => entryOf p.1.1.graph p.1.2 p.2)
      (encPair (encPair encIndependentSetInstance encNat) encNat) (encPair encNat encNat) := by
    have hg : ComputableInPolyTime (fun p : (IndependentSetInstance × ℕ) × ℕ => p.1.1.graph)
        (encPair (encPair encIndependentSetInstance encNat) encNat) encGraph :=
      hG.comp ((fst _ _).comp (fst _ _))
    have hu : ComputableInPolyTime (fun p : (IndependentSetInstance × ℕ) × ℕ => p.1.2)
        (encPair (encPair encIndependentSetInstance encNat) encNat) encNat :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun p : (IndependentSetInstance × ℕ) × ℕ => p.2)
        (encPair (encPair encIndependentSetInstance encNat) encNat) encNat := snd _ _
    have h1 : ComputableInPolyTime
        (fun p : (IndependentSetInstance × ℕ) × ℕ =>
          if p.1.1.graph.adjBool p.1.2 p.2 then 1 else if p.1.2 = p.2 then 0 else 2)
        (encPair (encPair encIndependentSetInstance encNat) encNat) encNat :=
      ite (Graph.computableInPolyTime_adjBool_comp hg hu hv) (const 1)
        (ite_decide (decide_eq' hu hv) (const 0) (const 2))
    exact h1.prod (const 1)
  have hrow : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ =>
        p.1.graph.distinctVertices.map fun v => entryOf p.1.graph p.2 v)
      (encPair encIndependentSetInstance encNat) (encList (encPair encNat encNat)) :=
    mapWithInput (hV.comp (fst _ _)) hent
  have htab := mapWithInput (f := fun (x : IndependentSetInstance) u =>
      x.graph.distinctVertices.map fun v => entryOf x.graph u v) hV hrow
  have hth : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        ((x.graph.distinctVertices.length + x.m - 2 : ℕ) : ℤ))
      encIndependentSetInstance encIntBin :=
    intBin_natCast.comp (binary_sub' (binary_add' (unary_to_binary.comp hn) hm) (const 2))
  unfold toInst
  exact (unary_eq' hn (const 0)).ite_decide
    (Spec.encInstance_mk_polyTime (const _) (intBin_natCast.comp hm) (const 1))
    (Spec.encInstance_mk_polyTime htab hth (const 1)) |>.of_enc_eq fun _ => rfl

end ProofW
