import Proof.Defs
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

open Cslib.Logic.PL Turing.MultiTapeTM

namespace Proof

abbrev encU3 : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary encUnary)
abbrev encIn : ℕ × CNF ℕ ↪ List Bool := encPair encUnary (encCNFOver encUnary)

theorem clauseEdges_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × (Clause ℕ × ℕ) => clauseEdges x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encClause encUnary) encUnary))
      (encList encU3) := by
  unfold clauseEdges
  fun_prop

theorem heavy_polyTime : ComputableInPolyTime heavy encUnary encU3 := by
  unfold heavy
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const _
  fun_prop

theorem gadgetEdges_polyTime : ComputableInPolyTime (fun x : ℕ × CNF ℕ => gadgetEdges x.1 x.2)
    encIn (encList encU3) := by
  unfold gadgetEdges
  have h1 : ComputableInPolyTime (fun x : ℕ × CNF ℕ => (List.range x.1).map heavy) encIn
      (encList encU3) := by
    have := heavy_polyTime
    fun_prop
  have h2 : ComputableInPolyTime (fun x : ℕ × CNF ℕ => (List.range x.2.length).map
      (fun j => heavy (x.1 + x.2.length + j))) encIn (encList encU3) := by
    have := heavy_polyTime
    fun_prop
  have h3 : ComputableInPolyTime (fun x : ℕ × CNF ℕ => x.2.zipIdx.flatMap
      (fun p => clauseEdges x.1 x.2.length p.1 p.2)) encIn (encList encU3) :=
    ComputableInPolyTime.flatMapWith (par := fun x : ℕ × CNF ℕ => (x.1, x.2.length))
      clauseEdges_polyTime (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.listAppend encU3).comp
    (h1.prod ((ComputableInPolyTime.listAppend encU3).comp (h2.prod h3)))

theorem toBin : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => t) encU3 Spec.encEdge := by
  have h := ComputableInPolyTime.unary_to_binary
  exact (h.comp (ComputableInPolyTime.fst _ _)).prod
    ((h.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
      (h.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))

theorem gadget_polyTime : ComputableInPolyTime gadget encIn Spec.enc := by
  have hE : ComputableInPolyTime (fun x : ℕ × CNF ℕ => (gadgetEdges x.1 x.2).eraseDupsBy sameEnds)
      encIn (encList Spec.encEdge) := by
    have h := ComputableInPolyTime.eraseDupsByWithInput (r := fun _ => sameEnds)
      gadgetEdges_polyTime (by unfold sameEnds; fun_prop)
    have := (ComputableInPolyTime.map toBin).comp h
    simpa using this
  have hn : ComputableInPolyTime (fun x : ℕ × CNF ℕ => x.1 + 2 * x.2.length) encIn encUnary := by
    fun_prop
  have hq1 : ComputableInPolyTime (fun x : ℕ × CNF ℕ => x.1 + 2 * x.2.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hq2 : ComputableInPolyTime (fun x : ℕ × CNF ℕ => x.1 + 3 * x.2.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have h2 : ComputableInPolyTime (fun _ : ℕ × CNF ℕ => 2) encIn encNat := ComputableInPolyTime.const _
  exact Spec.encInstance_mk_polyTime hn hn hE h2 hq1 hq2


theorem splitClauses_polyTime : ComputableInPolyTime (fun x : ℕ × CNF ℕ => splitClauses x.1 x.2)
    encIn (encCNFOver encUnary) := by
  unfold splitClauses
  have h3 : ComputableInPolyTime (fun _ : ℕ × (Clause ℕ × ℕ) => 3)
      (encPair encUnary (encPair (encClause encUnary) encUnary)) encUnary :=
    ComputableInPolyTime.const _
  have hin : ComputableInPolyTime
      (fun y : (ℕ × (Clause ℕ × ℕ)) => y.2.1.zipIdx.map
        (fun q => (q.1.1 * y.1 + 3 * y.2.2 + q.2, q.1.2)))
      (encPair encUnary (encPair (encClause encUnary) encUnary)) (encClause encUnary) := by
    fun_prop
  exact ComputableInPolyTime.mapWith (par := fun x : ℕ × CNF ℕ => x.1) hin (by fun_prop)
    (by fun_prop)

theorem cyc_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => cyc x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold cyc
  have h0 : ComputableInPolyTime (fun _ : ℕ × ℕ => 0) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.const _
  fun_prop

theorem cycleClauses_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => cycleClauses x.1 x.2)
    (encPair encUnary encUnary) (encCNFOver encUnary) := by
  unfold cycleClauses
  have hc := cyc_polyTime
  have hin : ComputableInPolyTime (fun y : (ℕ × ℕ) => (List.range y.1).map
      (fun s => [(y.2 * y.1 + s, false), (y.2 * y.1 + cyc y.1 s, true)]))
      (encPair encUnary encUnary) (encCNFOver encUnary) := by
    fun_prop
  exact ComputableInPolyTime.flatMapWith (par := fun x : ℕ × ℕ => x.2) hin (by fun_prop)
    (by fun_prop)

theorem split_polyTime : ComputableInPolyTime (fun x : ℕ × CNF ℕ => split x.1 x.2)
    encIn encIn := by
  unfold split
  have h1 := splitClauses_polyTime
  have h2 := cycleClauses_polyTime
  have h3 : ComputableInPolyTime (fun _ : ℕ × CNF ℕ => 3) encIn encUnary :=
    ComputableInPolyTime.const _
  have hB : ComputableInPolyTime (fun x : ℕ × CNF ℕ => 3 * x.2.length) encIn encUnary := by
    fun_prop
  have hs : ComputableInPolyTime (fun x : ℕ × CNF ℕ => splitClauses (3 * x.2.length) x.2)
      encIn (encCNFOver encUnary) := h1.comp (hB.prod (ComputableInPolyTime.snd _ _))
  have hc : ComputableInPolyTime (fun x : ℕ × CNF ℕ => cycleClauses x.1 (3 * x.2.length))
      encIn (encCNFOver encUnary) := h2.comp ((ComputableInPolyTime.fst _ _).prod hB)
  have hK : ComputableInPolyTime (fun x : ℕ × CNF ℕ => x.1 * (3 * x.2.length) + 1)
      encIn encUnary := by
    fun_prop
  exact hK.prod ((ComputableInPolyTime.listAppend (encClause encUnary)).comp (hs.prod hc))

theorem reduce_polyTime : ComputableInPolyTime reduce Cslib.Complexity.encCNF Spec.enc := by
  unfold reduce
  have hc : ComputableInPolyTime (fun φ : CNF ℕ => φ.compact) Cslib.Complexity.encCNF
      (encCNFOver encUnary) := CNF.isPolyTime_compact encNat
  have hK : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) Cslib.Complexity.encCNF
      encUnary := CNF.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hg : ComputableInPolyTime (fun φ : CNF ℕ => gadget (split φ.vars.length φ.compact))
      Cslib.Complexity.encCNF Spec.enc :=
    gadget_polyTime.comp (split_polyTime.comp (hK.prod hc))
  have hb : ComputableInPolyTime (fun _ : CNF ℕ => badInstance) Cslib.Complexity.encCNF
      Spec.enc := ComputableInPolyTime.const _
  have ht : ComputableInPolyTime (fun φ : CNF ℕ => φ.all (fun c => decide (c.length ≤ 3)))
      Cslib.Complexity.encCNF encBool := by
    fun_prop
  exact ComputableInPolyTime.ite ht hg hb

end Proof
