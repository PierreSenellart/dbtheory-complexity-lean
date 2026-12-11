import Proof.Machine

/-!
# The parser of encoded instances and its events
-/

namespace Proof

open Turing.MultiTapeTM Problem

/-- The kind and number of an object, given the kinds for nodes and edges. -/
def objOcc (kN kE : Kind) : Obj → Kind × ℕ
  | .node n => (kN, n)
  | .edge e => (kE, e)

/-- The kind and number of a tuple value. -/
def valOcc : Value → Kind × ℕ
  | .node n => (.tupN, n)
  | .edge e => (.tupE, e)
  | .data v => (.tupD, v)

/-- The number occurrences of a graph, in the order of its encoding. -/
def graphOcc (G : Graph) : List (Kind × ℕ) :=
  G.nodes.map (fun n => (.nodeId, n)) ++
  (G.edges.flatMap (fun r => [(.edgeId, r.1), (.edgeSrc, r.2.1), (.edgeTgt, r.2.2)]) ++
  (G.props.flatMap (fun r => [objOcc .propObjN .propObjE r.1, (.propKey, r.2.1), (.propVal, r.2.2)]) ++
  G.labels.flatMap (fun r => [objOcc .labObjN .labObjE r.1, (.labVal, r.2)])))

/-- The number occurrences of an instance, in the order of its encoding. -/
def occ (I : Instance) : List (Kind × ℕ) := graphOcc I.graph ++ I.tuple.map valOcc

/-- The events of a number occurrence. -/
def blk (o : Kind × ℕ) : List Ev := natEvs o.1 false o.2.bits

/-- Objects. -/
def objM (kN kE : Kind) := sumM (natM kN) (natM kE)
/-- Edge entries. -/
def edgeM := pairM (natM .edgeId) (pairM (natM .edgeSrc) (natM .edgeTgt))
/-- Property entries. -/
def propM := pairM (objM .propObjN .propObjE) (pairM (natM .propKey) (natM .propVal))
/-- Label entries. -/
def labelM := pairM (objM .labObjN .labObjE) (natM .labVal)
/-- Graphs. -/
def graphM := pairM (listM (natM .nodeId)) (pairM (listM edgeM) (pairM (listM propM)
  (listM labelM)))
/-- Tuple values. -/
def valueM := sumM (natM .tupN) (sumM (natM .tupE) (natM .tupD))
/-- Instances. -/
def instM := pairM graphM (listM valueM)

theorem objM_spec (kN kE : Kind) :
    Spec (objM kN kE) Spec.encObj (fun o => blk (objOcc kN kE o)) := by
  refine ((sumM_spec (natM_spec kN) (natM_spec kE)).comap Spec.objToSum).congr
    (fun o => ?_) (fun o => ?_)
  · cases o <;> rfl
  · cases o <;> rfl

theorem edgeM_spec : Spec edgeM Spec.encEdge
    (fun r => [(Kind.edgeId, r.1), (Kind.edgeSrc, r.2.1), (Kind.edgeTgt, r.2.2)].flatMap blk) := by
  refine (pairM_spec (natM_spec _) (pairM_spec (natM_spec _) (natM_spec _))).congr
    (fun r => ?_) (fun r => ?_)
  · rfl
  · simp [blk]

theorem propM_spec : Spec propM Spec.encProp
    (fun r => [objOcc .propObjN .propObjE r.1, (Kind.propKey, r.2.1),
      (Kind.propVal, r.2.2)].flatMap blk) := by
  refine (pairM_spec (objM_spec _ _) (pairM_spec (natM_spec _) (natM_spec _))).congr
    (fun r => ?_) (fun r => ?_)
  · rfl
  · simp [blk]

theorem labelM_spec : Spec labelM Spec.encLabel
    (fun r => [objOcc .labObjN .labObjE r.1, (Kind.labVal, r.2)].flatMap blk) := by
  refine (pairM_spec (objM_spec _ _) (natM_spec _)).congr (fun r => ?_) (fun r => ?_)
  · rfl
  · simp [blk]

theorem valueM_spec : Spec valueM Spec.encValue (fun v => blk (valOcc v)) := by
  refine ((sumM_spec (natM_spec _) (sumM_spec (natM_spec _) (natM_spec _))).comap
    Spec.valueToSum).congr (fun v => ?_) (fun v => ?_)
  · rcases v with n | n | n <;> rfl
  · rcases v with n | n | n <;> rfl

theorem graphM_spec : Spec graphM Spec.encGraph (fun G => (graphOcc G).flatMap blk) := by
  refine ((pairM_spec (listM_spec (natM_spec _)) (pairM_spec (listM_spec edgeM_spec)
    (pairM_spec (listM_spec propM_spec) (listM_spec labelM_spec)))).comap
    Spec.graphToTuple).congr (fun G => ?_) (fun G => ?_)
  · rfl
  · simp [graphOcc, List.flatMap_append, List.flatMap_assoc, blk, List.flatMap_map]; rfl

theorem instM_outs (I : Instance) :
    (instM.outs instM.init ((Spec.enc I).map some)).filterMap id = (occ I).flatMap blk := by
  have h : Spec.enc I = frame (Spec.encGraph I.graph) ++
      I.tuple.flatMap (fun v => frame (Spec.encValue v)) := rfl
  rw [h, List.map_append]
  simp only [instM, pairM_init]
  rw [pairM_frame, graphM_spec]
  have := listM_outs valueM_spec I.tuple []
  simp only [List.append_nil, CM.outs_nil, List.filterMap_nil] at this
  rw [listM_init, this]
  simp [occ, List.flatMap_append, List.flatMap_map]

theorem instM_faithful : instM.Faithful :=
  pairM_faithful (pairM_faithful (listM_faithful (natM_faithful _))
    (pairM_faithful (listM_faithful (pairM_faithful (natM_faithful _)
      (pairM_faithful (natM_faithful _) (natM_faithful _))))
    (pairM_faithful (listM_faithful (pairM_faithful (sumM_faithful (natM_faithful _)
      (natM_faithful _)) (pairM_faithful (natM_faithful _) (natM_faithful _))))
      (listM_faithful (pairM_faithful (sumM_faithful (natM_faithful _) (natM_faithful _))
        (natM_faithful _))))))
    (listM_faithful (sumM_faithful (natM_faithful _) (sumM_faithful (natM_faithful _)
      (natM_faithful _))))

end Proof
