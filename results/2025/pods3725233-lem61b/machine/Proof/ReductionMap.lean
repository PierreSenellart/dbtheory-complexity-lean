import Proof.Verifier
import CslibFrontier.Computability.Complexity.Problems.VertexCover

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace Red
open Spec RawCheck

abbrev VCI := VertexCoverInstance

def D (x : VCI) : List ℕ := x.graph.distinctVertices
def n0 (x : VCI) : ℕ := (D x).length
def PE (x : VCI) : List (ℕ × ℕ) := VertexCover.uncoveredEdges x.graph []

def setVec (x : VCI) (e : ℕ × ℕ) : List Bool :=
  (D x).map (fun d => decide (d = e.1) || decide (d = e.2)) ++ [false]
def SL (x : VCI) : List (List Bool) :=
  ((PE x).map (setVec x)).eraseDupsBy (fun a b => decide (a = b))

def entry1 (x : VCI) (v : ℕ) : RawEntry :=
  (List.replicate (n0 x + 1) false, (D x).map (fun d => decide (d = v)) ++ [false], 1, 1, x.k + 1)
def entry2 (x : VCI) (s : List Bool) : RawEntry :=
  (s, List.replicate (n0 x + 1) true, 1, 1, 1)
def entry3 (x : VCI) : RawEntry :=
  (List.replicate (n0 x) false ++ [true], List.replicate (n0 x + 1) true, 1, 1, 1)

def mainRaw (x : VCI) : RawInstance :=
  (n0 x + 1, (D x).map (entry1 x) ++ ((SL x).map (entry2 x) ++ [entry3 x]))

def yesRaw : RawInstance := (1, [([false], [true], 1, 1, 2)])
def noRaw : RawInstance := (0, [])

def g (x : VCI) : RawInstance :=
  if (decide (x.k ≤ n0 x) && !(PE x).isEmpty) = true then mainRaw x
  else if decide (x.k ≤ n0 x) = true then yesRaw else noRaw

theorem graph_poly : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
  encVertexCoverInstance_graph_polyTime id'

theorem k_poly : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
  encVertexCoverInstance_k_polyTime id'

theorem D_poly : ComputableInPolyTime D encVertexCoverInstance (encList encNat) :=
  Graph.computableInPolyTime_distinctVertices.comp graph_poly

theorem n0_poly : ComputableInPolyTime n0 encVertexCoverInstance encUnary :=
  (length encNat).comp D_poly

theorem PE_poly : ComputableInPolyTime PE encVertexCoverInstance (encList (encPair encNat encNat)) :=
  VertexCover.computableInPolyTime_uncoveredEdges.comp
    (ComputableInPolyTime.prod graph_poly (const []))


abbrev encX : VCI ↪ List Bool := encVertexCoverInstance

theorem setVec_poly : ComputableInPolyTime (fun p : VCI × (ℕ × ℕ) => setVec p.1 p.2)
    (encPair encX (encPair encNat encNat)) encBits := by
  unfold setVec
  refine bitsAppend (mapToBitsWithInput (D_poly.comp (fst _ _)) ?_) (const [false])
  exact bool_or.comp ((decide_eq' (snd _ _) (fst _ _).snd'.fst').prod
    (decide_eq' (snd _ _) (fst _ _).snd'.snd'))

theorem SL_poly : ComputableInPolyTime SL encX (encList encBits) := by
  unfold SL
  exact eraseDupsByWithInput (mapWithInput PE_poly setVec_poly)
    (decide_eq' (fst _ _).snd' (snd _ _))

theorem n0succ_poly : ComputableInPolyTime (fun x => n0 x + 1) encX encUnary :=
  unary_succ.comp n0_poly

theorem entry1_poly : ComputableInPolyTime (fun p : VCI × ℕ => entry1 p.1 p.2)
    (encPair encX encNat) encE := by
  unfold entry1
  refine ComputableInPolyTime.prod ((bitsReplicate false).comp (n0succ_poly.comp (fst _ _)))
    (ComputableInPolyTime.prod ?_ (ComputableInPolyTime.prod (const 1)
      (ComputableInPolyTime.prod (const 1) ?_)))
  · exact bitsAppend (mapToBitsWithInput (D_poly.comp (fst _ _))
      (decide_eq' (snd _ _) (fst _ _).snd')) (const [false])
  · exact binary_add' (k_poly.comp (fst _ _)) (const 1)

theorem entry2_poly : ComputableInPolyTime (fun p : VCI × List Bool => entry2 p.1 p.2)
    (encPair encX encBits) encE := by
  unfold entry2
  exact ComputableInPolyTime.prod (snd _ _) (ComputableInPolyTime.prod
    ((bitsReplicate true).comp (n0succ_poly.comp (fst _ _)))
    (ComputableInPolyTime.prod (const 1) (ComputableInPolyTime.prod (const 1) (const 1))))

theorem entry3_poly : ComputableInPolyTime entry3 encX encE := by
  unfold entry3
  exact ComputableInPolyTime.prod (bitsAppend ((bitsReplicate false).comp n0_poly) (const [true]))
    (ComputableInPolyTime.prod ((bitsReplicate true).comp n0succ_poly)
    (ComputableInPolyTime.prod (const 1) (ComputableInPolyTime.prod (const 1) (const 1))))

theorem mainRaw_poly : ComputableInPolyTime mainRaw encX encR := by
  unfold mainRaw
  refine ComputableInPolyTime.prod n0succ_poly ?_
  exact listAppend' (mapWithInput D_poly entry1_poly)
    (listAppend' (mapWithInput SL_poly entry2_poly) (cons' entry3_poly (const [])))

theorem g_poly : ComputableInPolyTime g encX encR := by
  unfold g
  have hle : ComputableInPolyTime (fun x => decide (x.k ≤ n0 x)) encX encBool :=
    binary_le' k_poly (unary_to_binary.comp n0_poly)
  exact ite (bool_and' hle (bool_not.comp ((listIsEmpty' _).comp PE_poly))) mainRaw_poly
    (ite hle (const _) (const _))

end Red
