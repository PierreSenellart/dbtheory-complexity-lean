import Proof.Defs

namespace FNNRed
open Cslib.Logic.PL Problem Turing.MultiTapeTM ComputableInPolyTime Spec

@[fun_prop] theorem wt_polyTime : ComputableInPolyTime wt encIntBin encWeight := by
  unfold wt
  fun_prop

@[fun_prop] theorem outEdges_polyTime : ComputableInPolyTime outEdges encUnary (encList encEdge) := by
  unfold outEdges
  fun_prop

@[fun_prop] theorem litEdge_polyTime : ComputableInPolyTime (fun p : CNF ℕ × ℕ => litEdge p.1 p.2)
    (encPair (encCNFOver encUnary) encUnary) encEdge := by
  unfold litEdge
  fun_prop

@[fun_prop] theorem clauseEdges_polyTime : ComputableInPolyTime (fun p : CNF ℕ × ℕ => clauseEdges p.1 p.2)
    (encPair (encCNFOver encUnary) encUnary) (encList encEdge) := by
  unfold clauseEdges
  fun_prop


@[fun_prop] theorem inEdges_polyTime : ComputableInPolyTime (fun p : CNF ℕ × ℕ => inEdges p.1 p.2)
    (encPair (encCNFOver encUnary) encUnary) (encList encEdge) := by
  unfold inEdges
  fun_prop

@[fun_prop] theorem biasW_polyTime : ComputableInPolyTime (fun p : CNF ℕ × ℕ => biasW p.1 p.2)
    (encPair (encCNFOver encUnary) encUnary) encWeight := by
  unfold biasW
  fun_prop

theorem build_polyTime : ComputableInPolyTime build (encCNFOver encUnary) Spec.enc := by
  unfold build numN Spec.enc
  fun_prop

theorem reduction_polyTime : ComputableInPolyTime reduction Cslib.Complexity.encCNF Spec.enc := by
  unfold reduction
  exact build_polyTime.comp (CNF.isPolyTime_compact encNat)

end FNNRed
