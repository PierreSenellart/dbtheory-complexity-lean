import Proof.Defs
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Polynomial-time certificates of the verifier and of the reduction. -/

namespace PT

open Problem Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

theorem lookN_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookN p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookN
  fun_prop

theorem lookT_pt : ComputableInPolyTime (fun p : List (ℕ × List Tok) × ℕ => lookT p.1 p.2)
    (encPair (encList (encPair encNat (encList encTok))) encNat) (encList encTok) := by
  unfold lookT
  fun_prop

theorem instTok_pt : ComputableInPolyTime (fun q : Val × PTok => instTok q.1 q.2)
    (encPair encVal encPTok) (encList encTok) := by
  have := lookN_pt
  have := lookT_pt
  unfold instTok
  fun_prop

theorem instT_pt : ComputableInPolyTime (fun q : Val × List PTok => instT q.1 q.2)
    (encPair encVal (encList encPTok)) (encList encTok) := by
  unfold instT
  exact flatMapWith instTok_pt (fst _ _) (snd _ _)

theorem wf_pt_gen {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (wf (α := α)) (encList (encPair e encNat)) encBool := by
  unfold wf
  have hmap : ComputableInPolyTime (fun L : List (α × ℕ) => L.map Prod.snd)
      (encList (encPair e encNat)) (encList encNat) := by fun_prop
  have hlen : ComputableInPolyTime (fun L : List (α × ℕ) => L.length)
      (encList (encPair e encNat)) encNat := length_list_binary' id'
  have hsum := binary_sum.comp hmap
  have hsum1 : ComputableInPolyTime (fun L : List (α × ℕ) => (L.map Prod.snd).sum + 1)
      (encList (encPair e encNat)) encNat := binary_add' hsum (const 1)
  have h2 : ComputableInPolyTime (fun L : List (α × ℕ) =>
      (List.range L.length).all fun j => decide (j ≤ ((L.take j).map Prod.snd).sum))
      (encList (encPair e encNat)) encBool := by fun_prop
  exact bool_and' (decide_eq' hlen hsum1) h2

theorem wf_ptT : ComputableInPolyTime (wf (α := ℕ)) (encList encTok) encBool := wf_pt_gen encNat

theorem wf_ptP : ComputableInPolyTime (wf (α := ℕ × ℕ)) (encList encPTok) encBool :=
  wf_pt_gen (encPair encNat encNat)

theorem rhoOK_pt : ComputableInPolyTime rhoOK encRho encBool := by
  have h1 := wf_ptP
  unfold rhoOK tvLeaf
  have hb : ComputableInPolyTime (fun ρ : Rho => ρ.1) encRho (encList encPTok) := fst _ _
  have hh : ComputableInPolyTime (fun ρ : Rho => ρ.2) encRho (encList encPTok) := snd _ _
  have htv : ComputableInPolyTime (fun q : Unit × PTok =>
      decide (q.2.1.1 = 0) || decide (q.2.1.1 = 1) || decide (q.2.2 = 0))
      (encPair encUnit encPTok) encBool := by fun_prop
  have hmem : ComputableInPolyTime (fun q : Rho × PTok =>
      decide (q.2.1.1 = 0) || decide (q.2.1 ∈ q.1.1.map Prod.fst))
      (encPair encRho encPTok) encBool := by fun_prop
  exact bool_and' (bool_and' (bool_and' (bool_and' (h1.comp hb) (h1.comp hh))
    (allWith htv (const ()) hb)) (allWith htv (const ()) hh)) (allWith hmem id' hh)

theorem certOK_pt : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert =>
    certOK q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encRho) (encPair (encList encTok) (encList encTok))) encCert)
    encBool := by
  have h1T := wf_ptT
  have h2 := instT_pt
  unfold certOK
  let eX := (encPair (encPair (encList encRho) (encPair (encList encTok) (encList encTok)))
    encCert)
  have hc : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.2) eX
    encCert := snd _ _
  have hG : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.1.1) eX
    (encList encRho) := (fst _ _).comp (fst _ _)
  have hpr : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.1.2) eX
    (encPair (encList encTok) (encList encTok)) := (snd _ _).comp (fst _ _)
  have hρ : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.2.1) eX
    encRho := (fst _ _).comp hc
  have hAB : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.2.2.1)
    eX (encPair (encList encTok) (encList encTok)) := (fst _ _).comp ((snd _ _).comp hc)
  have hβ : ComputableInPolyTime (fun q : (List Rho × (List Tok × List Tok)) × Cert => q.2.2.2)
    eX encVal := (snd _ _).comp ((snd _ _).comp hc)
  have hA := (fst _ _).comp hAB
  have hB := (snd _ _).comp hAB
  have hb := (fst _ _).comp hρ
  have hh := (snd _ _).comp hρ
  have hIb := h2.comp (hβ.prod hb)
  have hIh := h2.comp (hβ.prod hh)
  have hβT := (snd _ _).comp hβ
  have hgeq : ComputableInPolyTime (fun q : Rho × Rho => decide (q.2 = q.1))
      (encPair encRho encRho) encBool := decide_eq' (snd _ _) (fst _ _)
  refine bool_and' (bool_and' (bool_and' (anyWith hgeq hρ hG) ?_) ?_) ?_
  · exact allWith (h1T.comp ((snd _ _).comp (snd encUnit (encPair encNat (encList encTok)))))
      (const ()) hβT
  · exact decide_eq' ((fst _ _).comp hpr) (listAppend' (listAppend' hA hIb) hB)
  · exact decide_eq' ((snd _ _).comp hpr) (listAppend' (listAppend' hA hIh) hB)

theorem check_pt : ComputableInPolyTime check (encPair encTI encW) encBool := by
  have h1 := rhoOK_pt
  have h2 := certOK_pt
  unfold check
  have hG : ComputableInPolyTime (fun x : TI × W => x.2.1) (encPair encTI encW)
    (encList encRho) := (fst _ _).comp (snd _ _)
  have hC : ComputableInPolyTime (fun x : TI × W => x.2.2) (encPair encTI encW)
    (encList encCert) := (snd _ _).comp (snd _ _)
  have hr : ComputableInPolyTime (fun x : TI × W => x.1.2) (encPair encTI encW) encNat :=
    (snd _ _).comp (fst _ _)
  have hP : ComputableInPolyTime (fun x : TI × W => x.1.1) (encPair encTI encW)
    (encList (encPair (encList encTok) (encList encTok))) := (fst _ _).comp (fst _ _)
  have hlen : ComputableInPolyTime (fun x : TI × W => x.2.1.length) (encPair encTI encW)
    encNat := unary_to_binary.comp ((length_list encRho).comp hG)
  have hle := binary_le' hlen hr
  have hall1 := allWith (h1.comp (snd encUnit encRho)) (const ()) hG
  have hinner : ComputableInPolyTime
      (fun q : (TI × W) × (List Tok × List Tok) =>
        decide (q.2.1 = q.2.2) || q.1.2.2.any (fun c => certOK q.1.2.1 q.2 c))
      (encPair (encPair encTI encW) (encPair (encList encTok) (encList encTok))) encBool := by
    refine bool_or' (decide_eq' ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))) ?_
    exact anyWith h2 (((hG.comp (fst _ _)).prod (snd _ _))) (hC.comp (fst _ _))
  exact bool_and' (bool_and' hle hall1) (allWith hinner id' hP)

/-- The check on instances (through their token form) is polynomial-time. -/
theorem checkI_pt : ComputableInPolyTime (fun x : Instance × W => check (tokI x.1, x.2))
    (encPair Spec.enc encW) encBool := by
  have hin : ComputableInPolyTime (fun x : Instance × W => (tokI x.1, x.2))
      (encPair Spec.enc encW) (encPair encTI encW) :=
    of_eq (fun x => by simp [encPair_apply, enc_eq_tokI])
  exact check_pt.comp hin

theorem keptEdges_pt : ComputableInPolyTime keptEdges encGraph (encList (encPair encNat encNat)) := by
  unfold keptEdges encGraph
  fun_prop

theorem leafTok_pt : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => leafTok q.1 q.2)
    (encPair (encPair encNat encNat) encNat) encTok := by
  unfold leafTok lab
  fun_prop

theorem edgePair_pt : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => edgePair q.1 q.2)
    (encPair (encList encNat) (encPair encNat encNat)) (encPair (encList encTok) (encList encTok)) := by
  have h := leafTok_pt
  unfold edgePair srcToks
  have hD : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1)
    (encPair (encList encNat) (encPair encNat encNat)) (encList encNat) := fst _ _
  have he : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2)
    (encPair (encList encNat) (encPair encNat encNat)) (encPair encNat encNat) := snd _ _
  have hlen : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1.length)
    (encPair (encList encNat) (encPair encNat encNat)) encNat := length_list_binary' hD
  have hhd : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => ((0 : ℕ), q.1.length))
    (encPair (encList encNat) (encPair encNat encNat)) encTok := (const 0).prod hlen
  have hmap := mapWith h he hD
  have hsrc := (cons encTok).comp (hhd.prod hmap)
  have hlab : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2.1 + 1)
    (encPair (encList encNat) (encPair encNat encNat)) encNat :=
    binary_add' ((fst _ _).comp he) (const 1)
  have htgt := (cons encTok).comp ((hlab.prod (const 0)).prod (const []))
  exact hsrc.prod htgt

theorem redT_pt : ComputableInPolyTime redT encVertexCoverInstance encTI := by
  unfold redT
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph) encVertexCoverInstance
    encGraph := encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k) encVertexCoverInstance
    encNat := encVertexCoverInstance_k_polyTime id'
  have hD := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
    encVertexCoverInstance encNat := length_list_binary' hD
  have hE := keptEdges_pt.comp hG
  have hmap := mapWith edgePair_pt hD hE
  exact ite_decide (binary_le' hk hn) (hmap.prod hk) (const _)

/-- The reduction is polynomial-time. -/
theorem red_pt : ComputableInPolyTime red encVertexCoverInstance Spec.enc :=
  redT_pt.of_enc_eq (fun x => by rw [enc_eq_tokI, tokI_red])

end PT
