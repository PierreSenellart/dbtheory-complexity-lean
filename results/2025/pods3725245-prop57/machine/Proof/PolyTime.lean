import Proof.Compute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-!
# The reduction is computable in polynomial time
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

abbrev enc4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))
abbrev encV : VertexCoverInstance ↪ List Bool := encVertexCoverInstance
abbrev encV1 : VertexCoverInstance × ℕ ↪ List Bool := encPair encV encUnary
abbrev encV2 : (VertexCoverInstance × ℕ) × ℕ ↪ List Bool := encPair encV1 encUnary

/-! ### One copy of a gadget -/

theorem pnum_pt (i : ℕ) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => pnum t.1 t.2.1 i) enc4 encNat := by
  unfold pnum; fun_prop
theorem mnum_pt (i : ℕ) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => mnum t.1 t.2.1 i) enc4 encNat := by
  unfold mnum; fun_prop
theorem qnum_pt (i : ℕ) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => qnum t.1 t.2.1 i) enc4 encNat := by
  unfold qnum; fun_prop
theorem s_pt (k : ℕ) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => Nat.pair k t.2.2.1) enc4 encNat := by
  fun_prop
theorem d_pt (k : ℕ) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => Nat.pair k t.2.2.2) enc4 encNat := by
  fun_prop

section Gadget

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L)

theorem partP_pt (P : List (Fin n)) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      (List.range P.length).map (fun i => (pnum t.1 t.2.1 i, (P.getD i D.c).val,
        if i + 1 < P.length then pnum t.1 t.2.1 (i + 1) else Nat.pair 0 t.2.2.1)))
      enc4 (encList encNat3) := by
  apply mapConst
  intro i _
  by_cases h : i + 1 < P.length
  · simp only [h, ite_true]
    exact (pnum_pt i).prod ((const _).prod (pnum_pt (i + 1)))
  · simp only [h, ite_false]
    exact (pnum_pt i).prod ((const _).prod (s_pt 0))

theorem partM_pt :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      (List.range D.μ.length).map (fun i =>
        (if i = 0 then Nat.pair 1 t.2.2.1 else mnum t.1 t.2.1 i, (D.μ.getD i D.c).val,
          if i + 1 < D.μ.length then mnum t.1 t.2.1 (i + 1) else Nat.pair 0 t.2.2.2)))
      enc4 (encList encNat3) := by
  apply mapConst
  intro i _
  have h1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      if i = 0 then Nat.pair 1 t.2.2.1 else mnum t.1 t.2.1 i) enc4 encNat := by
    by_cases h : i = 0
    · simp only [h, ite_true]; exact s_pt 1
    · simp only [h, ite_false]; exact mnum_pt i
  have h2 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      if i + 1 < D.μ.length then mnum t.1 t.2.1 (i + 1) else Nat.pair 0 t.2.2.2) enc4 encNat := by
    by_cases h : i + 1 < D.μ.length
    · simp only [h, ite_true]; exact mnum_pt (i + 1)
    · simp only [h, ite_false]; exact d_pt 0
  exact h1.prod ((const _).prod h2)

theorem partQ_pt (Q : List (Fin n)) :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      (List.range Q.length).map (fun i =>
        (if i = 0 then Nat.pair 1 t.2.2.2 else qnum t.1 t.2.1 i, (Q.getD i D.c).val,
          qnum t.1 t.2.1 (i + 1))))
      enc4 (encList encNat3) := by
  apply mapConst
  intro i _
  have h1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      if i = 0 then Nat.pair 1 t.2.2.2 else qnum t.1 t.2.1 i) enc4 encNat := by
    by_cases h : i = 0
    · simp only [h, ite_true]; exact d_pt 1
    · simp only [h, ite_false]; exact qnum_pt i
  exact h1.prod ((const _).prod (qnum_pt (i + 1)))

theorem copyNat_pt (P Q : List (Fin n)) :
    ComputableInPolyTime (copyNat D P Q) enc4 (encList encNat3) := by
  unfold copyNat
  exact listAppend' (listAppend' (partP_pt D P) (partM_pt D)) (partQ_pt D Q)

end Gadget

/-! ### Quantities computed from the graph -/

theorem dv_pt : ComputableInPolyTime dv encV (encList encNat) := by
  unfold dv; fun_prop

theorem n0_pt : ComputableInPolyTime n0 encV encUnary := by
  unfold n0
  exact (length_list encNat).comp dv_pt

theorem edgesE_pt : ComputableInPolyTime edgesE encV (encList (encPair encNat encNat)) := by
  unfold edgesE; fun_prop

theorem mE_pt : ComputableInPolyTime mE encV encUnary := by
  unfold mE
  exact (length_list (encPair encNat encNat)).comp edgesE_pt

theorem nW_pt : ComputableInPolyTime nW encV encUnary := by
  unfold nW
  exact unary_add' n0_pt (unary_mul' (const 2) mE_pt)

theorem N_pt : ComputableInPolyTime (fun x => n0 x + mE x + 1) encV encUnary :=
  unary_add' (unary_add' n0_pt mE_pt) (const 1)

/-! ### Functions of `(x, i)` and `(x, i, j)` -/

theorem fst1 : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.1) encV1 encV :=
  fst _ _
theorem snd1 : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.2) encV1 encUnary :=
  snd _ _

theorem eu_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => eu p.1 p.2) encV1
    encNat := by
  unfold eu
  exact (listGetDWithInput (edgesE_pt.comp fst1) snd1 (0, 0)).fst'

theorem ev_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => ev p.1 p.2) encV1
    encNat := by
  unfold ev
  exact (listGetDWithInput (edgesE_pt.comp fst1) snd1 (0, 0)).snd'

theorem idx_eu_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => idx p.1 (eu p.1 p.2))
    encV1 encNat := by
  unfold idx
  exact unary_to_binary.comp (idxOfWithInput (dv_pt.comp fst1) eu_pt)

theorem idx_ev_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => idx p.1 (ev p.1 p.2))
    encV1 encNat := by
  unfold idx
  exact unary_to_binary.comp (idxOfWithInput (dv_pt.comp fst1) ev_pt)

theorem aI_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => aI p.1 p.2) encV1
    encNat := by
  unfold aI
  exact unary_to_binary.comp (unary_add' (n0_pt.comp fst1) (unary_mul' (const 2) snd1))

theorem bI_pt : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => bI p.1 p.2) encV1
    encNat := by
  unfold bI
  exact unary_to_binary.comp
    (unary_add' (unary_add' (n0_pt.comp fst1) (unary_mul' (const 2) snd1)) (const 1))

theorem three_i_pt (r : ℕ) :
    ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => 3 * p.2 + r) encV1 encNat :=
  unary_to_binary.comp (unary_add' (unary_mul' (const 3) snd1) (const r))

section Heavy

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L)

theorem fst2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.1) encV2 encV1 :=
  fst _ _
theorem snd2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.2) encV2 encNat :=
  unary_to_binary.comp (snd _ _)

theorem edgeNat_pt :
    ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => edgeNat D q.1.1 q.1.2 q.2)
      encV2 (encList encNat3) := by
  unfold edgeNat
  have t1 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ =>
      ((3 * q.1.2, q.2, idx q.1.1 (eu q.1.1 q.1.2), aI q.1.1 q.1.2) : ℕ × ℕ × ℕ × ℕ))
      encV2 enc4 := by
    have := (three_i_pt 0).comp fst2
    simp only [add_zero] at this
    exact this.prod (snd2.prod ((idx_eu_pt.comp fst2).prod (aI_pt.comp fst2)))
  have t2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ =>
      ((3 * q.1.2 + 1, q.2, aI q.1.1 q.1.2, bI q.1.1 q.1.2) : ℕ × ℕ × ℕ × ℕ))
      encV2 enc4 :=
    ((three_i_pt 1).comp fst2).prod (snd2.prod ((aI_pt.comp fst2).prod (bI_pt.comp fst2)))
  have t3 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ =>
      ((3 * q.1.2 + 2, q.2, idx q.1.1 (ev q.1.1 q.1.2), bI q.1.1 q.1.2) : ℕ × ℕ × ℕ × ℕ))
      encV2 enc4 :=
    ((three_i_pt 2).comp fst2).prod (snd2.prod ((idx_ev_pt.comp fst2).prod (bI_pt.comp fst2)))
  exact listAppend' (listAppend' ((copyNat_pt D _ _).comp t1) ((copyNat_pt D _ _).comp t2))
    ((copyNat_pt D _ _).comp t3)

theorem heavyNat_pt : ComputableInPolyTime (heavyNat D) encV (encList encNat3) := by
  unfold heavyNat
  refine flatMapWithInput (unary_range' mE_pt) ?_
  exact flatMapWithInput (unary_range' (N_pt.comp fst1)) (edgeNat_pt D)

theorem lightNat_pt : ComputableInPolyTime (lightNat D) encV (encList encNat3) := by
  unfold lightNat
  refine mapWithInput (unary_range' nW_pt) ?_
  have hw : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.2) encV1 encNat :=
    unary_to_binary.comp snd1
  exact (binary_pair' (const 0) hw).prod ((const _).prod (binary_pair' (const 1) hw))

theorem factsNat_pt : ComputableInPolyTime (factsNat D) encV (encList encNat3) := by
  unfold factsNat
  exact listAppend' (lightNat_pt D) (heavyNat_pt D)

theorem bigT_pt : ComputableInPolyTime (bigT D) encV encUnary := by
  unfold bigT
  exact unary_add' (unary_add' (unary_add' nW_pt (unary_mul' (const 3) mE_pt)) N_pt) (const _)

theorem bd_pt : ComputableInPolyTime (bd D) encV encUnary := by
  unfold bd
  have hT := bigT_pt D
  exact unary_add' (unary_pair.comp ((const 4).prod
    (unary_pair.comp (hT.prod (unary_pair.comp (hT.prod hT)))))) (const 1)

theorem allTriples_pt : ComputableInPolyTime (allTriples D) encV (encList encNat3) := by
  unfold allTriples
  refine flatMapWithInput (unary_range' (bd_pt D)) ?_
  apply flatMapConst
  intro a _
  refine mapWithInput (unary_range' ((bd_pt D).comp fst1)) ?_
  exact (unary_to_binary.comp (snd1.comp (fst _ _))).prod ((const a).prod
    (unary_to_binary.comp (snd _ _)))

theorem sortedNat_pt : ComputableInPolyTime (sortedNat D) encV (encList encNat3) := by
  unfold sortedNat
  exact filterWithInput (allTriples_pt D) (decide_mem ((factsNat_pt D).comp (fst _ _)) (snd _ _))

end Heavy

end Proof
