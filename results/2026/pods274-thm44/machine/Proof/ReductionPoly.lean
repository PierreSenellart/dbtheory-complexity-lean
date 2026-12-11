import Proof.Reduction

/-! # The reduction is computable in polynomial time -/
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
namespace Proof

theorem computableInPolyTime_code : ComputableInPolyTime code (encPair encNat encNat) encNat := by
  have hmax : ComputableInPolyTime (fun e : ℕ × ℕ => max e.1 e.2) (encPair encNat encNat) encNat := by
    have : (fun e : ℕ × ℕ => max e.1 e.2) = fun e => if e.1 ≤ e.2 then e.2 else e.1 := by
      funext e; split_ifs with h
      · exact max_eq_right h
      · exact max_eq_left (le_of_not_ge h)
    rw [this]
    exact ite_decide (binary_le' (fst _ _) (snd _ _)) (snd _ _) (fst _ _)
  have hmin : ComputableInPolyTime (fun e : ℕ × ℕ => min e.1 e.2) (encPair encNat encNat) encNat := by
    have : (fun e : ℕ × ℕ => min e.1 e.2) = fun e => if e.1 ≤ e.2 then e.1 else e.2 := by
      funext e; split_ifs with h
      · exact min_eq_left h
      · exact min_eq_right (le_of_not_ge h)
    rw [this]
    exact ite_decide (binary_le' (fst _ _) (snd _ _)) (fst _ _) (snd _ _)
  exact binary_add' (binary_mul' hmax hmax) hmin

theorem computableInPolyTime_theta : ComputableInPolyTime theta encNat encNat := by
  unfold theta
  exact binary_add' id' (binary_div.comp ((binary_mul' id' (binary_sub' id' (const 1))).prod (const 2)))

theorem computableInPolyTime_incid : ComputableInPolyTime incid encGraph (encList (encPair encNat encNat)) := by
  unfold incid
  have hg : ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
    unfold goodEdges; fun_prop
  have hc := computableInPolyTime_code
  refine flatMapWithInput hg ?_
  have hc' : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => code p.2) (encPair encGraph (encPair encNat encNat)) encNat :=
    hc.comp (snd _ _)
  exact cons' (prod ((fst _ _).comp (snd _ _)) hc') (cons' (prod ((snd _ _).comp (snd _ _)) hc') (const _))

end Proof
namespace Proof
variable {Q : Problem.Query}

theorem computableInPolyTime_tupL (X : List ℕ) (A B : ℕ) :
    ComputableInPolyTime (fun uc : ℕ × ℕ => tupL X A B uc.1 uc.2) (encPair encNat encNat)
      (encList (encPair encNat encNat)) := by
  unfold tupL
  refine mapConst X (f := fun (uc : ℕ × ℕ) v => (v, val A B uc.1 uc.2 v)) fun v _ => ?_
  refine prod (const v) ?_
  unfold val; fun_prop

theorem computableInPolyTime_factWord_tupL (i : ℕ) (X : List ℕ) (A B : ℕ) :
    ComputableInPolyTime (fun uc : ℕ × ℕ => factWord i (tupL X A B uc.1 uc.2))
      (encPair encNat encNat) encBits :=
  computableInPolyTime_factWord.comp' (f := fun p : ℕ × List (ℕ × ℕ) => factWord p.1 p.2)
    (g := fun uc : ℕ × ℕ => (i, tupL X A B uc.1 uc.2)) (prod (const i) (computableInPolyTime_tupL X A B))

theorem computableInPolyTime_Dwords (W : NH Q) :
    ComputableInPolyTime (fun x : CliqueInstance => Dwords W x.graph) encCliqueInstance
      (encList encBits) := by
  unfold Dwords
  refine flatMapConst (others W) fun j _ => ?_
  exact mapWithInput (computableInPolyTime_incid.comp (encCliqueInstance_graph_polyTime id'))
    ((computableInPolyTime_factWord_tupL _ _ _ _).comp (snd _ _))

theorem computableInPolyTime_Drwords (W : NH Q) :
    ComputableInPolyTime (fun x : CliqueInstance => Drwords W x.graph) encCliqueInstance
      (encList encBits) := by
  unfold Drwords
  have hg : ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
    unfold goodEdges; fun_prop
  refine listAppend' ?_ ?_
  · refine mapWithInput (f := fun _ u => factWord (W.r : ℕ) (tupL (Xs Q W.r) W.A W.B u 0))
      ((encGraph_vertices_polyTime id').comp (encCliqueInstance_graph_polyTime id')) ?_
    exact (computableInPolyTime_factWord_tupL _ _ _ _).comp (prod (snd _ _) (const 0))
  · refine mapWithInput (f := fun _ e => factWord (W.t : ℕ) (tupL (Xs Q W.t) W.A W.B 0 (code e)))
      (hg.comp (encCliqueInstance_graph_polyTime id')) ?_
    have hc : ComputableInPolyTime (fun p : CliqueInstance × (ℕ × ℕ) => ((0 : ℕ), code p.2))
        (encPair encCliqueInstance (encPair encNat encNat)) (encPair encNat encNat) :=
      prod (const 0) (computableInPolyTime_code.comp (snd _ _))
    have h3 := (computableInPolyTime_factWord_tupL (W.t : ℕ) (Xs Q W.t) W.A W.B).comp'
      (f := fun uc : ℕ × ℕ => factWord (W.t : ℕ) (tupL (Xs Q W.t) W.A W.B uc.1 uc.2)) hc
    simp only at h3
    exact h3

theorem computableInPolyTime_reduce (W : NH Q) :
    ComputableInPolyTime (reduce W) encCliqueInstance Spec.enc := by
  have htau : ComputableInPolyTime (fun x : CliqueInstance => tau x.graph x.m)
      encCliqueInstance encNat := by
    unfold tau; fun_prop
  have h : ComputableInPolyTime (fun x : CliqueInstance =>
      (dbWord (Dwords W x.graph), dbWord (Drwords W x.graph), theta x.m, tau x.graph x.m))
      encCliqueInstance (encPair encBits (encPair encBits (encPair encNat encNat))) :=
    prod (computableInPolyTime_dbWord.comp (computableInPolyTime_Dwords W))
      (prod (computableInPolyTime_dbWord.comp (computableInPolyTime_Drwords W))
        (prod (computableInPolyTime_theta.comp (encCliqueInstance_m_polyTime id')) htau))
  have h2 : ComputableInPolyTime (reduceWord W) encCliqueInstance encBits :=
    (of_eq (encIn := encPair encBits (encPair encBits (encPair encNat encNat)))
      (encOut := encBits) (f := fun p => encPair encBits (encPair encBits (encPair encNat encNat)) p)
      fun _ => rfl).comp h
  exact of_enc_eq h2 fun x => enc_reduce W x

end Proof
