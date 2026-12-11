import Proof.Defs
import Proof.SortFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Building the encoded instance in polynomial time
-/

namespace Proof

open Problem Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The encoding of edges: two unary numbers. -/
abbrev encEdge : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

abbrev encTable : List (List Bool) ↪ List Bool := encList (encList encBool)

namespace PT

variable {γ : Type} {encγ : γ ↪ List Bool}

theorem mkR : ComputableInPolyTime (fun p : ℚ × ℚ => Fact.R p.1 p.2)
    (encPair encRat encRat) Spec.encFact :=
  (sumInl (encPair encRat encRat) encRat).of_enc_eq fun _ => rfl

theorem mkS : ComputableInPolyTime (fun b : ℚ => Fact.S b) encRat Spec.encFact :=
  (sumInr (encPair encRat encRat) encRat).of_enc_eq fun (b : ℚ) =>
    (rfl : Spec.encFact (Fact.S b) = encSum (encPair encRat encRat) encRat (Sum.inr b))

theorem mkR' {a b : γ → ℚ} (ha : ComputableInPolyTime a encγ encRat)
    (hb : ComputableInPolyTime b encγ encRat) :
    ComputableInPolyTime (fun x => Fact.R (a x) (b x)) encγ Spec.encFact := by
  have h := ComputableInPolyTime.comp mkR (ComputableInPolyTime.prod ha hb)
  exact h

theorem natRat : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat :=
  (rat_intCast.comp intBin_natCast).of_enc_eq fun n => by simp

theorem sgnRat (b : Bool) {g : γ → ℕ} (hg : ComputableInPolyTime g encγ encNat) :
    ComputableInPolyTime (fun x => if b then (g x : ℚ) else -(g x : ℚ)) encγ encRat := by
  cases b
  · exact (rat_neg.comp (natRat.comp hg)).of_enc_eq fun _ => rfl
  · exact (natRat.comp hg).of_enc_eq fun _ => rfl

theorem u2b {f : γ → ℕ} (hf : ComputableInPolyTime f encγ encUnary) :
    ComputableInPolyTime f encγ encNat := unary_to_binary.comp hf

theorem valVert (vpos : Bool) {v c : γ → ℕ} (hv : ComputableInPolyTime v encγ encNat)
    (hc : ComputableInPolyTime c encγ encNat) :
    ComputableInPolyTime (fun x => val vpos (.vert (v x) (c x))) encγ encRat :=
  (sgnRat vpos (binary_add' (const 1) (binary_mul' (const 4) (binary_pair' hv hc)))).of_enc_eq
    fun x => by simp [val, pos, mag]

theorem valPriv (vpos : Bool) {i j c : γ → ℕ} (hi : ComputableInPolyTime i encγ encNat)
    (hj : ComputableInPolyTime j encγ encNat) (hc : ComputableInPolyTime c encγ encNat) :
    ComputableInPolyTime (fun x => val vpos (.priv (i x) (j x) (c x))) encγ encRat :=
  (rat_neg.comp (natRat.comp (binary_add' (const 2)
    (binary_mul' (const 4) (binary_pair' (binary_pair' hi hj) hc))))).of_enc_eq
    fun x => by simp [val, pos, mag]

theorem valExoP (vpos : Bool) {l : γ → ℕ} (hl : ComputableInPolyTime l encγ encNat) :
    ComputableInPolyTime (fun x => val vpos (.exoP (l x))) encγ encRat :=
  (natRat.comp (binary_add' (const 3) (binary_mul' (const 4) hl))).of_enc_eq
    fun x => by simp [val, pos, mag]

theorem valExoN (vpos : Bool) {l : γ → ℕ} (hl : ComputableInPolyTime l encγ encNat) :
    ComputableInPolyTime (fun x => val vpos (.exoN (l x))) encγ encRat :=
  (rat_neg.comp (natRat.comp (binary_add' (const 3) (binary_mul' (const 4) hl)))).of_enc_eq
    fun x => by simp [val, pos, mag]

theorem yv {e : γ → ℕ × ℕ} (he : ComputableInPolyTime e encγ encEdge) :
    ComputableInPolyTime (fun x => Proof.yv (e x)) encγ encRat :=
  (natRat.comp (binary_add' (binary_pair' (u2b (fst' he)) (u2b (snd' he))) (const 2))).of_enc_eq
    fun x => by simp [Proof.yv]

theorem edgesL {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => Proof.edgesL (A x)) encγ (encList encEdge) := by
  unfold Proof.edgesL
  have hn : ComputableInPolyTime (fun x => (A x).length) encγ encUnary :=
    (length_list _).comp hA
  refine flatMapWithInput (unary_range' hn) ?_
  -- input: γ × ℕ (the row `i`)
  have hn' : ComputableInPolyTime (fun p : γ × ℕ => (A p.1).length) (encPair encγ encUnary)
      encUnary := hn.comp (fst _ _)
  have htest : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ => ((A q.1.1).getD q.1.2 []).getD q.2 false)
      (encPair (encPair encγ encUnary) encUnary) encBool :=
    listGetDWithInput (listGetDWithInput (hA.comp (fst _ _).fst') (fst _ _).snd' []) (snd _ _)
      false
  have hfilt := filterWithInput (test := fun (p : γ × ℕ) j => ((A p.1).getD p.2 []).getD j false)
    (unary_range' hn') htest
  exact mapWithInput hfilt ((fst _ _).snd'.prod (snd _ _))

theorem endoL {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => Proof.endoL (A x)) encγ (encList Spec.encFact) := by
  unfold Proof.endoL
  exact listAppend' (mapWithInput (edgesL hA) (mkS.comp (yv (snd _ _))))
    (const [Fact.S 1])

theorem edgeFacts (vpos : Bool) {K Z n : γ → ℕ} {e : γ → ℕ × ℕ}
    (hK : ComputableInPolyTime K encγ encUnary) (hZ : ComputableInPolyTime Z encγ encUnary)
    (hn : ComputableInPolyTime n encγ encUnary) (he : ComputableInPolyTime e encγ encEdge) :
    ComputableInPolyTime (fun x => Proof.edgeFacts ⟨K x, Z x, 0, 0, vpos⟩ (n x) (e x)) encγ
      (encList Spec.encFact) := by
  unfold Proof.edgeFacts
  have he' : ComputableInPolyTime (fun p : γ × ℕ => e p.1) (encPair encγ encUnary) encEdge :=
    he.comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encγ encUnary) encNat :=
    u2b (snd _ _)
  have hi := u2b (fst' he')
  have hj := u2b (snd' he')
  have hy := yv he'
  have hv2 : ComputableInPolyTime (fun p : γ × ℕ => n p.1 + (e p.1).2) (encPair encγ encUnary)
      encNat := binary_add' (u2b (hn.comp (fst _ _))) hj
  have h1 := flatMapWithInput (unary_range' hK)
    (f := fun x k => [Fact.R (val vpos (Lab.vert (e x).1 k)) (Proof.yv (e x)),
        Fact.R (val vpos (Lab.vert (n x + (e x).2) k)) (Proof.yv (e x))])
    (cons' (mkR' (valVert vpos hi hk) hy) (cons' (mkR' (valVert vpos hv2 hk) hy) (const [])))
  have h2 := mapWithInput (unary_range' hZ)
    (f := fun x k => Fact.R (val vpos (Lab.priv (e x).1 (e x).2 k)) (Proof.yv (e x)))
    (mkR' (valPriv vpos hi hj hk) hy)
  exact listAppend' h1 h2

/-- The exogenous facts depend on the configuration only through `K`, `Z`, `oP`, `oN`, `vpos`;
`edgeFacts` ignores `oP` and `oN`. -/
theorem edgeFacts_cfg (c : Cfg) (n : ℕ) (e : ℕ × ℕ) :
    Proof.edgeFacts c n e = Proof.edgeFacts ⟨c.K, c.Z, 0, 0, c.vpos⟩ n e := rfl

theorem exoL (vpos : Bool) {A : γ → List (List Bool)} {K Z oP oN : γ → ℕ}
    (hA : ComputableInPolyTime A encγ encTable)
    (hK : ComputableInPolyTime K encγ encUnary) (hZ : ComputableInPolyTime Z encγ encUnary)
    (hoP : ComputableInPolyTime oP encγ encUnary) (hoN : ComputableInPolyTime oN encγ encUnary) :
    ComputableInPolyTime (fun x => Proof.exoL ⟨K x, Z x, oP x, oN x, vpos⟩ (A x)) encγ
      (encList Spec.encFact) := by
  unfold Proof.exoL
  simp only [edgeFacts_cfg]
  have hn : ComputableInPolyTime (fun x => (A x).length) encγ encUnary :=
    (length_list _).comp hA
  have hP := mapWithInput (unary_range' hoP) (f := fun _ l => Fact.R (val vpos (Lab.exoP l)) 0)
    (mkR' (valExoP vpos (u2b (snd encγ encUnary))) (const 0))
  have hN := mapWithInput (unary_range' hoN) (f := fun _ l => Fact.R (val vpos (Lab.exoN l)) 0)
    (mkR' (valExoN vpos (u2b (snd encγ encUnary))) (const 0))
  have hE := flatMapWithInput (edgesL hA)
    (f := fun x e => Proof.edgeFacts ⟨K x, Z x, 0, 0, vpos⟩ (A x).length e)
    (edgeFacts vpos (hK.comp (fst _ _)) (hZ.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _))
  exact listAppend' (listAppend' (listAppend' (listAppend' (const [Fact.S 0]) hP) hN)
    (const [Fact.R 4 1])) hE

theorem enc_inst (c : Cfg) (A : List (List Bool)) :
    Spec.enc (inst c A) = encPair (encList Spec.encFact) (encPair (encList Spec.encFact)
      Spec.encFact) (canon (Proof.endoL A), (canon (Proof.exoL c A), Fact.S 1)) := by
  change frame (Spec.encFactSet (Proof.endoL A).toFinset) ++
      (frame (Spec.encFactSet (Proof.exoL c A).toFinset) ++ Spec.encFact (Fact.S 1)) =
    frame (encList Spec.encFact (canon (Proof.endoL A))) ++
      (frame (encList Spec.encFact (canon (Proof.exoL c A))) ++ Spec.encFact (Fact.S 1))
  rw [encList_canon, encList_canon]

/-- **The encoded instance is computable in polynomial time.** -/
theorem inst (vpos : Bool) {A : γ → List (List Bool)} {K Z oP oN : γ → ℕ}
    (hA : ComputableInPolyTime A encγ encTable)
    (hK : ComputableInPolyTime K encγ encUnary) (hZ : ComputableInPolyTime Z encγ encUnary)
    (hoP : ComputableInPolyTime oP encγ encUnary) (hoN : ComputableInPolyTime oN encγ encUnary) :
    ComputableInPolyTime (fun x => Proof.inst ⟨K x, Z x, oP x, oN x, vpos⟩ (A x)) encγ
      Spec.enc := by
  have h1 := Proof.ComputableInPolyTime.canon.comp (endoL hA)
  have h2 := Proof.ComputableInPolyTime.canon.comp (exoL vpos hA hK hZ hoP hoN)
  have h3 : ComputableInPolyTime (fun _ : γ => Fact.S 1) encγ Spec.encFact := const _
  have h := ComputableInPolyTime.prod h1 (ComputableInPolyTime.prod h2 h3)
  exact h.of_enc_eq fun x => enc_inst _ _

end PT

end Proof
