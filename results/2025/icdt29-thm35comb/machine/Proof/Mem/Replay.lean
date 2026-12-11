import Proof.Mem.Size

/-!
# The replay of a play is polynomial-time
-/

open Turing.MultiTapeTM Problem

namespace Mem

open ComputableInPolyTime

/-- The growth of the encoded play in one round. -/
def growth (N : ℕ) : ℕ := 2 * levels N + 4 * factBound N + 20

theorem getD_mem' (l : List Fact) (i : ℕ) (h : i < l.length) : l.getD i (0, []) ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem roundStep_le (I : Instance) (st : Play) (blk : List Bool) :
    (encPlay (roundStep (Spec.enc I).length I st blk)).length ≤
      (encPlay st).length + growth (Spec.enc I).length := by
  unfold roundStep
  split_ifs with hs
  · omega
  obtain ⟨o, k, F, G⟩ := st
  have ho : o = none := by cases o <;> simp_all
  subst ho
  have hdec := decodeFact_le I (Spec.enc I).length
    (Cslib.Complexity.GeneralizedGeography.moverBits (blockLen (Spec.enc I).length) true blk)
  set N := (Spec.enc I).length
  set x := Cslib.Complexity.GeneralizedGeography.moverBits (blockLen N) true blk
  set y := Cslib.Complexity.GeneralizedGeography.moverBits (blockLen N) false
    (blk.drop (2 * blockLen N))
  have hP (o : Option Bool) (g : Goal) : (encPlay (o, g)).length =
      2 * (encOption encBool o).length + 1 + (encGoal g).length := by
    simp [encPlay, length_encPair]
  have hG (k : ℕ) (F G : Option Fact) : (encGoal (k, F, G)).length =
      2 * k + 1 + (2 * (encOF F).length + 1 + (encOF G).length) := by
    simp [encGoal, length_encPair]
  have hO (b : Bool) : (encOption encBool (some b)).length = 2 := by simp [encOption_some]
  have hN : (encOption encBool none).length = 0 := by simp [encOption_none]
  have hgr : growth N = 2 * levels N + 4 * factBound N + 20 := rfl
  show (encPlay (next N I (k, F, G) x y)).length ≤ _
  by_cases hk : k = 0
  · subst hk
    by_cases hFG : F = G
    · simp only [next, hFG, ite_true]
      rw [hP, hP, hO, hN]; omega
    · cases F with
      | none =>
        simp only [next, hFG, ite_true, ite_false, Option.elim_none]
        rw [hP, hP, hO, hN]; omega
      | some f =>
        by_cases hok : stepOk N I f G x = true
        · by_cases hlt : num (width N) y 0 < (stepSide N I x).length
          · simp only [next, hFG, hok, hlt, ite_true, ite_false, Option.elim_some]
            have := stepSide_le I _ _ (getD_mem' _ _ hlt)
            change _ ≤ factBound N at this
            rw [hP, hP, hN, hG, hG, encOption_some, encOption_none]
            simp only [List.length_cons, List.length_nil]
            omega
          · simp only [next, hFG, hok, hlt, ite_true, ite_false, Option.elim_some]
            rw [hP, hP, hO, hN]; omega
        · simp only [next, hFG, hok, ite_true, ite_false, Option.elim_some, Bool.false_eq_true]
          rw [hP, hP, hO, hN]; omega
  · by_cases hy : y.headD false = true
    · simp only [next, hk, hy, ite_true, ite_false]
      rw [hP, hP, hG, hG]; omega
    · simp only [next, hk, hy, ite_true, ite_false, Bool.false_eq_true]
      rw [hP, hP, hG, hG]; omega

/-- The inputs of the verifier. -/
abbrev encInput : Instance × List Bool ↪ List Bool := encPair Spec.enc encBits

theorem polyTime_gameValue : ComputableInPolyTime gameValue encInput encBool := by
  have hI : ComputableInPolyTime (fun p : Instance × List Bool => p.1) encInput Spec.enc :=
    fst _ _
  have hz : ComputableInPolyTime (fun p : Instance × List Bool => p.2) encInput encBits :=
    snd _ _
  have hn : ComputableInPolyTime (fun p : Instance × List Bool => encLen p.1)
      encInput encUnary := ((encoding_length _).comp hI).of_enc_eq fun p => by rw [encLen_eq]; rfl
  have hB := polyTime_blockLen hn
  have hR := polyTime_fuel hn
  have hrounds : ComputableInPolyTime
      (fun p : Instance × List Bool => rounds (blockLen (encLen p.1))
        (fuel (encLen p.1)) p.2) encInput (encList encBits) := by
    have h4B : ComputableInPolyTime
        (fun p : (Instance × List Bool) × ℕ => 4 * blockLen (encLen p.1.1))
        (encPair encInput encUnary) encUnary :=
      unary_mul.comp ((const 4).prod (hB.comp (fst _ _)))
    unfold rounds
    exact mapWithInput (range.comp hR) (bitsTakeWithInput (bitsDropWithInput
      (hz.comp (fst _ _)) (unary_mul.comp (h4B.prod (snd _ _)))) h4B)
  have hinit : ComputableInPolyTime
      (fun p : Instance × List Bool => ((none, initGoal (encLen p.1) p.1) : Play))
      encInput encPlay := by
    unfold initGoal
    exact (const none).prod ((polyTime_levels hn).prod
      (((optionSome encFact).comp ((polyTime_ans (polyTime_program hI)).prod (const []))).prod
        (const none)))
  have hstep : ComputableInPolyTime
      (fun q : ((Instance × List Bool) × Play) × List Bool =>
        roundStep (encLen q.1.1.1) q.1.1.1 q.1.2 q.2)
      (encPair (encPair encInput encPlay) encBits) encPlay := by
    have hst : ComputableInPolyTime (fun q : ((Instance × List Bool) × Play) × List Bool => q.1.2)
        (encPair (encPair encInput encPlay) encBits) encPlay := (snd _ _).comp (fst _ _)
    have hI' : ComputableInPolyTime
        (fun q : ((Instance × List Bool) × Play) × List Bool => q.1.1.1)
        (encPair (encPair encInput encPlay) encBits) Spec.enc := hI.comp ((fst _ _).comp (fst _ _))
    have hn' := hn.comp ((fst encInput encPlay).comp (fst (encPair encInput encPlay) encBits))
    have hblk : ComputableInPolyTime (fun q : ((Instance × List Bool) × Play) × List Bool => q.2)
        (encPair (encPair encInput encPlay) encBits) encBits := snd _ _
    have hx := Cslib.Complexity.GeneralizedGeography.computableInPolyTime_moverBits
      (polyTime_blockLen hn') (const true) hblk
    have hy := Cslib.Complexity.GeneralizedGeography.computableInPolyTime_moverBits
      (polyTime_blockLen hn') (const false)
      (bitsDropWithInput hblk (unary_mul.comp ((const 2).prod (polyTime_blockLen hn'))))
    unfold roundStep
    exact ite' (optionIsSome ((fst _ _).comp hst)) hst
      (polyTime_next hn' hI' hx ((snd _ _).comp hst) hy)
  have hfold := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun p : Instance × List Bool => roundStep (encLen p.1) p.1)
    hinit ⟨hrounds, hstep, inferInstance, inferInstance⟩
    (growth := fun p => growth (encInput p).length)
    ⟨by unfold growth levels blockLen width slots factBound; growth_poly,
      fun p st b _ => (show (encPlay (roundStep (encLen p.1) p.1 st b)).length ≤
          (encPlay st).length + growth (Spec.enc p.1).length by
            rw [encLen_eq]; exact roundStep_le p.1 st b).trans (by
        have : (Spec.enc p.1).length ≤ (encInput p).length := by
          simp only [encInput, length_encPair]; omega
        unfold growth levels blockLen width slots factBound
        gcongr)⟩
  unfold gameValue replay
  exact optionGetDWithInput ((fst _ _).comp hfold) (const false)

end Mem
