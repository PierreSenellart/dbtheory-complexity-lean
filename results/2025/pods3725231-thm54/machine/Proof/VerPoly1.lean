import Proof.Word
import Proof.HardPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-!
# The constants of the verifier in polynomial time
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

abbrev encAtom : ℕ × Cmp × ℕ × ℕ ↪ List Bool :=
  encPair encNat (encPair encCmp (encPair encNat encNat))

abbrev encAttr : ℕ × Cmp × ℤ × ℕ ↪ List Bool :=
  encPair encNat (encPair encCmp (encPair encIntBin encNat))

theorem encList_map_toCTok (l : List ClockTok) :
    encList encCTok (l.map toCTok) = encList encClockCondTokenEncoding l := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, encList_cons, encList_cons, ih, encCTok_toCTok]

theorem encList_map_toPTok (l : List PredTok) :
    encList encPTok (l.map toPTok) = encList encPredTokenEncoding l := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, encList_cons, encList_cons, ih, encPTok_toPTok]

theorem p_ctoks : ComputableInPolyTime ctoks encClockCond (encList encCTok) :=
  (ComputableInPolyTime.id' (encIn := encClockCond)).of_enc_eq fun γ => by
    rw [encClockCond_apply, ctoks, encList_map_toCTok]

theorem p_ptoks : ComputableInPolyTime ptoks encPred (encList encPTok) :=
  (ComputableInPolyTime.id' (encIn := encPred)).of_enc_eq fun P => by
    rw [encPred_apply, ptoks, encList_map_toPTok]

section Elim

variable {π : Type} {encP : π ↪ List Bool}

theorem p_ctokAtoms : ComputableInPolyTime (fun p : π × CTok => ctokAtoms p.2)
    (encPair encP encCTok) (encList encAtom) := by
  unfold ctokAtoms
  exact encCTok_elim_polyTime (g0 := fun _ => []) (g1 := fun q => [q.2]) (g2 := fun _ => [])
    (g3 := fun _ => []) (ComputableInPolyTime.const _) (by fun_prop)
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)

theorem p_ptokAttrs : ComputableInPolyTime (fun p : π × PTok => ptokAttrs p.2)
    (encPair encP encPTok) (encList encAttr) := by
  unfold ptokAttrs
  exact encPTok_elim_polyTime (g0 := fun _ => []) (g1 := fun _ => []) (g2 := fun q => [q.2])
    (g3 := fun _ => []) (g4 := fun _ => []) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _) (by fun_prop) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

theorem p_ptokTypes : ComputableInPolyTime (fun p : π × PTok => ptokTypes p.2)
    (encPair encP encPTok) (encList encNat) := by
  unfold ptokTypes
  exact encPTok_elim_polyTime (g0 := fun _ => []) (g1 := fun q => [q.2]) (g2 := fun _ => [])
    (g3 := fun _ => []) (g4 := fun _ => []) (ComputableInPolyTime.const _)
    (by fun_prop) (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

end Elim

/-! ### Lists of atoms -/

theorem gAtoms_eq (T : Instance) :
    gAtoms T = T.trans.flatMap fun τ => (ctoks τ.guard).flatMap ctokAtoms := by
  simp only [gAtoms, atoms_ctoks]

theorem aAtoms_eq (T : Instance) :
    aAtoms T = T.trans.flatMap fun τ => (ptoks τ.pred).flatMap ptokAttrs := by
  simp only [aAtoms, attrs_ptoks]

theorem tTypes_eq (T : Instance) :
    tTypes T = T.trans.flatMap fun τ => (ptoks τ.pred).flatMap ptokTypes := by
  simp only [tTypes, types_ptoks]

theorem p_trans : ComputableInPolyTime (fun T : Instance => T.trans) encInstance
    (encList encTransition) := by fun_prop

theorem p_guardAtoms : ComputableInPolyTime (fun p : Instance × Transition =>
    (ctoks p.2.guard).flatMap ctokAtoms) (encPair encInstance encTransition) (encList encAtom) := by
  have h1 : ComputableInPolyTime (fun p : Instance × Transition => ctoks p.2.guard)
      (encPair encInstance encTransition) (encList encCTok) :=
    p_ctoks.comp (by fun_prop)
  exact ComputableInPolyTime.flatMapWithInput h1 p_ctokAtoms

theorem p_predAttrs : ComputableInPolyTime (fun p : Instance × Transition =>
    (ptoks p.2.pred).flatMap ptokAttrs) (encPair encInstance encTransition) (encList encAttr) := by
  have h1 : ComputableInPolyTime (fun p : Instance × Transition => ptoks p.2.pred)
      (encPair encInstance encTransition) (encList encPTok) :=
    p_ptoks.comp (by fun_prop)
  exact ComputableInPolyTime.flatMapWithInput h1 p_ptokAttrs

theorem p_predTypes : ComputableInPolyTime (fun p : Instance × Transition =>
    (ptoks p.2.pred).flatMap ptokTypes) (encPair encInstance encTransition) (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : Instance × Transition => ptoks p.2.pred)
      (encPair encInstance encTransition) (encList encPTok) :=
    p_ptoks.comp (by fun_prop)
  exact ComputableInPolyTime.flatMapWithInput h1 p_ptokTypes

theorem p_gAtoms : ComputableInPolyTime gAtoms encInstance (encList encAtom) := by
  have := ComputableInPolyTime.flatMapWithInput
    (f := fun _ τ => (ctoks τ.guard).flatMap ctokAtoms) p_trans p_guardAtoms
  exact this.of_enc_eq fun T => by rw [gAtoms_eq]

theorem p_aAtoms : ComputableInPolyTime aAtoms encInstance (encList encAttr) := by
  have := ComputableInPolyTime.flatMapWithInput
    (f := fun _ τ => (ptoks τ.pred).flatMap ptokAttrs) p_trans p_predAttrs
  exact this.of_enc_eq fun T => by rw [aAtoms_eq]

theorem p_tTypes : ComputableInPolyTime tTypes encInstance (encList encNat) := by
  have := ComputableInPolyTime.flatMapWithInput
    (f := fun _ τ => (ptoks τ.pred).flatMap ptokTypes) p_trans p_predTypes
  exact this.of_enc_eq fun T => by rw [tTypes_eq]

/-! ### Numbers -/

theorem p_DD : ComputableInPolyTime DD encInstance encNat := by
  unfold DD
  have := p_gAtoms
  exact ComputableInPolyTime.binary_prod.comp (by fun_prop)

theorem p_KK : ComputableInPolyTime KK encInstance encNat := by
  unfold KK
  have := p_gAtoms
  have h1 := p_DD
  have h2 : ComputableInPolyTime (fun T => ((gAtoms T).map fun a => a.2.2.1).sum) encInstance
      encNat := ComputableInPolyTime.binary_sum.comp (by fun_prop)
  exact ComputableInPolyTime.binary_mul' h1 h2

theorem p_Dp : ComputableInPolyTime Dp encInstance encNat := by
  unfold Dp
  have := p_aAtoms
  exact ComputableInPolyTime.binary_prod.comp (by fun_prop)

theorem p_Cb : ComputableInPolyTime Cb encInstance encNat := by
  unfold Cb
  have := p_aAtoms
  have h : ComputableInPolyTime (fun p : Instance × (ℕ × Cmp × ℤ × ℕ) => p.2.2.2.1.natAbs)
      (encPair encInstance encAttr) encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (by fun_prop)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (f := fun _ a => a.2.2.1.natAbs) this h)

theorem p_slotNames : ComputableInPolyTime slotNames encInstance (encList encNat) := by
  unfold slotNames
  have := p_aAtoms
  fun_prop

theorem p_nS : ComputableInPolyTime nS encInstance encUnary := by
  unfold nS
  have := p_slotNames
  fun_prop

theorem p_numClocks : ComputableInPolyTime (fun T : Instance => T.numClocks) encInstance
    encUnary := by fun_prop

theorem p_nF : ComputableInPolyTime nF encInstance encUnary := by
  unfold nF
  have := p_nS
  fun_prop

theorem p_VB : ComputableInPolyTime VB encInstance encNat := by
  unfold VB
  have h1 := p_KK
  have h2 := p_tTypes
  have h3 := p_Dp
  have h4 := p_Cb
  have h5 : ComputableInPolyTime (fun T : Instance => T.numStates) encInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have h6 : ComputableInPolyTime (fun T : Instance => T.trans.length) encInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have h7 : ComputableInPolyTime (fun T : Instance => T.numClocks) encInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp p_numClocks
  have h8 : ComputableInPolyTime (fun T : Instance => (tTypes T).sum) encInstance encNat :=
    ComputableInPolyTime.binary_sum.comp h2
  have c1 : ComputableInPolyTime (fun _ : Instance => (1 : ℕ)) encInstance encNat :=
    ComputableInPolyTime.const _
  have c2 : ComputableInPolyTime (fun _ : Instance => (2 : ℕ)) encInstance encNat :=
    ComputableInPolyTime.const _
  have hN1 := ComputableInPolyTime.binary_add' h7 c1
  have hK2 := ComputableInPolyTime.binary_add' h1 c2
  have hK1 := ComputableInPolyTime.binary_add' h1 c1
  have hC1 := ComputableInPolyTime.binary_add' h4 c1
  have t1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' c2 hN1) hK2
  have t2 := ComputableInPolyTime.binary_add' h8 c1
  have t3 := ComputableInPolyTime.binary_mul' hK1 hN1
  have t4 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' c2 h3) hC1
  have t5 := ComputableInPolyTime.binary_mul' c2 h3
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' h5 h6) t1) t2) t3) t4) t5) c2

theorem p_gB : ComputableInPolyTime gB encInstance encUnary := by
  unfold gB
  have h := p_VB
  have : ComputableInPolyTime (fun T : Instance => (VB T).bits) encInstance encBits :=
    h.of_enc_eq fun _ => rfl
  have h2 := ComputableInPolyTime.length_bits_comp this
  exact h2.of_enc_eq fun T => by rw [Nat.size_eq_bits_len]

theorem p_nW : ComputableInPolyTime nW encInstance encUnary := by
  unfold nW
  have := p_nF
  have := p_gB
  fun_prop

end Memb
