import Proof.VerPoly5

/-!
# The edge test in polynomial time: the region check and the edge
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

section Compose

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem c_memZ {Z : γ → Finset ℕ} {z : γ → ℕ} (hZ : ComputableInPolyTime Z encIn encFinsetNat)
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun x => memZ (Z x) (z x)) encIn encBool := by
  unfold memZ
  have hs : ComputableInPolyTime (fun x => (Z x).sort (· ≤ ·)) encIn (encList encNat) :=
    hZ.of_enc_eq fun _ => rfl
  apply ComputableInPolyTime.anyWithInput hs
  exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
    (hz.comp (ComputableInPolyTime.fst _ _))

/-- The pieces of the region check, for a clock `z` in unary. -/
theorem c_rrPieces {N K : γ → ℕ} {Z : γ → Finset ℕ} {u v : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hK : ComputableInPolyTime K encIn encNat)
    (hZ : ComputableInPolyTime Z encIn encFinsetNat)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat)) :
    ComputableInPolyTime (fun p : γ × ℕ => memZ (Z p.1) p.2 || cdefB (N p.1) (u p.1) p.2)
      (encPair encIn encUnary) encBool ∧
    ComputableInPolyTime (fun p : γ × ℕ => fld (v p.1) (7 + 2 * p.2) != 0)
      (encPair encIn encUnary) encBool ∧
    ComputableInPolyTime (fun p : γ × ℕ =>
      if memZ (Z p.1) p.2 then 0 else avalB (u p.1) (v p.1) p.2) (encPair encIn encUnary) encNat ∧
    ComputableInPolyTime (fun p : γ × ℕ => 2 * fld (v p.1) (8 + 2 * p.2))
      (encPair encIn encUnary) encNat := by
  have hq : ComputableInPolyTime (fun p : γ × ℕ => p.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have hzb : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hm := c_memZ (hZ.comp hq) hzb
  have hc := c_cdefB (hN.comp hq) (hu.comp hq) hzb
  have hv' : ComputableInPolyTime (fun p : γ × ℕ => v p.1) (encPair encIn encUnary)
      (encList encNat) := hv.comp hq
  have h7 := c_fld_bin hv' (show ComputableInPolyTime (fun p : γ × ℕ => 7 + 2 * p.2)
    (encPair encIn encUnary) encNat by fun_prop)
  have h8 := c_fld_bin hv' (show ComputableInPolyTime (fun p : γ × ℕ => 8 + 2 * p.2)
    (encPair encIn encUnary) encNat by fun_prop)
  have ha := c_avalB (hu.comp hq) hv' hzb
  refine ⟨ComputableInPolyTime.bool_or.comp (hm.prod hc), ?_, ?_, ?_⟩
  · have := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.beq h7 (ComputableInPolyTime.const (0 : ℕ)))
    simpa only [bne, Function.comp_def] using this
  · exact ComputableInPolyTime.ite hm (ComputableInPolyTime.const _) ha
  · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const _) h8

theorem c_rrCore {N K : γ → ℕ} {dx dy : γ → ℕ → Bool} {xa ya : γ → ℕ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hK : ComputableInPolyTime K encIn encNat)
    (hdx : ComputableInPolyTime (fun p : γ × ℕ => dx p.1 p.2) (encPair encIn encUnary) encBool)
    (hdy : ComputableInPolyTime (fun p : γ × ℕ => dy p.1 p.2) (encPair encIn encUnary) encBool)
    (hxa : ComputableInPolyTime (fun p : γ × ℕ => xa p.1 p.2) (encPair encIn encUnary) encNat)
    (hya : ComputableInPolyTime (fun p : γ × ℕ => ya p.1 p.2) (encPair encIn encUnary) encNat) :
    ComputableInPolyTime (fun x => rrCore (N x) (K x) (2 * (N x + 1)) (dx x) (dy x) (xa x) (ya x))
      encIn encBool := by
  unfold rrCore
  have hR : ComputableInPolyTime (fun x => List.range (N x)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hN
  -- the first part
  have hq : ComputableInPolyTime (fun p : γ × ℕ => p.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have hU : ComputableInPolyTime (fun p : γ × ℕ => 2 * (N p.1 + 1)) (encPair encIn encUnary)
      encNat := ComputableInPolyTime.unary_to_binary.comp (by
        have := hN.comp hq; fun_prop)
  have hKU : ComputableInPolyTime (fun p : γ × ℕ => K p.1 * (2 * (N p.1 + 1)))
      (encPair encIn encUnary) encNat := ComputableInPolyTime.binary_mul' (hK.comp hq) hU
  have hP1 : ComputableInPolyTime (fun p : γ × ℕ =>
      (dx p.1 p.2 == dy p.1 p.2) && (!(dx p.1 p.2 && dy p.1 p.2) ||
        ((decide (K p.1 * (2 * (N p.1 + 1)) < xa p.1 p.2) ==
            decide (K p.1 * (2 * (N p.1 + 1)) < ya p.1 p.2)) &&
          (!decide (xa p.1 p.2 ≤ K p.1 * (2 * (N p.1 + 1))) ||
            ((xa p.1 p.2 / (2 * (N p.1 + 1)) == ya p.1 p.2 / (2 * (N p.1 + 1))) &&
              ((xa p.1 p.2 % (2 * (N p.1 + 1)) == 0) ==
                (ya p.1 p.2 % (2 * (N p.1 + 1)) == 0)))))))
      (encPair encIn encUnary) encBool := by
    have l1 := ComputableInPolyTime.binary_lt' hKU hxa
    have l2 := ComputableInPolyTime.binary_lt' hKU hya
    have l3 := ComputableInPolyTime.binary_le' hxa hKU
    have d1 := ComputableInPolyTime.binary_div.comp (hxa.prod hU)
    have d2 := ComputableInPolyTime.binary_div.comp (hya.prod hU)
    have m1 := ComputableInPolyTime.binary_mod.comp (hxa.prod hU)
    have m2 := ComputableInPolyTime.binary_mod.comp (hya.prod hU)
    have e1 := ComputableInPolyTime.beq m1 (ComputableInPolyTime.const (0 : ℕ))
    have e2 := ComputableInPolyTime.beq m2 (ComputableInPolyTime.const (0 : ℕ))
    have e3 := ComputableInPolyTime.beq d1 d2
    have b1 := ComputableInPolyTime.beq hdx hdy
    have b2 := ComputableInPolyTime.beq l1 l2
    have b3 := ComputableInPolyTime.beq e1 e2
    have a1 := ComputableInPolyTime.bool_and.comp (e3.prod b3)
    have o1 := ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_not.comp l3).prod a1)
    have a2 := ComputableInPolyTime.bool_and.comp (b2.prod o1)
    have a3 := ComputableInPolyTime.bool_and.comp (hdx.prod hdy)
    have o2 := ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_not.comp a3).prod a2)
    have a4 := ComputableInPolyTime.bool_and.comp (b1.prod o2)
    simpa only [Function.comp_def] using a4
  have h1 : ComputableInPolyTime (fun x => (List.range (N x)).all fun z =>
      (dx x z == dy x z) && (!(dx x z && dy x z) ||
        ((decide (K x * (2 * (N x + 1)) < xa x z) ==
            decide (K x * (2 * (N x + 1)) < ya x z)) &&
          (!decide (xa x z ≤ K x * (2 * (N x + 1))) ||
            ((xa x z / (2 * (N x + 1)) == ya x z / (2 * (N x + 1))) &&
              ((xa x z % (2 * (N x + 1)) == 0) ==
                (ya x z % (2 * (N x + 1)) == 0))))))) encIn encBool :=
    ComputableInPolyTime.allWithInput hR hP1
  -- the second part
  have hq2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encIn encUnary) encUnary) encIn :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => (p.1.1, p.1.2))
      (encPair (encPair encIn encUnary) encUnary) (encPair encIn encUnary) :=
    ComputableInPolyTime.fst _ _
  have hz' : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => (p.1.1, p.2))
      (encPair (encPair encIn encUnary) encUnary) (encPair encIn encUnary) :=
    hq2.prod (ComputableInPolyTime.snd _ _)
  have hU2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => 2 * (N p.1.1 + 1))
      (encPair (encPair encIn encUnary) encUnary) encNat := hU.comp hz
  have hKU2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => K p.1.1 * (2 * (N p.1.1 + 1)))
      (encPair (encPair encIn encUnary) encUnary) encNat := hKU.comp hz
  have hP2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      !(dx p.1.1 p.1.2 && dx p.1.1 p.2 && dy p.1.1 p.1.2 && dy p.1.1 p.2 &&
          decide (xa p.1.1 p.1.2 ≤ K p.1.1 * (2 * (N p.1.1 + 1))) &&
          decide (xa p.1.1 p.2 ≤ K p.1.1 * (2 * (N p.1.1 + 1)))) ||
        (decide (xa p.1.1 p.1.2 % (2 * (N p.1.1 + 1)) ≤ xa p.1.1 p.2 % (2 * (N p.1.1 + 1))) ==
          decide (ya p.1.1 p.1.2 % (2 * (N p.1.1 + 1)) ≤ ya p.1.1 p.2 % (2 * (N p.1.1 + 1)))))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have x1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => xa p.1.1 p.1.2) _ encNat :=
      hxa.comp hz
    have x2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => xa p.1.1 p.2) _ encNat :=
      hxa.comp hz'
    have y1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => ya p.1.1 p.1.2) _ encNat :=
      hya.comp hz
    have y2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => ya p.1.1 p.2) _ encNat :=
      hya.comp hz'
    have dx1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => dx p.1.1 p.1.2) _ encBool :=
      hdx.comp hz
    have dx2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => dx p.1.1 p.2) _ encBool :=
      hdx.comp hz'
    have dy1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => dy p.1.1 p.1.2) _ encBool :=
      hdy.comp hz
    have dy2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => dy p.1.1 p.2) _ encBool :=
      hdy.comp hz'
    have l1 := ComputableInPolyTime.binary_le' x1 hKU2
    have l2 := ComputableInPolyTime.binary_le' x2 hKU2
    have m1 := ComputableInPolyTime.binary_mod.comp (x1.prod hU2)
    have m2 := ComputableInPolyTime.binary_mod.comp (x2.prod hU2)
    have n1 := ComputableInPolyTime.binary_mod.comp (y1.prod hU2)
    have n2 := ComputableInPolyTime.binary_mod.comp (y2.prod hU2)
    have c1 := ComputableInPolyTime.binary_le' m1 m2
    have c2 := ComputableInPolyTime.binary_le' n1 n2
    have e := ComputableInPolyTime.beq c1 c2
    have a := ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (dx1.prod dx2)).prod dy1)).prod dy2)).prod l1)).prod
      l2)
    have o := ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_not.comp a).prod e)
    simpa only [Function.comp_def] using o
  have hR2 : ComputableInPolyTime (fun p : γ × ℕ => List.range (N p.1)) (encPair encIn encUnary)
      (encList encUnary) := ComputableInPolyTime.range.comp (hN.comp hq)
  have hin : ComputableInPolyTime (fun p : γ × ℕ => (List.range (N p.1)).all fun z' =>
      !(dx p.1 p.2 && dx p.1 z' && dy p.1 p.2 && dy p.1 z' &&
          decide (xa p.1 p.2 ≤ K p.1 * (2 * (N p.1 + 1))) &&
          decide (xa p.1 z' ≤ K p.1 * (2 * (N p.1 + 1)))) ||
        (decide (xa p.1 p.2 % (2 * (N p.1 + 1)) ≤ xa p.1 z' % (2 * (N p.1 + 1))) ==
          decide (ya p.1 p.2 % (2 * (N p.1 + 1)) ≤ ya p.1 z' % (2 * (N p.1 + 1)))))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.allWithInput hR2 hP2
  have h2 : ComputableInPolyTime (fun x => (List.range (N x)).all fun z =>
      (List.range (N x)).all fun z' =>
        !(dx x z && dx x z' && dy x z && dy x z' &&
          decide (xa x z ≤ K x * (2 * (N x + 1))) &&
          decide (xa x z' ≤ K x * (2 * (N x + 1)))) ||
        (decide (xa x z % (2 * (N x + 1)) ≤ xa x z' % (2 * (N x + 1))) ==
          decide (ya x z % (2 * (N x + 1)) ≤ ya x z' % (2 * (N x + 1))))) encIn encBool :=
    ComputableInPolyTime.allWithInput hR hin
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

theorem c_rrB {N K : γ → ℕ} {Z : γ → Finset ℕ} {u v : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hK : ComputableInPolyTime K encIn encNat)
    (hZ : ComputableInPolyTime Z encIn encFinsetNat)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat)) :
    ComputableInPolyTime (fun x => rrB (N x) (K x) (Z x) (u x) (v x)) encIn encBool := by
  unfold rrB
  obtain ⟨h1, h2, h3, h4⟩ := c_rrPieces hN hK hZ hu hv
  exact c_rrCore (dx := fun x z => memZ (Z x) z || cdefB (N x) (u x) z)
    (dy := fun x z => fld (v x) (7 + 2 * z) != 0)
    (xa := fun x z => if memZ (Z x) z then 0 else avalB (u x) (v x) z)
    (ya := fun x z => 2 * fld (v x) (8 + 2 * z)) hN hK h1 h2 h3 h4

end Compose

end Memb
