import Proof.VerPoly3

/-!
# The edge test in polynomial time: arithmetic components
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

theorem p_cmpN : ComputableInPolyTime (fun p : (ℕ × ℕ) × Cmp => cmpN p.2 p.1.1 p.1.2)
    (encPair (encPair encNat encNat) encCmp) encBool := by
  unfold cmpN
  have g1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => q.1.1)
      (encPair (encPair encNat encNat) encUnit) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have g2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => q.1.2)
      (encPair (encPair encNat encNat) encUnit) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => decide (q.1.1 = q.1.2))
      (encPair (encPair encNat encNat) encUnit) encBool := ComputableInPolyTime.decide_eq' g1 g2
  have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => decide (q.1.1 < q.1.2))
      (encPair (encPair encNat encNat) encUnit) encBool := ComputableInPolyTime.binary_lt' g1 g2
  have h2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => decide (q.1.1 ≤ q.1.2))
      (encPair (encPair encNat encNat) encUnit) encBool := ComputableInPolyTime.binary_le' g1 g2
  have h3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => decide (q.1.1 ≥ q.1.2))
      (encPair (encPair encNat encNat) encUnit) encBool := ComputableInPolyTime.binary_le' g2 g1
  have h4 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Unit => decide (q.1.1 > q.1.2))
      (encPair (encPair encNat encNat) encUnit) encBool := ComputableInPolyTime.binary_lt' g2 g1
  exact encCmp_elim_polyTime h0 h1 h2 h3 h4

theorem p_cmpZ : ComputableInPolyTime (fun p : (ℤ × ℤ) × Cmp => cmpZ p.2 p.1.1 p.1.2)
    (encPair (encPair encIntBin encIntBin) encCmp) encBool := by
  unfold cmpZ
  have g1 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => q.1.1)
      (encPair (encPair encIntBin encIntBin) encUnit) encIntBin :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have g2 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => q.1.2)
      (encPair (encPair encIntBin encIntBin) encUnit) encIntBin :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h0 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => decide (q.1.1 = q.1.2))
      (encPair (encPair encIntBin encIntBin) encUnit) encBool := ComputableInPolyTime.decide_eq' g1 g2
  have h1 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => decide (q.1.1 < q.1.2))
      (encPair (encPair encIntBin encIntBin) encUnit) encBool := ComputableInPolyTime.intBin_lt' g1 g2
  have h2 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => decide (q.1.1 ≤ q.1.2))
      (encPair (encPair encIntBin encIntBin) encUnit) encBool := ComputableInPolyTime.intBin_le' g1 g2
  have h3 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => decide (q.1.1 ≥ q.1.2))
      (encPair (encPair encIntBin encIntBin) encUnit) encBool := ComputableInPolyTime.intBin_le' g2 g1
  have h4 : ComputableInPolyTime (fun q : (ℤ × ℤ) × Unit => decide (q.1.1 > q.1.2))
      (encPair (encPair encIntBin encIntBin) encUnit) encBool := ComputableInPolyTime.intBin_lt' g2 g1
  exact encCmp_elim_polyTime h0 h1 h2 h3 h4

section Compose

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem c_cmpN {op : γ → Cmp} {x y : γ → ℕ} (hop : ComputableInPolyTime op encIn encCmp)
    (hx : ComputableInPolyTime x encIn encNat) (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun a => cmpN (op a) (x a) (y a)) encIn encBool :=
  p_cmpN.comp ((hx.prod hy).prod hop)

@[fun_prop]
theorem c_cmpZ {op : γ → Cmp} {x y : γ → ℤ} (hop : ComputableInPolyTime op encIn encCmp)
    (hx : ComputableInPolyTime x encIn encIntBin) (hy : ComputableInPolyTime y encIn encIntBin) :
    ComputableInPolyTime (fun a => cmpZ (op a) (x a) (y a)) encIn encBool :=
  p_cmpZ.comp ((hx.prod hy).prod hop)

@[fun_prop]
theorem c_fld_bin {u : γ → List ℕ} {i : γ → ℕ} (hu : ComputableInPolyTime u encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => fld (u a) (i a)) encIn encNat := by
  unfold fld; exact ComputableInPolyTime.listGetD_binary 0 hu hi

theorem c_fld_un {u : γ → List ℕ} {i : γ → ℕ} (hu : ComputableInPolyTime u encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => fld (u a) (i a)) encIn encNat := by
  unfold fld; exact ComputableInPolyTime.listGetDWithInput hu hi 0

@[fun_prop]
theorem c_cdefB {N : γ → ℕ} {u : γ → List ℕ} {z : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hu : ComputableInPolyTime u encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun a => cdefB (N a) (u a) (z a)) encIn encBool := by
  unfold cdefB
  have hN' := ComputableInPolyTime.unary_to_binary.comp hN
  have hf := c_fld_bin hu (show ComputableInPolyTime (fun a => 7 + 2 * z a) encIn encNat by
    fun_prop)
  fun_prop

@[fun_prop]
theorem c_avalB {u v : γ → List ℕ} {z : γ → ℕ}
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun a => avalB (u a) (v a) (z a)) encIn encNat := by
  unfold avalB
  have h1 := c_fld_bin hu (show ComputableInPolyTime (fun a => 8 + 2 * z a) encIn encNat by
    fun_prop)
  have h2 := c_fld_bin hv (show ComputableInPolyTime (fun _ => 5) encIn encNat from
    ComputableInPolyTime.const _)
  fun_prop

@[fun_prop]
theorem c_atomB {N D : γ → ℕ} {u v : γ → List ℕ} {a : γ → ℕ × Cmp × ℕ × ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hD : ComputableInPolyTime D encIn encNat)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encAtom) :
    ComputableInPolyTime (fun x => atomB (N x) (D x) (u x) (v x) (a x)) encIn encBool := by
  unfold atomB
  have hN' := ComputableInPolyTime.unary_to_binary.comp hN
  have h1 : ComputableInPolyTime (fun x => (a x).1) encIn encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun x => (a x).2.1) encIn encCmp := by fun_prop
  have h3 : ComputableInPolyTime (fun x => (a x).2.2.1) encIn encNat := by fun_prop
  have h4 : ComputableInPolyTime (fun x => (a x).2.2.2) encIn encNat := by fun_prop
  have hc := c_cdefB hN hu h1
  have hav := c_avalB hu hv h1
  fun_prop

end Compose

end Memb
