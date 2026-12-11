import Spec
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Tactic.PolyTime

/-!
# The NP verifier

A certificate is a pair `(D, w)` of a positive natural number and a list of integers, standing for
the rational vector `ȳ = w / D`. The verifier checks that the instance is well formed with
disjoint `S⁺`, `S⁻`, that `D` clears every denominator of the instance, and then compares the
`ℓ₁` distances, all multiplied by `D`, as integers.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

/-- The data of an instance. -/
abbrev Data : Type := Spec.Data

/-- The encoding of the data with the vector encodings unfolded. -/
abbrev encData' : Data ↪ List Bool :=
  encPair (encList (encList encRat)) (encPair (encList (encList encRat))
    (encPair (encList encRat) encRat))

/-- Certificates: a common denominator and the numerators. -/
abbrev Cert : Type := ℕ × List ℤ

/-- Encoding of certificates. -/
abbrev encCert : Cert ↪ List Bool := encPair encNat (encList encIntBin)

/-- `D * q` as an integer (exact when `D * q` is an integer). -/
def cl (D : ℕ) (q : ℚ) : ℤ := ((D : ℚ) * q).num

/-- `D * q` is an integer. -/
def intOK (D : ℕ) (q : ℚ) : Bool := decide (((D : ℚ) * q).den = 1)

/-- The scaled `ℓ₁` distance between `w / D` and `v`. -/
def dist (D : ℕ) (w : List ℤ) (v : List ℚ) : ℕ :=
  ((w.zip v).map (fun p => (p.1 - cl D p.2).natAbs)).sum

/-- The `k`-NN classification (for `k + 1` distinct points) of `w / D`: some negative point is
at least as far as every positive point. -/
def F (Spos Sneg : List (List ℚ)) (D : ℕ) (w : List ℤ) : Bool :=
  Sneg.any (fun q => Spos.all (fun p => decide (dist D w p ≤ dist D w q)))

/-- Well-formedness test, with disjointness. -/
def wfB (k : ℕ) (d : Data) : Bool :=
  decide (0 < d.2.2.1.length) &&
  (d.1.all (fun v => decide (v.length = d.2.2.1.length)) &&
  (d.2.1.all (fun v => decide (v.length = d.2.2.1.length)) &&
  (decide d.1.Nodup &&
  (decide d.2.1.Nodup &&
  (decide (d.1.length = (k + 1) / 2) &&
  (decide (d.2.1.length = (k + 1) / 2) &&
  (d.1.all (fun v => !(d.2.1.any (fun u => decide (u = v)))) &&
  decide (0 < d.2.2.2))))))))

/-- Every number of the instance becomes an integer when multiplied by `D`. -/
def denOK (d : Data) (D : ℕ) : Bool :=
  d.1.all (fun v => v.all (intOK D)) &&
  (d.2.1.all (fun v => v.all (intOK D)) &&
  (d.2.2.1.all (intOK D) && intOK D d.2.2.2))

/-- The check of the verifier. -/
def check (k : ℕ) (a : Data × Cert) : Bool :=
  wfB k a.1 &&
  (decide (0 < a.2.1) &&
  (decide (a.2.2.length = a.1.2.2.1.length) &&
  (denOK a.1 a.2.1 &&
  (decide ((dist a.2.1 a.2.2 a.1.2.2.1 : ℤ) ≤ cl a.2.1 a.1.2.2.2) &&
  (F a.1.1 a.1.2.1 a.2.1 (a.1.2.2.1.map (cl a.2.1)) !=
    F a.1.1 a.1.2.1 a.2.1 a.2.2)))))

/-! ### Polynomial time -/

theorem cl_poly : ComputableInPolyTime (fun p : ℕ × ℚ => cl p.1 p.2)
    (encPair encNat encRat) encIntBin :=
  rat_num.comp (rat_mul' (rat_intCast.comp (intBin_natCast.comp (fst encNat encRat)))
    (snd encNat encRat))

theorem cl_poly' {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {q : γ → ℚ}
    (hD : ComputableInPolyTime D enc encNat) (hq : ComputableInPolyTime q enc encRat) :
    ComputableInPolyTime (fun x => cl (D x) (q x)) enc encIntBin :=
  cl_poly.comp' (g := fun x => (D x, q x)) (hD.prod hq)

theorem intOK_poly' {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {q : γ → ℚ}
    (hD : ComputableInPolyTime D enc encNat) (hq : ComputableInPolyTime q enc encRat) :
    ComputableInPolyTime (fun x => intOK (D x) (q x)) enc encBool := by
  unfold intOK
  have h : ComputableInPolyTime (fun x => ((D x : ℚ) * q x).den) enc encNat :=
    rat_den.comp (rat_mul' (rat_intCast.comp (intBin_natCast.comp hD)) hq)
  exact decide_eq' h (const 1)

theorem dist_poly : ComputableInPolyTime (fun p : (ℕ × List ℤ) × List ℚ => dist p.1.1 p.1.2 p.2)
    (encPair (encPair encNat (encList encIntBin)) (encList encRat)) encNat := by
  unfold dist
  have hz : ComputableInPolyTime (fun p : (ℕ × List ℤ) × List ℚ => p.1.2.zip p.2)
      (encPair (encPair encNat (encList encIntBin)) (encList encRat))
      (encList (encPair encIntBin encRat)) := by
    have : ComputableInPolyTime (fun p : (ℕ × List ℤ) × List ℚ => (p.1.2, p.2))
      (encPair (encPair encNat (encList encIntBin)) (encList encRat))
      (encPair (encList encIntBin) (encList encRat)) := by fun_prop
    exact (zip encIntBin encRat).comp' this
  refine binary_sum.comp' (mapWithInput hz ?_)
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℚ) × (ℤ × ℚ) => q.2.1 - cl q.1.1.1 q.2.2)
      (encPair (encPair (encPair encNat (encList encIntBin)) (encList encRat))
        (encPair encIntBin encRat)) encIntBin :=
    intBin_sub' (by fun_prop) (cl_poly' (by fun_prop) (by fun_prop))
  exact intBin_natAbs.comp' h1

theorem dist_poly' {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {w : γ → List ℤ}
    {v : γ → List ℚ}
    (hD : ComputableInPolyTime D enc encNat) (hw : ComputableInPolyTime w enc (encList encIntBin))
    (hv : ComputableInPolyTime v enc (encList encRat)) :
    ComputableInPolyTime (fun x => dist (D x) (w x) (v x)) enc encNat :=
  dist_poly.comp' (g := fun x => ((D x, w x), v x)) ((hD.prod hw).prod hv)

theorem F_poly' {γ : Type} {enc : γ ↪ List Bool} {Sp Sn : γ → List (List ℚ)} {D : γ → ℕ}
    {w : γ → List ℤ}
    (hSp : ComputableInPolyTime Sp enc (encList (encList encRat)))
    (hSn : ComputableInPolyTime Sn enc (encList (encList encRat)))
    (hD : ComputableInPolyTime D enc encNat) (hw : ComputableInPolyTime w enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => F (Sp x) (Sn x) (D x) (w x)) enc encBool := by
  unfold F
  refine anyWithInput hSn ?_
  refine allWithInput (hSp.comp' (fst _ _)) ?_
  refine binary_le' ?_ ?_
  · exact dist_poly' (hD.comp' ((fst _ _).comp' (fst _ _))) (hw.comp' ((fst _ _).comp' (fst _ _)))
      (snd _ _)
  · exact dist_poly' (hD.comp' ((fst _ _).comp' (fst _ _))) (hw.comp' ((fst _ _).comp' (fst _ _)))
      ((snd _ _).comp' (fst _ _))

theorem wfB_poly (k : ℕ) : ComputableInPolyTime (wfB k) encData' encBool := by
  unfold wfB
  have hSp : ComputableInPolyTime (fun d : Data => d.1) encData' (encList (encList encRat)) := by
    fun_prop
  have hSn : ComputableInPolyTime (fun d : Data => d.2.1) encData' (encList (encList encRat)) := by
    fun_prop
  have hx : ComputableInPolyTime (fun d : Data => d.2.2.1) encData' (encList encRat) := by
    fun_prop
  have hl : ComputableInPolyTime (fun d : Data => d.2.2.2) encData' encRat := by
    fun_prop
  have hxlen : ComputableInPolyTime (fun d : Data => d.2.2.1.length) encData' encUnary :=
    (length encRat).comp' hx
  refine bool_and' ?_ (bool_and' ?_ (bool_and' ?_ (bool_and' ?_ (bool_and' ?_
    (bool_and' ?_ (bool_and' ?_ (bool_and' ?_ ?_)))))))
  · exact unary_lt' (const 0) hxlen
  · refine allWithInput hSp ?_
    exact decide_eq' ((length encRat).comp' (snd _ _)) (hxlen.comp' (fst _ _))
  · refine allWithInput hSn ?_
    exact decide_eq' ((length encRat).comp' (snd _ _)) (hxlen.comp' (fst _ _))
  · exact decide_nodup hSp
  · exact decide_nodup hSn
  · exact decide_eq' ((length (encList encRat)).comp' hSp) (const _)
  · exact decide_eq' ((length (encList encRat)).comp' hSn) (const _)
  · refine allWithInput hSp ?_
    refine bool_not.comp' ?_
    refine anyWithInput (hSn.comp' (fst _ _)) ?_
    exact decide_eq' (snd _ _) ((snd _ _).comp' (fst _ _))
  · exact rat_lt' (const 0) hl

theorem denOK_poly : ComputableInPolyTime (fun a : Data × Cert => denOK a.1 a.2.1)
    (encPair encData' encCert) encBool := by
  unfold denOK
  have hD : ComputableInPolyTime (fun a : Data × Cert => a.2.1) (encPair encData' encCert) encNat :=
    by fun_prop
  refine bool_and' ?_ (bool_and' ?_ (bool_and' ?_ ?_))
  · refine allWithInput (by fun_prop) ?_
    refine allWithInput (snd _ _) ?_
    exact intOK_poly' (hD.comp' ((fst _ _).comp' (fst _ _))) (snd _ _)
  · refine allWithInput (by fun_prop) ?_
    refine allWithInput (snd _ _) ?_
    exact intOK_poly' (hD.comp' ((fst _ _).comp' (fst _ _))) (snd _ _)
  · refine allWithInput (by fun_prop) ?_
    exact intOK_poly' (hD.comp' (fst _ _)) (snd _ _)
  · exact intOK_poly' hD (by fun_prop)

theorem check_poly (k : ℕ) : ComputableInPolyTime (check k) (encPair encData' encCert) encBool := by
  unfold check
  have hD : ComputableInPolyTime (fun a : Data × Cert => a.2.1) (encPair encData' encCert) encNat :=
    by fun_prop
  have hw : ComputableInPolyTime (fun a : Data × Cert => a.2.2) (encPair encData' encCert)
      (encList encIntBin) := by fun_prop
  have hSp : ComputableInPolyTime (fun a : Data × Cert => a.1.1) (encPair encData' encCert)
      (encList (encList encRat)) := by fun_prop
  have hSn : ComputableInPolyTime (fun a : Data × Cert => a.1.2.1) (encPair encData' encCert)
      (encList (encList encRat)) := by fun_prop
  have hx : ComputableInPolyTime (fun a : Data × Cert => a.1.2.2.1) (encPair encData' encCert)
      (encList encRat) := by fun_prop
  have hl : ComputableInPolyTime (fun a : Data × Cert => a.1.2.2.2) (encPair encData' encCert)
      encRat := by fun_prop
  refine bool_and' ((wfB_poly k).comp' (fst _ _)) (bool_and' ?_ (bool_and' ?_ (bool_and' denOK_poly
    (bool_and' ?_ ?_))))
  · exact binary_lt' (const 0) hD
  · exact decide_eq' ((length encIntBin).comp' hw) ((length encRat).comp' hx)
  · exact intBin_le' (intBin_natCast.comp' (dist_poly' hD hw hx)) (cl_poly' hD hl)
  · refine bne (F_poly' hSp hSn hD ?_) (F_poly' hSp hSn hD hw)
    refine mapWithInput hx ?_
    exact cl_poly' (hD.comp' (fst _ _)) (snd _ _)

end Proof

namespace Proof
open Cslib.Complexity

/-- The check on instances. -/
def checkI (k : ℕ) (a : Problem.Instance × Cert) : Bool := check k (Spec.toData a.1, a.2)

theorem checkI_poly (k : ℕ) :
    ComputableInPolyTime (checkI k) (encPair Spec.enc encCert) encBool := by
  have h : ComputableInPolyTime (fun a : Problem.Instance × Cert => (Spec.toData a.1, a.2))
      (encPair Spec.enc encCert) (encPair encData' encCert) :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  exact (check_poly k).comp' h

/-- The certificate decoder. -/
def certDecoder : Decoder encCert := Decoder.nat.pair (Decoder.list Decoder.intBin)

end Proof
