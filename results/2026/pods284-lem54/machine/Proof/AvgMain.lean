import Proof.AvgPost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Hardness for `Avg ∘ τ_ReLU ∘ Q_xyy`

Polynomially many queries: the instances `IA (A, s)` for `s ≤ T A`, followed by solving the
Hilbert-type system.
-/

namespace Proof

open Problem Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity
  Cslib.LinearAlgebra

namespace PT

variable {γ : Type} {encγ : γ ↪ List Bool}

theorem IA : ComputableInPolyTime Proof.IA (encPair encTable encUnary) Spec.enc := by
  have hA := fst encTable encUnary
  have h := PT.inst false (A := fun p : List (List Bool) × ℕ => p.1)
    (K := fun p => (edgesF p.1).card + 1) (Z := fun _ => 1) (oP := fun _ => 0)
    (oN := fun p => p.2) hA (unary_add' (numEdges hA) (const 1)) (const _) (const _)
    (snd _ _)
  exact h

theorem Lq {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => Proof.Lq (A x)) encγ encUnary := by
  unfold Proof.Lq T
  exact unary_add' (unary_add' (unary_mul' (unary_add' (numEdges hA) (const 1))
    (unary_mul' (const 2) (lenT hA))) (numEdges hA)) (const 1)

theorem Bq {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => Proof.Bq (A x)) encγ encUnary := by
  unfold Proof.Bq kA
  have hm := numEdges hA
  have hL := Lq hA
  exact unary_add' (unary_mul' (const 2) (unary_add' (unary_add' (unary_add' (unary_add' hm hL)
    (unary_mul' (unary_add' hm (const 1)) (unary_add' hm (const 1))))
    (unary_mul' (unary_mul' (const 2) hL) hL)) (const 3))) (const 2)

theorem tstar {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => Proof.tstar (A x)) encγ encUnary := by
  unfold Proof.tstar
  exact unary_add' (unary_mul' (unary_add' (numEdges hA) (const 1))
    (unary_mul' (const 2) (lenT hA))) (lenT hA)

theorem rowsH {L : γ → ℕ} (hL : ComputableInPolyTime L encγ encUnary) :
    ComputableInPolyTime (fun x => Proof.rowsH (L x)) encγ (encList (encList encRat)) := by
  unfold Proof.rowsH
  have hentry : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => 4 / ((q.1.2 : ℚ) + 1 + (q.2 : ℚ)))
      (encPair (encPair encγ encUnary) encUnary) encRat := by
    have hs : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.2)
        (encPair (encPair encγ encUnary) encUnary) encUnary :=
      (fst (encPair encγ encUnary) encUnary).snd'
    have ht : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.2)
        (encPair (encPair encγ encUnary) encUnary) encUnary :=
      snd (encPair encγ encUnary) encUnary
    have h := rat_div' (const (4 : ℚ)) (natRat.comp (u2b (unary_add' (unary_add' hs
      (const 1)) ht)))
    refine h.of_enc_eq fun q => ?_
    congr 2; simp only [Function.comp_apply]; push_cast; ring
  have hinner : ComputableInPolyTime
      (fun p : γ × ℕ => (List.range (L p.1)).map fun t : ℕ => 4 / ((p.2 : ℚ) + 1 + (t : ℚ)))
      (encPair encγ encUnary) (encList encRat) :=
    mapWithInput (f := fun (p : γ × ℕ) (t : ℕ) => 4 / ((p.2 : ℚ) + 1 + (t : ℚ)))
      (unary_range' (hL.comp (fst _ _))) hentry
  exact mapWithInput (f := fun (x : γ) (s : ℕ) => (List.range (L x)).map fun t : ℕ =>
    4 / ((s : ℚ) + 1 + (t : ℚ))) (unary_range' hL) hinner

theorem postA : ComputableInPolyTime Proof.postA (encPair encTable encBits) encNat := by
  have hA : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1)
      (encPair encTable encBits) encTable := fst _ _
  have hL := Lq hA
  -- the right-hand sides
  have hval : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ =>
        decodeRat (ofBits ((q.1.2.drop (q.2 * Proof.Bq q.1.1)).take (Proof.Bq q.1.1))))
      (encPair (encPair encTable encBits) encUnary) encRat := by
    have hq1 : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ => q.1.1)
        (encPair (encPair encTable encBits) encUnary) encTable :=
      (fst (encPair encTable encBits) encUnary).fst'
    have hq2 : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ => q.1.2)
        (encPair (encPair encTable encBits) encUnary) encBits :=
      (fst (encPair encTable encBits) encUnary).snd'
    have hq3 : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ => q.2)
        (encPair (encPair encTable encBits) encUnary) encUnary :=
      snd (encPair encTable encBits) encUnary
    have hB := Bq hq1
    have h := Proof.ComputableInPolyTime.decodeRat.comp (bitsToNat.comp
      (bitsTakeWithInput (bitsDropWithInput hq2 (unary_mul' hq3 hB)) hB))
    exact h
  have hvals := mapWithInput (f := fun (p : List (List Bool) × List Bool) (s : ℕ) =>
    decodeRat (ofBits ((p.2.drop (s * Proof.Bq p.1)).take (Proof.Bq p.1)))) (unary_range' hL) hval
  have hmat := RatTable.enc_mk_polyTime hL hL (rowsH hL)
  have hsys := LinearSystemInput.enc_mk_polyTime hmat hvals
  have hsol := LinearSolveResult.enc_solution_polyTime (ratSolve_computableInPolyTime.comp hsys)
  have hlist := optionGetDWithInput hsol (const ([] : List ℚ))
  have hx := listGetDWithInput hlist (tstar hA) (0 : ℚ)
  have h := intBin_toNat.comp (rat_num.comp (rat_mul' hx (invWt (numEdges hA) (lenT hA))))
  exact h

theorem reqA : ComputableInPolyTime
    (fun p : List (List Bool) × ℕ =>
      encPair Spec.enc encNat (Proof.IA (p.1, p.2 / Proof.Bq p.1), p.2 % Proof.Bq p.1))
    (encPair encTable encUnary) encBits := by
  have hA := fst encTable encUnary
  have hB := Bq hA
  have h := encoding_comp ((IA.comp (hA.prod (unary_div' (snd _ _) hB))).prod
    (u2b (unary_mod' (snd _ _) hB)))
  exact h

end PT

/-- **Hardness for the average query.** -/
theorem avg_main :
    HardUnder (fun enc f g => ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f enc encNat)
      @SharpP (count .avg) := by
  classical
  intro α enc f hf
  obtain ⟨r, post1, hr, hpost1, hfr⟩ := zeroOnePermanent_sharpPMetricComplete.2 enc f hf
  have hreq : ComputableInPolyTime (fun p : α × ℕ =>
      encPair Spec.enc encNat (IA (r p.1, p.2 / Bq (r p.1)), p.2 % Bq (r p.1)))
      (encPair enc encUnary) encBits := by
    have h := PT.reqA.comp ((hr.comp (fst enc encUnary)).prod (snd enc encUnary))
    exact h
  have hcnt : ComputableInPolyTime (fun a => Lq (r a) * Bq (r a)) enc encUnary :=
    unary_mul' (PT.Lq hr) (PT.Bq hr)
  have hpost : ComputableInPolyTime (fun p : α × List Bool => post1 (p.1, postA (r p.1, p.2)))
      (encPair enc encBits) encNat := by
    have h := hpost1.comp ((fst enc encBits).prod
      (PT.postA.comp ((hr.comp (fst enc encBits)).prod (snd enc encBits))))
    exact h
  refine oracle_of_bits _ f _ hreq _ hcnt _ hpost fun a => ?_
  have hbits : (List.ofFn fun j : Fin (Lq (r a) * Bq (r a)) =>
      decide (encPair Spec.enc encNat (IA (r a, (j : ℕ) / Bq (r a)), (j : ℕ) % Bq (r a)) ∈
        bitGraph Spec.enc (count .avg))) =
      List.ofFn fun j : Fin (Lq (r a) * Bq (r a)) =>
        (count .avg (IA (r a, (j : ℕ) / Bq (r a)))).testBit ((j : ℕ) % Bq (r a)) := by
    congr 1; funext j
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact answersBits_bitGraph Spec.enc _ _ _
  rw [hfr a]
  simp only
  rw [hbits, postA_correct]

end Proof
