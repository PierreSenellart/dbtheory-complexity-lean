import Proof.Bound
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! # Membership of `WhyMultiplicity_UN[Q]` in NP -/

namespace Proof
open Problem Turing.MultiTapeTM Cslib.Complexity

def decEntry : Decoder encEntry :=
  Decoder.pair decRF (Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list Decoder.nat)))

/-- The constant `K` of the entry bound. -/
def kConst (prog : Program) : ℕ :=
  4 * pMax prog + 2 * prog.rules.length + 4 * aMax prog + 4 * varBound prog + 8

theorem eBound_le (prog : Program) (n N : ℕ) :
    eBound prog n N ≤ kConst prog * (n + 1) + 2 * bodyBound prog * (n + 1) * N := by
  unfold eBound kConst
  nlinarith

/-- The polynomial bounding the certificates. -/
noncomputable def certPoly (prog : Program) : Polynomial ℕ :=
  Polynomial.C ((2 * kConst prog + 1) * (schAr prog).length +
      4 * bodyBound prog * (schAr prog).length ^ 2) * (Polynomial.X + 1) ^ (2 * aMax prog + 1)

theorem complete (q : Param) (i : Instance) (h : IsYes q i) :
    ∃ ents, checkI q (i, ents) = true ∧
      (encList encEntry ents).length ≤ (certPoly q.query.program).eval (Spec.enc i).length := by
  obtain ⟨hval, T, hT, hbag⟩ := h
  refine ⟨cert q i T, complete_check hval hT hbag, ?_⟩
  have h1 := cert_bound hT
  have hN := length_labelsSorted_le hT
  have hd := card_domF_le i
  have hN' : (labelsSorted T).length ≤ (schAr q.query.program).length *
      ((Spec.enc i).length + 1) ^ aMax q.query.program :=
    hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h2 := final_arith (Spec.enc i).length (labelsSorted T).length
    (schAr q.query.program).length (aMax q.query.program) (kConst q.query.program)
    (bodyBound q.query.program) _ hN' (eBound_le _ _ _)
  refine h1.trans (h2.trans (le_of_eq ?_))
  simp [certPoly]

theorem mem_NP (q : Param) : {i | IsYes q i} ∈ NP Spec.enc :=
  mem_NP_of_check (Decoder.list decEntry) (checkI_polyTime q)
    (fun i ents h => sound q i ents h) (fun i h => complete q i h)

end Proof
