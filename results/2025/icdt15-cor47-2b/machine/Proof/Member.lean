import Proof.Char
import CslibFrontier.Computability.Complexity.Classes.DP

/-!
# Membership in DP
-/

namespace Proof

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem np_of_check {K : Type} [DecidableEq K] {encK : K ↪ List Bool}
    (cands : RInst → List (K × ℕ)) (check : RInst × List (K × ℕ) → Bool)
    (hc : ComputableInPolyTime cands encRI (encList (encPair encK encNat)))
    (hch : ComputableInPolyTime check (encPair encRI (encList (encPair encK encNat))) encBool)
    (hinv : ∀ R l1 l2, (∀ a, a ∈ l1 ↔ a ∈ l2) → check (R, l1) = check (R, l2))
    (A : Set Instance)
    (hA : ∀ x, x ∈ A ↔ ∃ l, (∀ a ∈ l, a ∈ cands (raw x)) ∧ check (raw x, l) = true) :
    A ∈ NP Spec.enc := by
  classical
  have key := mem_NP_of_subsetWitness (enc := Spec.enc) (encγ := encPair encK encNat)
    (vs := cands ∘ raw) (hc.comp raw_polytime) (check := fun p => check (raw p.1, p.2))
    (hch.comp (rawPair_polytime _)) (P := fun x S => check (raw x, S.toList) = true)
    (fun a l _ _ => by
      simp only
      rw [hinv _ l l.toFinset.toList (by simp)])
  convert key using 1
  ext x
  rw [hA]
  simp only [Function.comp_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, hcl⟩
    refine ⟨l.toFinset, fun v hv => hl v (List.mem_toFinset.1 hv), ?_⟩
    rw [hinv _ _ l (by simp)]
    exact hcl
  · rintro ⟨S, hS, hP⟩
    exact ⟨S.toList, fun v hv => hS v (Finset.mem_toList.1 hv), hP⟩

theorem B1_mem_P (b : ℕ) : B1 b ∈ P Spec.enc :=
  ⟨check1 b ∘ raw, (check1_polytime b).comp raw_polytime, fun _ => Iff.rfl⟩

theorem B2_mem_NP : B2 ∈ NP Spec.enc := by
  have hc : ComputableInPolyTime (fun R : RInst => homCands R.2.2 (exs R)) encRI
      (encList encS2) := by
    have : ComputableInPolyTime (fun R : RInst => (R.2.2, exs R)) encRI
        (encPair encRQ (encList encRE)) := by
      unfold exs ex0
      fun_prop
    exact homCands_polytime.comp this
  refine np_of_check (encK := encPair encRE encNat) _ check2 hc check2_polytime
    (fun R _ _ h => check2_congr R h) B2 fun x => ?_
  rw [check2_iff]
  rfl

theorem Cn_mem_NP : Cn ∈ NP Spec.enc := by
  have hc : ComputableInPolyTime (fun R : RInst => homCands R.2.2 R.2.1.2) encRI
      (encList encS2) := by
    have : ComputableInPolyTime (fun R : RInst => (R.2.2, R.2.1.2)) encRI
        (encPair encRQ (encList encRE)) := by
      fun_prop
    exact homCands_polytime.comp this
  refine np_of_check (encK := encPair encRE encNat) _ check4 hc check4_polytime
    (fun R _ _ h => check4_congr R h) Cn fun x => ?_
  rw [check4_iff]
  rfl

theorem B3_mem_NP (b : ℕ) : B3 b ∈ NP Spec.enc := by
  refine np_of_check (encK := encList encNat) (cands3 b) (check3 b) (cands3_polytime b)
    (check3_polytime b) (fun R _ _ h => check3_congr b R h) (B3 b) fun x => ?_
  rw [check3_iff]
  rfl

theorem isYes_mem_DP (b : ℕ) : {i | IsYes b i} ∈ DP Spec.enc := by
  refine ⟨B1 b ∩ B2 ∩ B3 b, inter_mem_NP (inter_mem_NP (P_subset_NP (B1_mem_P b)) B2_mem_NP)
    (B3_mem_NP b), Cnᶜ, ?_, ?_⟩
  · rw [mem_coNP, compl_compl]
    exact Cn_mem_NP
  · ext x
    simp only [Set.mem_ofPred_eq, main_char, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto

end Proof
