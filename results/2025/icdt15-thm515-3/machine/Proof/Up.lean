import Proof.UpSize
import Proof.Typed

/-!
# `⪯^edit-dist`-repair verification is in `Π^p_2`, hence in `Σ^p_3`

The complement is in `Σ^p_2`: it is the union of a polynomial-time set (ill-formed inputs or a
candidate outside the query language), the inputs where the candidate answers a negative example
(`NP`), the inputs where it does not answer a positive example (`Σ^p_2`), and the inputs with a
closer fitting query (`Σ^p_2`, following the proof of Theorem 5.17(4) of the full version).
-/

namespace Problem.Up

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Polynomial

abbrev mapDecoder : Decoder encMap := .list (.pair .nat .nat)

def cert1Decoder : Decoder encCert1 :=
  .pair (.list (.pair .nat (.list .nat))) (.pair (.list (.pair .nat (.list .nat)))
    (.pair (.list (.pair .nat (.list .nat))) (.pair mapDecoder (.pair mapDecoder
      (.list mapDecoder)))))

def cert2Decoder : Decoder encCert2 :=
  .pair mapDecoder (.pair mapDecoder (.pair mapDecoder (.pair .unary (.pair mapDecoder
    mapDecoder))))

lemma sz_instRaw_le (x : Instance) : sz (instRaw x) ≤ (Spec.enc x).length + 1 := by
  unfold sz; rw [instOf_instRaw]; exact size_le_enc x

lemma instOf_instRaw' (x : Instance) : instOf (instRaw x) = x := instOf_instRaw x

/-! ### The four parts of the complement -/

theorem setA_mem : {x : Instance | baseR (instRaw x) = false} ∈ SigmaP 2 Spec.enc := by
  apply SigmaP_mono (Nat.zero_le 2)
  apply P_subset_SigmaP_zero
  refine ⟨fun x => !baseR (instRaw x), ?_, fun x => ?_⟩
  · exact bool_not.comp (baseR_pt.comp instRaw_polyTime)
  · simp

theorem setN_mem : {x : Instance | NegAns x} ∈ SigmaP 2 Spec.enc := by
  have hcheck : ComputableInPolyTime (fun y : (Instance × (ℕ × Map)) × ℕ =>
      checkN (instRaw y.1.1) y.1.2 y.2)
      (encPair (encPair Spec.enc (encPair encUnary encMap)) encUnary) encBool := by
    exact checkN_pt.comp (((instRaw_polyTime.comp (fst _ _).fst').prod (fst _ _).snd').prod
      (snd _ _))
  have h := mem_SigmaP_two_of_check (.pair .unary mapDecoder) .unary hcheck
    (10 * (X + 2) ^ 2) 0
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_zero]
  constructor
  · intro hx
    rw [← instOf_instRaw' x] at hx
    obtain ⟨c, hj, hm, hc⟩ := checkN_complete hx
    refine ⟨c, ?_, fun d _ => hc d⟩
    have hS := sz_instRaw_le x
    have hneg := length_negR_le (r := instRaw x)
    have hparts := allNums_len_parts (r := instRaw x)
    have hcba := adomR_le_numsF (cb (instRaw x))
    have hmap := encMap_le hm (sz (instRaw x)) (fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact num_size (ch_sub hv)
      · exact num_size (cb_sub (adomR_subset_numsF hv)))
      (fun v hv => num_size hv)
    simp only [List.length_append] at hmap
    have hk : (ch (instRaw x)).length + (adomR (cb (instRaw x))).length ≤ sz (instRaw x) := by
      omega
    have h2 := Nat.mul_le_mul_right (6 * sz (instRaw x) + 3) hk
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    set n := (Spec.enc x).length
    set S := sz (instRaw x)
    have e : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    have e2 : S * (6 * S + 3) = 6 * (S * S) + 3 * S := by ring
    have hSS : S * S ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hS hS
    have e3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    omega
  · rintro ⟨c, -, hc⟩
    have := hc 0 (by simp)
    have := checkN_sound c this
    rwa [instOf_instRaw'] at this

theorem setP_mem : {x : Instance | PosFail x} ∈ SigmaP 2 Spec.enc := by
  have hcheck : ComputableInPolyTime (fun y : (Instance × ℕ) × Map =>
      checkP (instRaw y.1.1) y.1.2 y.2)
      (encPair (encPair Spec.enc encUnary) encMap) encBool := by
    exact checkP_pt.comp (((instRaw_polyTime.comp (fst _ _).fst').prod (fst _ _).snd').prod
      (snd _ _))
  have h := mem_SigmaP_two_of_check .unary mapDecoder hcheck (X + 2) (9 * (X + 2) ^ 2)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_add, eval_X, eval_ofNat]
  have hS := sz_instRaw_le x
  constructor
  · intro hx
    rw [← instOf_instRaw' x] at hx
    obtain ⟨j, hj, hc⟩ := checkP_complete hx
    have hpos := length_posR_le (r := instRaw x)
    refine ⟨j, ?_, fun m _ => hc m⟩
    simp only [encUnary_apply, List.length_replicate]
    omega
  · rintro ⟨j, -, hc⟩
    have := checkP_sound (r := instRaw x) j fun m hm => hc m (by
      have hparts := allNums_len_parts (r := instRaw x)
      have hcba := adomR_le_numsF (cb (instRaw x))
      have hmap := encMap_le hm (sz (instRaw x)) (fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · exact num_size (ch_sub hv)
        · exact num_size (cb_sub (adomR_subset_numsF hv)))
        (fun v hv => num_size hv)
      simp only [List.length_append] at hmap
      have hk : (ch (instRaw x)).length + (adomR (cb (instRaw x))).length ≤
          sz (instRaw x) := by omega
      have h2 := Nat.mul_le_mul_right (6 * sz (instRaw x) + 3) hk
      set n := (Spec.enc x).length
      set S := sz (instRaw x)
      have e : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      have e2 : S * (6 * S + 3) = 6 * (S * S) + 3 * S := by ring
      have hSS : S * S ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hS hS
      have e3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
      omega)
    rwa [instOf_instRaw'] at this

/-- The polynomial bounding the existential certificates of the main part. -/
noncomputable def p₁ : Polynomial ℕ := 1000 * (X + 2) ^ 5

/-- The polynomial bounding the universal certificates of the main part. -/
noncomputable def p₂ : Polynomial ℕ :=
  11 * ((X + 1 + p₁) * (6 * (X + 1 + p₁) + 3)) + 2 * (X + 1 + p₁) + 5

theorem setC_mem :
    {x : Instance | x.WellFormed ∧ x.InLanguage x.candidate ∧ Main x} ∈ SigmaP 2 Spec.enc := by
  have hcheck : ComputableInPolyTime (fun y : (Instance × Cert1) × Cert2 =>
      checkC (instRaw y.1.1) y.1.2 y.2)
      (encPair (encPair Spec.enc encCert1) encCert2) encBool := by
    have h1 : ComputableInPolyTime (fun y : (Instance × Cert1) × Cert2 => instRaw y.1.1)
        (encPair (encPair Spec.enc encCert1) encCert2) encRawInst :=
      instRaw_polyTime.comp ((fst Spec.enc encCert1).comp (fst (encPair Spec.enc encCert1) encCert2))
    have h2 : ComputableInPolyTime (fun y : (Instance × Cert1) × Cert2 => y.1.2)
        (encPair (encPair Spec.enc encCert1) encCert2) encCert1 :=
      (snd Spec.enc encCert1).comp (fst (encPair Spec.enc encCert1) encCert2)
    have h3 : ComputableInPolyTime (fun y : (Instance × Cert1) × Cert2 => y.2)
        (encPair (encPair Spec.enc encCert1) encCert2) encCert2 :=
      snd (encPair Spec.enc encCert1) encCert2
    have h4 := checkC_pt.comp ((h1.prod h2).prod h3)
    rw [Function.comp_def] at h4
    exact h4
  have h := mem_SigmaP_two_of_check cert1Decoder cert2Decoder hcheck p₁ p₂
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  have hS := sz_instRaw_le x
  set n := (Spec.enc x).length
  have hp₁ : p₁.eval n = 1000 * (n + 2) ^ 5 := by simp [p₁]
  have hp₂ : p₂.eval n = 11 * ((n + 1 + p₁.eval n) * (6 * (n + 1 + p₁.eval n) + 3)) +
      2 * (n + 1 + p₁.eval n) + 5 := by simp [p₂]
  constructor
  · rintro ⟨hWF, hIL, hM⟩
    rw [← instOf_instRaw' x] at hWF hIL hM
    obtain ⟨c, hc, hcheck⟩ := checkC_complete hWF hIL hM
    refine ⟨c, ?_, fun d _ => hcheck d⟩
    rw [hp₁]
    exact (cert1_le_aux hc (n + 2) (by omega))
  · rintro ⟨c, hc1, hc⟩
    have := checkC_sound (r := instRaw x) c fun d hd => hc d (by
      have h2 := cert2_le hd
      rw [hp₂]
      set U := sz (instRaw x) + (encCert1 c).length
      have hU : U ≤ n + 1 + p₁.eval n := by omega
      have h3 : U * (6 * U + 3) ≤ (n + 1 + p₁.eval n) * (6 * (n + 1 + p₁.eval n) + 3) :=
        Nat.mul_le_mul hU (by omega)
      omega)
    rwa [instOf_instRaw'] at this

/-! ### The upper bound -/

theorem compl_mem_SigmaP_two : {x : Instance | IsYes x}ᶜ ∈ SigmaP 2 Spec.enc := by
  have h := union_mem_SigmaP (union_mem_SigmaP (union_mem_SigmaP setA_mem setN_mem) setP_mem)
    setC_mem
  convert h using 1
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_isYes_iff]
  tauto

theorem mem_SigmaP_three : {x : Instance | IsYes x} ∈ SigmaP 3 Spec.enc :=
  PiP_subset_SigmaP_succ 2 (compl_mem_SigmaP_iff.1 compl_mem_SigmaP_two)

end Problem.Up
