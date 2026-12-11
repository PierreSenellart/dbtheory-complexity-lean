import Proof.Length

/-! # `WhyMultiplicity_ALL[Q]` is in NP for every Datalog query `Q` -/

open Problem Turing.MultiTapeTM Cslib.Complexity

namespace Proof.Mem

def certDecoder : Decoder encCert :=
  Decoder.list (Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.nat) Decoder.nat))

theorem membership (q : Param) : {i | IsYes q i} ∈ NP Spec.enc := by
  obtain ⟨c, ⟨P, R⟩, ⟨hwf, -⟩, -⟩ := q
  set m := P.length
  set V := maxVar P
  set K2 := 3 * m + 6 * V + 20
  refine mem_NP_of_check (encW := encCert) certDecoder (check := check P R)
    (p := Polynomial.C (m * (2 * K2 + 1)) * (Polynomial.X + 1) ^ (V + 2))
    (check_poly P R) (fun I C h => sound hwf h) ?_
  intro I hI
  obtain ⟨h1, h2, h3, h4, h5, T, hT, hl, hc1, hc2⟩ := hI
  have hval : validInput P R I = true := validInput_iff.2 ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨C, hcheck, hlen, hC⟩ := complete hwf hval hT hl hc1 hc2
  refine ⟨C, hcheck, ?_⟩
  set n := (Spec.enc I).length
  have hentry : ∀ c ∈ C, (encEntry c).length ≤ K2 * (n + 1) := by
    intro c hc
    obtain ⟨hi, hlen', hv, hcnt⟩ := hC c hc
    refine entry_length_le hi hlen' (fun v hvc => ?_) (cnt_size_le (bagSum_le I)
      (card_labels_le P I) hcnt)
    rcases hv v hvc with rfl | hv
    · simp
    · exact size_le_of_inDom hv
  have hsum : (encCert C).length ≤ C.length * ((2 * K2 + 1) * (n + 1)) := by
    rw [encCert, length_encList]
    have := List.sum_le_length_nsmul (C.map fun a => 2 * (encEntry a).length + 1)
      ((2 * K2 + 1) * (n + 1)) (fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        have := hentry c hc
        nlinarith)
    simpa using this
  have hC' : C.length ≤ m * (n + 1) ^ (V + 1) := hlen.trans (card_keys_le P I)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  calc (encCert C).length ≤ C.length * ((2 * K2 + 1) * (n + 1)) := hsum
    _ ≤ m * (n + 1) ^ (V + 1) * ((2 * K2 + 1) * (n + 1)) := Nat.mul_le_mul_right _ hC'
    _ = m * (2 * K2 + 1) * (n + 1) ^ (V + 2) := by ring

end Proof.Mem
