import Proof.MemSize

open Turing.MultiTapeTM Problem Cslib.Complexity

namespace ProofAux

variable {Q : Param} {i : Instance}

theorem witness_le {w : List Step}
    (hinfo : ∀ s ∈ w, (∀ f ∈ s.2.1 :: s.2.2, InBase Q i.db f) ∧ stepValid Q s = true ∧
      s.1.length = (vars Q).length ∧ (∀ c ∈ s.1, c = 0 ∨ InDom i.db c))
    (hnd : (w.map (·.2.1)).Nodup) :
    (encList encStep w).length ≤
      47 * Kq Q ^ 3 * ((Spec.enc i).length + 1) ^ (Kq Q + 1) := by
  have hK := one_le_Kq (Q := Q)
  have hsteps := steps_le hnd (fun s hs => (hinfo s hs).1 _ (by simp))
  rw [length_encList]
  have hsum := List.sum_le_length_nsmul (w.map fun a => 2 * (encStep a).length + 1)
    (2 * (23 * Kq Q ^ 2 * ((Spec.enc i).length + 1)) + 1) (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, h3, h4⟩ := hinfo s hs
      have := encStep_le h1 h2 h3 h4
      omega)
  simp only [List.length_map, smul_eq_mul] at hsum
  refine hsum.trans ?_
  set N := (Spec.enc i).length + 1
  set K := Kq Q
  have hN : 1 ≤ N := by omega
  have h1 : 2 * (23 * K ^ 2 * N) + 1 ≤ 47 * K ^ 2 * N := by
    have : 1 ≤ K ^ 2 * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  calc w.length * (2 * (23 * K ^ 2 * N) + 1) ≤ (K * N ^ K) * (47 * K ^ 2 * N) :=
        Nat.mul_le_mul hsteps h1
    _ = 47 * K ^ 3 * N ^ (K + 1) := by ring

def decFact : Decoder Spec.encFact :=
  Decoder.map (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))
    (fun p => (⟨p.1, p.2⟩ : Fact)) (fun f => (f.pred, f.args)) (fun _ => rfl) (fun _ => rfl)

def decW : Decoder (encList encStep) :=
  Decoder.list (Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair decFact (Decoder.list decFact)))

theorem member (Q : Param) : {i | IsYes Q i} ∈ NP Spec.enc := by
  apply mem_NP_of_check (p := Polynomial.C (47 * Kq Q ^ 3) * (Polynomial.X + 1) ^ (Kq Q + 1))
    decW checkI_polyTime
  · intro i w h
    exact checkI_sound h
  · intro i hi
    obtain ⟨w, hc, hinfo, hnd⟩ := checkI_complete hi
    refine ⟨w, hc, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact witness_le hinfo hnd

end ProofAux
