import Proof.VerifierCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Membership in NP

"Membership in NP is straightforward" (proof of Proposition 16 of the full version): the
certificate is the repair itself, checked by `Proof.Ver.check`.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof.Ver

theorem length_encList_le_of_forall₂ (n : ℕ) :
    ∀ {cells E : List (ℕ × ℕ)},
      List.Forall₂ (fun c e => e.1 = c.1 ∧ e.2 < n) cells E →
      (encList (encPair encNat encNat) E).length ≤
        (encList (encPair encNat encNat) cells).length + cells.length * (2 * n.size)
  | _, _, .nil => by simp
  | c :: cells, e :: E, .cons h hrest => by
    have ih := length_encList_le_of_forall₂ n hrest
    have hs : e.2.size ≤ n.size := Nat.size_le_size h.2.le
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have he : ((encPair encNat encNat) e).length = 2 * e.1.size + 1 + e.2.size := by
      obtain ⟨a, b⟩ := e; simp [Nat.size_eq_bits_len]
    have hc : ((encPair encNat encNat) c).length = 2 * c.1.size + 1 + c.2.size := by
      obtain ⟨a, b⟩ := c; simp [Nat.size_eq_bits_len]
    rw [he, hc, h.1]
    nlinarith

theorem length_le_length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- The certificate of a yes-instance has polynomial length. -/
theorem witness_length_le (I : Problem.Instance) (E : Problem.Database)
    (hE : Problem.IsBoundedRepair I E) :
    (encList (encPair encNat encNat) E).length ≤
      (Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℕ).eval (Spec.enc I).length := by
  have h1 := length_encList_le_of_forall₂ I.numPoints
    (hE.1.imp fun _ _ h => ⟨h.1, h.2.1⟩)
  have h2 := length_le_length_encList (encPair encNat encNat) I.cells
  have hN := Spec.length_enc I
  simp only [Spec.length_encNat] at hN
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat]
  set N := (Spec.enc I).length
  have ha : (encList (encPair encNat encNat) I.cells).length ≤ N := by omega
  have hb : I.numPoints.size ≤ N := by omega
  have : I.cells.length * (2 * I.numPoints.size) ≤ N * (2 * N) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **Membership in NP.** -/
theorem mem_NP : {i | Problem.IsYes i} ∈ NP Spec.enc :=
  mem_NP_of_check (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)) check_polyTime
    (fun I E h => by
      obtain ⟨hw, hm, ht, hs, hr⟩ := (check_iff I E).mp h
      exact ⟨hw, hm, ht, hs, E, hr⟩)
    (fun I hI => by
      obtain ⟨hw, hm, ht, hs, E, hr⟩ := hI
      exact ⟨E, (check_iff I E).mpr ⟨hw, hm, ht, hs, hr⟩, witness_length_le I E hr⟩)

end Proof.Ver
