import Proof.Complete

/-! # MinNodeMaxFlow is in NP -/

open Turing.MultiTapeTM Cslib.Complexity

namespace MNMF
open Problem

theorem sum_add_one_le_two_pow (l : List ℕ) : l.sum + 1 ≤ 2 ^ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons, pow_add]
    have ha : a + 1 ≤ 2 ^ Nat.size a := Nat.lt_size_self a
    calc a + l.sum + 1 ≤ (a + 1) * (l.sum + 1) := by
          have : (a + 1) * (l.sum + 1) = a * l.sum + a + l.sum + 1 := by ring
          omega
      _ ≤ 2 ^ Nat.size a * 2 ^ (l.map Nat.size).sum := Nat.mul_le_mul ha ih

theorem length_encList_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, Nat.size x ≤ b) :
    (encList encNat l).length ≤ l.length * (2 * b + 1) := by
  have he : ∀ x, (encNat x).length = Nat.size x := fun x => by
    rw [encNat_apply, Nat.size_eq_bits_len]
  rw [length_encList]
  simp only [he]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    nlinarith

theorem capSizes_le (I : Instance) :
    ((I.edges.map (fun e => e.2.2.getD 0)).map Nat.size).sum ≤ (Spec.enc I).length := by
  have h1 : ((I.edges.map (fun e => e.2.2.getD 0)).map Nat.size).sum ≤
      (Turing.MultiTapeTM.encList Spec.encEdge I.edges).length := by
    rw [length_encList, List.map_map]
    induction I.edges with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have := Spec.length_encEdge e
      have : Nat.size (e.2.2.getD 0) ≤ (Spec.encEdge e).length := by
        rw [this]; rcases e.2.2 with _ | c <;> simp <;> omega
      omega
  have := Spec.length_enc I
  omega

theorem numNodes_le (I : Instance) : I.numNodes ≤ (Spec.enc I).length := by
  have := Spec.length_enc I; omega

theorem edges_le (I : Instance) : I.edges.length ≤ (Spec.enc I).length := by
  have := Spec.length_enc I
  have : I.edges.length ≤ (Turing.MultiTapeTM.encList Spec.encEdge I.edges).length := by
    rw [length_encList]
    induction I.edges with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

theorem cert_length_le (I : Instance) {fl S : List ℕ} (hfl : fl.length = I.edges.length)
    (hx : ∀ x ∈ fl, x ≤ capSum I + 1) (hS : S.Nodup) (hSn : ∀ v ∈ S, v < I.numNodes) :
    (encW (fl, S)).length ≤ 7 * ((Spec.enc I).length + 1) ^ 2 := by
  set L := (Spec.enc I).length
  have hcap : capSum I + 1 ≤ 2 ^ L :=
    (sum_add_one_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num) (capSizes_le I))
  have hfl' : (encList encNat fl).length ≤ fl.length * (2 * (L + 1) + 1) := by
    refine length_encList_le fl _ fun x hx' => ?_
    rw [Nat.size_le]
    calc x ≤ capSum I + 1 := hx x hx'
      _ ≤ 2 ^ L := hcap
      _ < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn := numNodes_le I
  have hm := edges_le I
  have hS' : (encList encNat S).length ≤ S.length * (2 * L + 1) := by
    refine length_encList_le S _ fun v hv => ?_
    have := hSn v hv
    have : Nat.size v ≤ v := Nat.size_le.2 (Nat.lt_two_pow_self)
    omega
  have hSlen : S.length ≤ L := by
    have : S.toFinset ⊆ Finset.range I.numNodes := fun v hv =>
      Finset.mem_range.2 (hSn v (List.mem_toFinset.1 hv))
    have := Finset.card_le_card this
    rw [List.toFinset_card_of_nodup hS, Finset.card_range] at this
    omega
  rw [length_encPair]
  simp only at hfl' hS' ⊢
  rw [hfl] at hfl'
  have h1 : I.edges.length * (2 * (L + 1) + 1) ≤ L * (2 * (L + 1) + 1) := Nat.mul_le_mul_right _ hm
  have h2 : S.length * (2 * L + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul_right _ hSlen
  nlinarith

theorem mem_NP : {i | IsYes i} ∈ NP Spec.enc := by
  refine mem_NP_of_check (p := 7 * (Polynomial.X + 1) ^ 2) decW check_pt
    (fun I b h => check_sound (fl := b.1) (S := b.2) h) fun I hI => ?_
  obtain ⟨fl, S, hc, hfl, hx, hS, hSn⟩ := complete hI
  refine ⟨(fl, S), hc, ?_⟩
  simpa using cert_length_le I hfl hx hS hSn

end MNMF
