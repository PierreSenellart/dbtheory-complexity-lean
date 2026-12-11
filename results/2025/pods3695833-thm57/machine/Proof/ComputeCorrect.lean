import Proof.Compute

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Finset

namespace Thm57

theorem validB_eq (n : ℕ) : validB n = decide (valid n) := rfl

theorem sum_sort {S : Finset ℕ} (f : ℕ → ℕ) : ((S.sort (· ≤ ·)).map f).sum = ∑ a ∈ S, f a := by
  rw [← List.sum_toFinset f (Finset.sort_nodup S _), Finset.sort_toFinset]

theorem SigL_sort (S : Finset ℕ) : SigL (S.sort (· ≤ ·)) = SigN S := by
  unfold SigL SigN
  rw [sum_sort]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_sort]

theorem wbitsL_sort (x : ℕ) (S : Finset ℕ) : wbitsL x (S.sort (· ≤ ·)) = wbits x S := by
  unfold wbitsL wbits
  refine List.map_congr_left fun i _ => ?_
  simp [List.contains_iff_mem, Finset.mem_sort]

theorem goodL_iff {S : Finset ℕ} (hS : 2 ≤ S.card) :
    goodL (S.sort (· ≤ ·)) = true ↔ good S := by
  set l := S.sort (· ≤ ·)
  have hl : l ≠ [] := by
    intro h
    have : l.length = S.card := Finset.length_sort _
    rw [h] at this; simp at this; omega
  have hmem : ∀ a, a ∈ l ↔ a ∈ S := fun a => Finset.mem_sort _
  have h0 : l.headD 0 ∈ S := by
    rw [← hmem]; obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hl; rw [hbt]; simp
  set x0 := blk (l.headD 0)
  have hall : allBlk l = true ↔ ∀ a ∈ S, valid a ∧ blk a = x0 := by
    unfold allBlk
    simp only [List.all_eq_true, Bool.and_eq_true, validB_eq, decide_eq_true_eq, hmem]
    exact Iff.rfl
  unfold goodL
  by_cases hA : allBlk l = true
  · rw [hA, Bool.cond_true]
    have hA' := hall.mp hA
    have hns : ¬ ∃ a ∈ S, ∃ b ∈ S, u a b = 1 := by
      rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨hne, hns⟩ := u_eq_one_iff.mp hab
      exact hns ⟨(hA' a ha).1, (hA' b hb).1, (hA' a ha).2.trans (hA' b hb).2.symm⟩
    unfold good
    simp only [hns, false_or]
    constructor
    · intro h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      refine ⟨x0, hA', ?_, ?_⟩
      · rw [← h.1]; exact (Finset.length_sort _).symm
      · rw [SigL_sort, wbitsL_sort] at h
        rcases h.2 with h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2, h3⟩
    · rintro ⟨x, hx, hcard, hcond⟩
      have hxx : x = x0 := (hx _ h0).2.symm
      subst hxx
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [SigL_sort, wbitsL_sort]
      refine ⟨(Finset.length_sort _).trans hcard, ?_⟩
      rcases hcond with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h3⟩
  · rw [Bool.not_eq_true] at hA
    rw [hA, Bool.cond_false]
    simp only [true_iff]
    left
    have hA' : ¬ ∀ a ∈ S, valid a ∧ blk a = x0 := fun h => by
      rw [← hall] at h; rw [h] at hA; exact Bool.noConfusion hA
    push Not at hA'
    obtain ⟨a, ha, hna⟩ := hA'
    by_cases hv : valid (l.headD 0)
    · refine ⟨l.headD 0, h0, a, ha, u_eq_one_iff.mpr ⟨?_, ?_⟩⟩
      · rintro rfl; exact hna hv rfl
      · rintro ⟨-, hva, hb⟩; exact hna hva hb.symm
    · obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) (l.headD 0)
      exact ⟨l.headD 0, h0, b, hb, u_eq_one_iff.mpr ⟨hne.symm, fun h => hv h.1⟩⟩

open Classical in
theorem G_correct {S : Finset ℕ} (hS : S.Nonempty) :
    ∃ n d : ℕ, G (S.sort (· ≤ ·)) = [n, d] ∧ d ≠ 0 ∧ δ S = (n : ℚ≥0) / (d : ℚ≥0) := by
  have hc := card_pos.mpr hS
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h1 | h2 | h3
  · refine ⟨0, 1, ?_, one_ne_zero, ?_⟩
    · unfold G; simp [hlen, h1]
    · rw [δ_card_le_one (by omega)]; simp
  · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h2
    wlog hlt : p < q generalizing p q
    · rw [Finset.pair_comm]
      exact this q p (Ne.symm hpq) (by rw [Finset.pair_comm]; exact hS)
        (by rw [Finset.pair_comm]; exact hc) (by rw [Finset.pair_comm]; exact hlen)
        (by rw [Finset.pair_comm]; exact h2) (by omega)
    have hG : G (({p, q} : Finset ℕ).sort (· ≤ ·)) = pairOut p q := by
      unfold G; rw [sort_pair hlt]; simp
    rw [hG, δ_pair hpq]
    unfold pairOut
    by_cases hs : same p q
    · refine ⟨Unum p q, Qd (blk p), ?_, (Qd_pos _).ne', ?_⟩
      · simp [hpq, validB_eq, hs.1, hs.2.1, hs.2.2]
      · simp [u, hpq, hs]
    · refine ⟨1, 1, ?_, one_ne_zero, ?_⟩
      · have : (validB p && validB q && decide (blk p = blk q)) = false := by
          simp only [validB_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_contra hcon; push Not at hcon
          exact hs ⟨hcon.1.1, hcon.1.2, hcon.2⟩
        simp [hpq, this]
      · rw [u_coe_not_same hpq hs]; simp
  · refine ⟨S.card - 1 + (bif goodL (S.sort (· ≤ ·)) then 1 else 0), 1, ?_, one_ne_zero, ?_⟩
    · unfold G
      simp only [hlen]
      rw [show decide (S.card ≤ 1) = false by simp; omega,
        show decide (S.card = 2) = false by simp; omega]
      rfl
    · rw [δ_card_ge_three h3]
      by_cases hg : good S
      · have : goodL (S.sort (· ≤ ·)) = true := (goodL_iff (by omega)).mpr hg
        rw [if_pos hg, this]; simp
      · have : goodL (S.sort (· ≤ ·)) = false := by
          rw [← Bool.not_eq_true]; exact fun h => hg ((goodL_iff (by omega)).mp h)
        rw [if_neg hg, this]; simp

end Thm57
