import Proof.Digits

namespace Proof

open Finset

/-- Splitting off the first coordinate of a `0/1` vector. -/
theorem card_cons {n : ℕ} (p : (Fin (n + 1) → Fin 2) → Prop) [DecidablePred p] :
    #{u | p u} = #{u' | p (Fin.cons 0 u')} + #{u' | p (Fin.cons 1 u')} := by
  classical
  rw [card_filter, card_filter, card_filter,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  rfl

/-- The complement of a `0/1` vector. -/
def compl {n : ℕ} : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight fun _ => Fin.revPerm

theorem compl_apply {n : ℕ} (u : Fin n → Fin 2) (k : Fin n) : compl u k = Fin.rev (u k) := rfl

theorem ext_compl {n : ℕ} (u : Fin n → Fin 2) {k : ℕ} (hk : k < n) :
    ext (compl u) k + ext u k = 1 := by
  simp only [ext, hk, dite_true, compl_apply, Fin.val_rev]
  have := (u ⟨k, hk⟩).isLt
  omega

/-- The selected sum of the complement is the total minus the selected sum. -/
theorem xs_compl (ψ : Cslib.Logic.PL.CNF ℕ) (u : Fin (nums ψ).length → Fin 2) :
    xs ψ (ext (compl u)) + xs ψ (ext u) = total ψ := by
  unfold xs total
  rw [← sum_add_distrib]
  conv_rhs => rw [← List.map_getD_range (nums ψ) 0, List.sum_map_range_eq_sum_range]
  refine sum_congr rfl fun k hk => ?_
  rw [← add_mul, ext_compl u (mem_range.1 hk), one_mul]

/-- Threshold counting for an abstract sum with a complement symmetry. -/
theorem card_thr_general {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ℕ) (c : ι ≃ ι)
    (tot d : ℕ) (hc : ∀ u, X (c u) + X u = tot) :
    #{u | X u < d + ((tot - d) - d) + 1} +
      #{u | (tot - (d + d)) + ((d + d) - tot) + X u < d + ((tot - d) - d) + 1} =
      Fintype.card ι + #{u | X u = d} := by
  classical
  have hsum : #{u | X u < d + ((tot - d) - d) + 1} +
      #{u | (tot - (d + d)) + ((d + d) - tot) + X u < d + ((tot - d) - d) + 1} =
      #{u | X u ≤ d} + #{u | X u + d ≤ tot} := by
    by_cases h : d + d ≤ tot
    · rw [add_comm]
      congr 1
      · exact congrArg card (filter_congr fun u _ => by omega)
      · exact congrArg card (filter_congr fun u _ => by have := hc u; omega)
    · congr 1
      · exact congrArg card (filter_congr fun u _ => by omega)
      · exact congrArg card (filter_congr fun u _ => by have := hc u; omega)
  have hsym : #{u | X u + d ≤ tot} = #{u | d ≤ X u} := by
    rw [← card_map c.toEmbedding]
    congr 1
    ext v
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
    have := hc (c.symm v)
    rw [Equiv.apply_symm_apply] at this
    omega
  have hsplit : #{u | d ≤ X u} = #{u | ¬ X u ≤ d} + #{u | X u = d} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro u _ h1 h2
      omega
  rw [hsum, hsym, hsplit, ← add_assoc, card_filter_add_card_filter_not, card_univ]

/-- **Threshold counting.** With the thresholds `thrT` and `thrE`, the selections below `T` and
those below `T - E` are together `2 ^ ℓ` plus the selections summing to the target. -/
theorem card_thr (ψ : Cslib.Logic.PL.CNF ℕ) :
    #{u : Fin (nums ψ).length → Fin 2 | xs ψ (ext u) < thrT ψ} +
      #{u : Fin (nums ψ).length → Fin 2 | thrE ψ + xs ψ (ext u) < thrT ψ} =
      2 ^ (nums ψ).length + #{u : Fin (nums ψ).length → Fin 2 | xs ψ (ext u) = tgt ψ} := by
  have := card_thr_general (fun u : Fin (nums ψ).length → Fin 2 => xs ψ (ext u)) compl
    (total ψ) (tgt ψ) (xs_compl ψ)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  exact this

end Proof
