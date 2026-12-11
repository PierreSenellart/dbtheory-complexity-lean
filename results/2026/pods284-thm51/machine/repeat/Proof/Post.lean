import Proof.BuildII
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-!
# Integer post-processing
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

/-- `(-1)^m` as an integer. -/
@[irreducible] def sgn (m : ℕ) : ℤ := if m % 2 = 0 then 1 else -1

theorem sgn_poly : ComputableInPolyTime sgn encUnary encIntBin := by
  unfold sgn; polytime

theorem sgn_eq (m : ℕ) : (sgn m : ℚ) = (-1) ^ m := by
  unfold sgn
  rcases Nat.even_or_odd m with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow]; simp
  · rw [if_neg (by have := Nat.odd_iff.1 h; omega), h.neg_one_pow]; simp

theorem sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem prod_range_filter_list {M : Type*} [CommMonoid M] (n e : ℕ) (f : ℕ → M) :
    (((List.range n).filter (· ≠ e)).map f).prod = ∏ i ∈ (Finset.range n).erase e, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih]
    by_cases h : n = e
    · subst h
      simp only [ne_eq, List.filter_cons, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.map_nil, List.prod_nil, mul_one]
      congr 1
      ext t; simp only [mem_erase, mem_range]; omega
    · simp only [ne_eq, List.filter_cons, h, not_false_eq_true, decide_true, ↓reduceIte,
        List.filter_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show (Finset.range (n + 1)).erase e = insert n ((Finset.range n).erase e) by
        ext t; simp only [mem_erase, mem_range, mem_insert]; omega]
      rw [prod_insert (by simp), mul_comm]

/-! ### Extrapolation and recovery, in integers -/

theorem prod_range_list {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- The product `Π_{e' ≤ K, e' ≠ e} (z - e')` at `z = -j-1`, in integers. -/
@[irreducible] def prodExc (K e j : ℕ) : ℤ :=
  ((List.range e).map fun t : ℕ => -((j + 1 + t : ℕ) : ℤ)).prod *
    ((List.range (K - e)).map fun t : ℕ => -((j + 2 + e + t : ℕ) : ℤ)).prod

theorem prodExc_eq (K e j : ℕ) (he : e ≤ K) :
    (prodExc K e j : ℚ) = ∏ e' ∈ (Finset.range (K + 1)).erase e, (-(j : ℚ) - 1 - e') := by
  unfold prodExc
  have hsplit : (Finset.range (K + 1)).erase e = Finset.range e ∪ Finset.Ico (e + 1) (K + 1) := by
    ext t; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  rw [hsplit, prod_union (by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)]
  rw [prod_Ico_eq_prod_range, show K + 1 - (e + 1) = K - e by omega]
  rw [Int.cast_mul, Int.cast_list_prod, Int.cast_list_prod, List.map_map, List.map_map,
    prod_range_list, prod_range_list]
  congr 1
  · apply prod_congr rfl
    intro t _
    simp only [Function.comp]; push_cast; ring
  · apply prod_congr rfl
    intro t _
    simp only [Function.comp]; push_cast; ring

theorem prodExc_poly : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => prodExc p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encUnary) encIntBin := by
  unfold prodExc
  polytime

/-- `T_j` in integers. -/
def TjZ (K : ℕ) (P : List ℤ) (j : ℕ) : ℤ :=
  ((List.range (K + 1)).map fun e => P.getD e 0 * (sgn (K - e) * (K.choose e : ℤ)) *
    prodExc K e j).sum

/-- The numerator of the recovered coefficient. -/
def recNumZ (K : ℕ) (P : List ℤ) (k : ℕ) : ℤ :=
  (K.choose k : ℤ) * ((List.range (K - k + 1)).map fun j =>
    sgn j * ((K - k).choose j : ℤ) * TjZ K P j).sum

/-- The recovered coefficient, by exact division. -/
def recoverDZ (K : ℕ) (P : List ℤ) (k : ℕ) : ℤ :=
  (Rat.divInt (recNumZ K P k) (((K.factorial) ^ 2 : ℕ) : ℤ)).num

theorem TjZ_eq (K : ℕ) (P : List ℤ) (j : ℕ) :
    (TjZ K P j : ℚ) = Tj K (fun e => (P.getD e 0 : ℚ)) j := by
  unfold TjZ Tj
  rw [sum_range_list]
  push_cast
  apply sum_congr rfl
  intro e he
  rw [sgn_eq, prodExc_eq K e j (Nat.lt_succ_iff.1 (mem_range.1 he))]

theorem recNumZ_eq (K : ℕ) (P : List ℤ) (k : ℕ) :
    (recNumZ K P k : ℚ) / ((K.factorial : ℚ) ^ 2) = recoverD K (fun e => (P.getD e 0 : ℚ)) k := by
  unfold recNumZ recoverD
  rw [sum_range_list]
  push_cast
  rw [div_eq_mul_inv, mul_comm, ← mul_assoc, ← div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [sgn_eq, TjZ_eq]

theorem num_of_eq_int {r : ℚ} {z : ℤ} (h : r = z) : r.num = z := by rw [h, Rat.num_intCast]

theorem recoverDZ_spec (K : ℕ) (P : List ℤ) (k : ℕ) (z : ℤ)
    (h : recoverD K (fun e => (P.getD e 0 : ℚ)) k = z) : recoverDZ K P k = z := by
  unfold recoverDZ
  apply num_of_eq_int
  rw [Rat.divInt_eq_div, ← h, ← recNumZ_eq]
  push_cast; rfl

theorem recoverD_congr (K : ℕ) (P P' : ℕ → ℚ) (h : ∀ e ≤ K, P e = P' e) (k : ℕ) :
    recoverD K P k = recoverD K P' k := by
  unfold recoverD Tj
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  intro e he
  rw [h e (Nat.lt_succ_iff.1 (mem_range.1 he))]

theorem TjZ_poly : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => TjZ p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encIntBin)) encUnary) encIntBin := by
  unfold TjZ
  have hr : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => List.range (p.1.1 + 1))
      (encPair (encPair encUnary (encList encIntBin)) encUnary) (encList encUnary) := by polytime
  have hget : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => q.1.1.2.getD q.2 0)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have hsgn : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => sgn (q.1.1.1 - q.2))
      (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary) encIntBin :=
    sgn_poly.comp (by polytime)
  have hch : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => ((q.1.1.1.choose q.2 : ℕ) : ℤ))
      (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' (by polytime)
      (by polytime))
  have hpe : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => prodExc q.1.1.1 q.2 q.1.2)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary) encIntBin :=
    prodExc_poly.comp (g := fun q : ((ℕ × List ℤ) × ℕ) × ℕ => ((q.1.1.1, q.2), q.1.2)) (by polytime)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ =>
      q.1.1.2.getD q.2 0 * (sgn (q.1.1.1 - q.2) * ((q.1.1.1.choose q.2 : ℕ) : ℤ)) *
        prodExc q.1.1.1 q.2 q.1.2)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.intBin_mul.comp
      (hget.prod (ComputableInPolyTime.intBin_mul.comp (hsgn.prod hch)))).prod hpe)
  have hmap := ComputableInPolyTime.mapWithInput (f := fun (p : (ℕ × List ℤ) × ℕ) (e : ℕ) =>
      p.1.2.getD e 0 * (sgn (p.1.1 - e) * ((p.1.1.choose e : ℕ) : ℤ)) * prodExc p.1.1 e p.2)
    hr hbody
  exact ComputableInPolyTime.intBin_sum.comp hmap

abbrev encKPk := encPair (encPair encUnary (encList encIntBin)) encUnary

theorem recNumZ_poly : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => recNumZ p.1.1 p.1.2 p.2)
    encKPk encIntBin := by
  unfold recNumZ
  have hr : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => List.range (p.1.1 - p.2 + 1))
      encKPk (encList encUnary) := by polytime
  have hsgn : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => sgn q.2)
      (encPair encKPk encUnary) encIntBin := sgn_poly.comp (by polytime)
  have hch : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ =>
      (((q.1.1.1 - q.1.2).choose q.2 : ℕ) : ℤ)) (encPair encKPk encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' (by polytime)
      (by polytime))
  have hT : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ => TjZ q.1.1.1 q.1.1.2 q.2)
      (encPair encKPk encUnary) encIntBin :=
    TjZ_poly.comp (g := fun q : ((ℕ × List ℤ) × ℕ) × ℕ => ((q.1.1.1, q.1.1.2), q.2)) (by polytime)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × ℕ =>
      sgn q.2 * (((q.1.1.1 - q.1.2).choose q.2 : ℕ) : ℤ) * TjZ q.1.1.1 q.1.1.2 q.2)
      (encPair encKPk encUnary) encIntBin :=
    ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.intBin_mul.comp
      (hsgn.prod hch)).prod hT)
  have hmap := ComputableInPolyTime.mapWithInput (f := fun (p : (ℕ × List ℤ) × ℕ) (j : ℕ) =>
      sgn j * (((p.1.1 - p.2).choose j : ℕ) : ℤ) * TjZ p.1.1 p.1.2 j) hr hbody
  have hsum := ComputableInPolyTime.intBin_sum.comp hmap
  have hc : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => ((p.1.1.choose p.2 : ℕ) : ℤ))
      encKPk encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' (by polytime)
      (by polytime))
  exact ComputableInPolyTime.intBin_mul.comp (hc.prod hsum)

theorem recoverDZ_poly : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => recoverDZ p.1.1 p.1.2 p.2)
    encKPk encIntBin := by
  unfold recoverDZ
  have hden : ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => (((p.1.1.factorial) ^ 2 : ℕ) : ℤ))
      encKPk encIntBin := by polytime
  exact ComputableInPolyTime.rat_num.comp (ComputableInPolyTime.rat_divInt' recNumZ_poly hden)

/-- The recovered last coefficient, in integers. -/
def recoverPZ (M : ℕ) (N : List ℤ) : ℤ :=
  (Rat.divInt (TjZ M N M) ((M.factorial : ℤ) * (sgn M * (M.factorial : ℤ)))).num

theorem recoverP_eq_Tj (M : ℕ) (N : ℕ → ℚ) :
    recoverP M N = Tj M N M / (M.factorial * ((-1) ^ M * M.factorial)) := rfl

theorem recoverPZ_spec (M : ℕ) (N : List ℤ) (z : ℤ)
    (h : recoverP M (fun e => (N.getD e 0 : ℚ)) = z) : recoverPZ M N = z := by
  unfold recoverPZ
  apply num_of_eq_int
  rw [Rat.divInt_eq_div, ← h, recoverP_eq_Tj, ← TjZ_eq]
  push_cast
  rw [sgn_eq]

theorem recoverPZ_poly : ComputableInPolyTime (fun p : ℕ × List ℤ => recoverPZ p.1 p.2)
    (encPair encUnary (encList encIntBin)) encIntBin := by
  unfold recoverPZ
  have hT : ComputableInPolyTime (fun p : ℕ × List ℤ => TjZ p.1 p.2 p.1)
      (encPair encUnary (encList encIntBin)) encIntBin :=
    TjZ_poly.comp (g := fun p : ℕ × List ℤ => ((p.1, p.2), p.1)) (by polytime)
  have hs : ComputableInPolyTime (fun p : ℕ × List ℤ => sgn p.1)
      (encPair encUnary (encList encIntBin)) encIntBin := sgn_poly.comp (by polytime)
  have hf : ComputableInPolyTime (fun p : ℕ × List ℤ => ((p.1.factorial : ℕ) : ℤ))
      (encPair encUnary (encList encIntBin)) encIntBin := by polytime
  have hden : ComputableInPolyTime (fun p : ℕ × List ℤ =>
      ((p.1.factorial : ℤ) * (sgn p.1 * (p.1.factorial : ℤ))))
      (encPair encUnary (encList encIntBin)) encIntBin :=
    ComputableInPolyTime.intBin_mul.comp (hf.prod (ComputableInPolyTime.intBin_mul.comp (hs.prod hf)))
  exact ComputableInPolyTime.rat_num.comp (ComputableInPolyTime.rat_divInt' hT hden)

end Problem
