import Proof.Mono

/-!
# The sum of distances of a `4 N`-subset of a block is at most `sig2`
-/

namespace Thm57

open Finset

/-- `Mn x - base x`. -/
def Dl (x : ℕ) : ℤ := (Mn x : ℤ) - base x

/-- The deficit of an ordered pair of points `j, j'` of cluster `c`. -/
def Ecl (D : ℤ) (c j j' : ℕ) : ℤ := if j = j' then 0 else D - 2 * (3 * c + kind j j')

/-- The cluster inequality, by enumerating the subsets of a cluster. -/
theorem cluster_bound (D : ℤ) (c : ℕ) (hD : 24 * (c : ℤ) + 20 ≤ D) (b : ℕ → Bool) :
    12 * D - 12 * (6 * c + 5) + 6 * D * ((∑ j ∈ range 5, (if b j = true then (1 : ℤ) else 0)) - 4)
      ≤ ∑ j ∈ range 5, ∑ j' ∈ range 5, (if b j = true ∧ b j' = true then Ecl D c j j' else 0) ∧
    ((∑ j ∈ range 5, (if b j = true then (1 : ℤ) else 0)) = 4 →
      ∑ j ∈ range 5, ∑ j' ∈ range 5, (if b j = true ∧ b j' = true then Ecl D c j j' else 0) =
        12 * D - 12 * (6 * c + 5)) := by
  simp only [sum_range_succ, sum_range_zero, Ecl, kind]
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;> cases h4 : b 4 <;>
    simp <;> omega

/-- The deficit of an ordered pair. -/
def Ep (a b : ℕ) : ℤ := if a = b then 0 else (Mn (blk a) : ℤ) - Unum a b

theorem Unum_decomp {a b x : ℕ} (ha : blk a = x) :
    (Unum a b : ℤ) = (if a = b then 0 else (Mn x : ℤ)) - (if cl a = cl b then Ep a b else 0) := by
  subst ha
  unfold Ep
  by_cases hab : a = b
  · subst hab; simp [Unum]
  · by_cases hc : cl a = cl b
    · simp [hab, hc]
    · simp [hab, hc, Unum_cross hab hc]

theorem Ep_pair (x c j j' : ℕ) (hj : j < 5) (hj' : j' < 5) :
    Ep (Nat.pair x (5 * c + j)) (Nat.pair x (5 * c + j')) = Ecl (Dl x) c j j' := by
  unfold Ep Ecl Dl
  by_cases h : j = j'
  · subst h; simp
  · have hne : Nat.pair x (5 * c + j) ≠ Nat.pair x (5 * c + j') := by
      intro e; have := congrArg ix e; simp [ix_pair] at this; omega
    have hcl : cl (Nat.pair x (5 * c + j)) = cl (Nat.pair x (5 * c + j')) := by
      simp [cl, ix_pair]; omega
    rw [if_neg hne, if_neg h, Unum_clus hne hcl]
    have h1 : cl (Nat.pair x (5 * c + j)) = c := by simp [cl, ix_pair]; omega
    have h2 : pt (Nat.pair x (5 * c + j)) = j := by simp [pt, ix_pair]; omega
    have h3 : pt (Nat.pair x (5 * c + j')) = j' := by simp [pt, ix_pair]; omega
    rw [h1, h2, h3, blk_pair]
    push_cast; ring

/-- Sums over the part of a set of block `x` in cluster `c`, by points. -/
theorem sum_cluster {A : Finset ℕ} {x c : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x)
    (g : ℕ → ℤ) :
    ∑ a ∈ A, (if cl a = c then g a else 0) =
      ∑ j ∈ range 5, if Nat.pair x (5 * c + j) ∈ A then g (Nat.pair x (5 * c + j)) else 0 := by
  rw [← sum_filter, ← sum_filter]
  have hinj : Set.InjOn (fun j => Nat.pair x (5 * c + j))
      ((range 5).filter (fun j => Nat.pair x (5 * c + j) ∈ A) : Set ℕ) := by
    intro j _ j' _ e
    have := congrArg ix e; simp [ix_pair] at this; omega
  have himg : A.filter (fun a => cl a = c) =
      ((range 5).filter (fun j => Nat.pair x (5 * c + j) ∈ A)).image
        (fun j => Nat.pair x (5 * c + j)) := by
    ext a
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨ha, hc⟩
      refine ⟨pt a, ⟨pt_lt a, ?_⟩, ?_⟩
      · have : Nat.pair x (5 * c + pt a) = a :=
          eq_of_blk_ix (by rw [blk_pair, (hA a ha).2]) (by rw [ix_pair, ix_eq a, hc])
        rw [this]; exact ha
      · exact eq_of_blk_ix (by rw [blk_pair, (hA a ha).2]) (by rw [ix_pair, ix_eq a, hc])
    · rintro ⟨j, ⟨hj, hjA⟩, rfl⟩
      exact ⟨hjA, by simp [cl, ix_pair]; omega⟩
  rw [himg, sum_image hinj]

theorem card_cluster {A : Finset ℕ} {x c : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x) :
    ((A.filter (fun a => cl a = c)).card : ℤ) =
      ∑ j ∈ range 5, if Nat.pair x (5 * c + j) ∈ A then (1 : ℤ) else 0 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  have := sum_cluster hA (c := c) (fun _ => (1 : ℤ))
  simpa using this

/-- The deficit inside cluster `c`. -/
def Fc (A : Finset ℕ) (c : ℕ) : ℤ :=
  ∑ a ∈ A, ∑ b ∈ A, if cl a = c ∧ cl b = c then Ep a b else 0

theorem Fc_eq {A : Finset ℕ} {x c : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x) :
    Fc A c = ∑ j ∈ range 5, ∑ j' ∈ range 5,
      (if (decide (Nat.pair x (5 * c + j) ∈ A)) = true ∧
          (decide (Nat.pair x (5 * c + j') ∈ A)) = true then Ecl (Dl x) c j j' else 0) := by
  unfold Fc
  have e1 : ∀ a, (∑ b ∈ A, if cl a = c ∧ cl b = c then Ep a b else 0) =
      if cl a = c then ∑ b ∈ A, (if cl b = c then Ep a b else 0) else 0 := by
    intro a
    by_cases h : cl a = c <;> simp [h]
  simp_rw [e1]
  rw [sum_cluster hA]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [sum_cluster hA]
  by_cases hjA : Nat.pair x (5 * c + j) ∈ A
  · simp only [hjA, if_true, decide_true, true_and]
    refine sum_congr rfl fun j' hj' => ?_
    rw [mem_range] at hj'
    by_cases hj'A : Nat.pair x (5 * c + j') ∈ A
    · simp [hj'A, Ep_pair x c j j' hj hj']
    · simp [hj'A]
  · simp [hjA]

theorem Dl_ge {x c : ℕ} (hc : c < NN x) : 24 * (c : ℤ) + 20 ≤ Dl x := by
  unfold Dl Mn base
  push_cast
  have : (c : ℤ) + 1 ≤ NN x := by exact_mod_cast hc
  have hx : (0 : ℤ) ≤ x := by positivity
  nlinarith

theorem Fc_bound {A : Finset ℕ} {x c : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x) (hc : c < NN x) :
    12 * Dl x - 12 * (6 * c + 5) + 6 * Dl x * (((A.filter (fun a => cl a = c)).card : ℤ) - 4)
      ≤ Fc A c ∧
    ((A.filter (fun a => cl a = c)).card = 4 → Fc A c = 12 * Dl x - 12 * (6 * c + 5)) := by
  have h := cluster_bound (Dl x) c (Dl_ge hc) (fun j => decide (Nat.pair x (5 * c + j) ∈ A))
  have hcard := card_cluster hA (c := c)
  simp only [decide_eq_true_eq] at h
  rw [Fc_eq hA, hcard]
  simp only [decide_eq_true_eq]
  refine ⟨h.1, fun h4 => h.2 ?_⟩
  rw [← hcard]; exact_mod_cast h4

/-- Decomposition of the sum of numerators. -/
theorem SigN_decomp {A : Finset ℕ} {x : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x) :
    (SigN A : ℤ) = (Mn x : ℤ) * ((A.card : ℤ) ^ 2 - A.card) -
      ∑ c ∈ range (NN x), Fc A c := by
  unfold SigN
  push_cast
  have hcl : ∀ a ∈ A, cl a < NN x := fun a ha => by
    have := cl_lt (hA a ha).1; rwa [(hA a ha).2] at this
  have e1 : ∀ a ∈ A, ∀ b ∈ A, (Unum a b : ℤ) =
      (if a = b then 0 else (Mn x : ℤ)) -
        ∑ c ∈ range (NN x), (if cl a = c ∧ cl b = c then Ep a b else 0) := by
    intro a ha b hb
    rw [Unum_decomp (hA a ha).2]
    congr 1
    by_cases h : cl a = cl b
    · rw [sum_eq_single (cl a)]
      · simp [h]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hn; exact absurd (mem_range.mpr (hcl a ha)) hn
    · rw [if_neg h, sum_eq_zero]; intro c _
      rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => e1 a ha b hb]
  simp only [sum_sub_distrib]
  unfold Fc
  have e3 : (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ range (NN x),
      (if cl a = c ∧ cl b = c then Ep a b else 0)) =
      ∑ c ∈ range (NN x), ∑ a ∈ A, ∑ b ∈ A, (if cl a = c ∧ cl b = c then Ep a b else 0) := by
    calc _ = ∑ a ∈ A, ∑ c ∈ range (NN x), ∑ b ∈ A,
          (if cl a = c ∧ cl b = c then Ep a b else 0) := sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  rw [e3]
  congr 1
  · have : ∀ a ∈ A, (∑ b ∈ A, if a = b then (0 : ℤ) else (Mn x : ℤ)) = (A.card - 1) * Mn x := by
      intro a ha
      rw [← sum_erase_add _ _ ha]
      simp only [if_true]
      rw [sum_congr rfl (fun b hb => if_neg (Ne.symm (ne_of_mem_erase hb)))]
      rw [sum_const, card_erase_of_mem ha]
      simp only [nsmul_eq_mul, add_zero]
      rw [Nat.cast_sub (card_pos.mpr ⟨a, ha⟩)]
      push_cast; ring
    rw [sum_congr rfl this, sum_const]
    simp only [nsmul_eq_mul]; ring

/-- The bound on the sum of numerators. -/
theorem SigN_le {A : Finset ℕ} {x : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x)
    (hcard : A.card = 4 * NN x) : SigN A ≤ sig2 x := by
  have hd := SigN_decomp hA
  have hsum : ∑ c ∈ range (NN x), (12 * Dl x - 12 * (6 * c + 5) +
      6 * Dl x * (((A.filter (fun a => cl a = c)).card : ℤ) - 4)) ≤
      ∑ c ∈ range (NN x), Fc A c :=
    sum_le_sum fun c hc => (Fc_bound hA (mem_range.mp hc)).1
  have hcards : ∑ c ∈ range (NN x), ((A.filter (fun a => cl a = c)).card : ℤ) = A.card := by
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := cl) (t := range (NN x))]
    intro a ha; have := cl_lt (hA a ha).1; rw [(hA a ha).2] at this; simpa using this
  have hgauss : (∑ c ∈ range (NN x), (c : ℤ)) * 2 = (NN x : ℤ) * ((NN x : ℤ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) (Finset.sum_range_id_mul_two (NN x))
    have h2 := two_le_NN x
    push_cast [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ NN x)] at this
    linarith
  have hlin : ∑ c ∈ range (NN x), (12 * Dl x - 12 * (6 * c + 5) +
      6 * Dl x * (((A.filter (fun a => cl a = c)).card : ℤ) - 4)) =
      (NN x : ℤ) * (-12 * Dl x - 60) - 72 * (∑ c ∈ range (NN x), (c : ℤ))
        + 6 * Dl x * (∑ c ∈ range (NN x), ((A.filter (fun a => cl a = c)).card : ℤ)) := by
    have e : ∀ c ∈ range (NN x), (12 * Dl x - 12 * (6 * (c : ℤ) + 5) +
        6 * Dl x * (((A.filter (fun a => cl a = c)).card : ℤ) - 4)) =
        (-12 * Dl x - 60) + (-72 * (c : ℤ) + 6 * Dl x * ((A.filter (fun a => cl a = c)).card : ℤ)) :=
      fun c _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum]
    ring
  have hfin : (SigN A : ℤ) ≤ sig2 x := by
    have h2 := two_le_NN x
    rw [hlin, hcards, hcard] at hsum
    unfold sig2
    push_cast [Nat.cast_sub (by omega : 1 ≤ NN x)]
    rw [hd, hcard]
    unfold Dl at hsum
    push_cast at hsum ⊢
    nlinarith [hgauss]
  exact_mod_cast hfin

/-- The equality case: four elements in every cluster. -/
theorem SigN_eq {A : Finset ℕ} {x : ℕ} (hA : ∀ a ∈ A, valid a ∧ blk a = x)
    (h4 : ∀ c < NN x, (A.filter (fun a => cl a = c)).card = 4) :
    A.card = 4 * NN x ∧ SigN A = sig2 x := by
  have hcardN : A.card = 4 * NN x := by
    rw [card_eq_sum_card_fiberwise (f := cl) (t := range (NN x))]
    · rw [sum_congr rfl fun c hc => h4 c (mem_range.mp hc)]; simp [mul_comm]
    · intro a ha; have := cl_lt (hA a ha).1; rw [(hA a ha).2] at this; simpa using this
  refine ⟨hcardN, ?_⟩
  have hd := SigN_decomp hA
  have hF : ∑ c ∈ range (NN x), Fc A c = ∑ c ∈ range (NN x), (12 * Dl x - 12 * (6 * (c : ℤ) + 5)) :=
    sum_congr rfl fun c hc => (Fc_bound hA (mem_range.mp hc)).2 (h4 c (mem_range.mp hc))
  have hgauss : (∑ c ∈ range (NN x), (c : ℤ)) * 2 = (NN x : ℤ) * ((NN x : ℤ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) (Finset.sum_range_id_mul_two (NN x))
    have h2 := two_le_NN x
    push_cast [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ NN x)] at this
    linarith
  have hlin : ∑ c ∈ range (NN x), (12 * Dl x - 12 * (6 * (c : ℤ) + 5)) =
      (NN x : ℤ) * (12 * Dl x - 60) - 72 * (∑ c ∈ range (NN x), (c : ℤ)) := by
    have e : ∀ c ∈ range (NN x), (12 * Dl x - 12 * (6 * (c : ℤ) + 5)) =
        (12 * Dl x - 60) + (-72 * (c : ℤ)) := fun c _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    ring
  have hfin : (SigN A : ℤ) = sig2 x := by
    have h2 := two_le_NN x
    rw [hd, hF, hlin, hcardN]
    unfold sig2 Dl
    push_cast [Nat.cast_sub (by omega : 1 ≤ NN x)]
    linear_combination (36 : ℤ) * hgauss
  exact_mod_cast hfin

end Thm57
