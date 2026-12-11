import Proof.Defs
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Subsets of cells of weight exactly `d` are perfect matchings

For a table `A` with `n` rows, a set `E` of cells `k < n²` has total weight `capOf n` exactly when
it is the set of cells `n i + σ i` of a permutation `σ` all of whose entries `A[i][σ i]` are
`true`. The weights are base-`2^B` numbers with digits `1` in the row position `i` and in the column
position `n + j`; since a set of at most `n²` cells has every digit below `2^B`, the sum equals
`∑_{c < 2n} 2^{B c}` exactly when every row and every column is hit once.
-/

namespace Proof

open Finset Cslib.Complexity

theorem sum_range_list (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ c ∈ range m, f c := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem capOf_eq (n : ℕ) : capOf n = ∑ c ∈ range (2 * n), 2 ^ (blk n * c) :=
  sum_range_list _ _

/-- Uniqueness of base-`b` digits. -/
theorem digits_unique {b : ℕ} (hb : 0 < b) : ∀ (m : ℕ) (x y : ℕ → ℕ), (∀ c < m, x c < b) →
    (∀ c < m, y c < b) →
    ∑ c ∈ range m, x c * b ^ c = ∑ c ∈ range m, y c * b ^ c → ∀ c < m, x c = y c := by
  intro m
  induction m with
  | zero => intro x y _ _ _ c hc; omega
  | succ m ih =>
    intro x y hx hy h c hc
    have hsplit : ∀ z : ℕ → ℕ, ∑ c ∈ range (m + 1), z c * b ^ c =
        b * ∑ c ∈ range m, z (c + 1) * b ^ c + z 0 := by
      intro z
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      congr 1
      refine sum_congr rfl fun _ _ => ?_
      ring
    rw [hsplit, hsplit] at h
    have hx0 := hx 0 (by omega)
    have hy0 := hy 0 (by omega)
    have hmod := congrArg (· % b) h
    have hdiv := congrArg (· / b) h
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hmod
    simp only [Nat.mul_add_div hb, Nat.div_eq_of_lt hx0, Nat.div_eq_of_lt hy0,
      add_zero] at hdiv
    rcases c with _ | c
    · exact hmod
    · exact ih (fun c => x (c + 1)) (fun c => y (c + 1)) (fun c hc => hx _ (by omega))
        (fun c hc => hy _ (by omega)) hdiv c (by omega)

theorem cell_div {n i j : ℕ} (hj : j < n) : (n * i + j) / n = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

theorem cell_mod {n i j : ℕ} (hj : j < n) : (n * i + j) % n = j := by
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]

/-- A permutation is *good* when all its entries are `true`: a perfect matching. -/
def Good (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) : Prop :=
  ∀ i : Fin A.length, A[i].getD (σ i) false = true

/-- The cells `n i + σ i` of a permutation. -/
def cells (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) : Finset ℕ :=
  univ.image fun i : Fin A.length => A.length * (i : ℕ) + σ i

/-- The sets of cells of weight exactly `d`. -/
def sols (A : List (List Bool)) : Finset (Finset ℕ) :=
  (range (A.length * A.length)).powerset.filter
    fun E => ∑ k ∈ E, edgeWeight A k = capOf A.length

theorem cellMap_injective (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) :
    Function.Injective fun i : Fin A.length => A.length * (i : ℕ) + σ i := by
  intro i i' h
  have := congrArg (· / A.length) h
  simp only [cell_div (σ i).2, cell_div (σ i').2] at this
  exact Fin.ext this

theorem card_cells (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) :
    (cells A σ).card = A.length := by
  rw [cells, card_image_of_injective _ (cellMap_injective A σ), card_univ, Fintype.card_fin]

theorem cells_injective (A : List (List Bool)) : Function.Injective (cells A) := by
  intro σ τ h
  ext i
  have hmem : A.length * (i : ℕ) + σ i ∈ cells A τ := by
    rw [← h]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨i', -, hi'⟩ := mem_image.mp hmem
  have hd := congrArg (· / A.length) hi'
  have hm := congrArg (· % A.length) hi'
  simp only [cell_div (σ i).2, cell_div (τ i').2, cell_mod (σ i).2, cell_mod (τ i').2] at hd hm
  have : i' = i := Fin.ext hd
  subst this
  exact hm.symm

theorem getD_table (A : List (List Bool)) (i : Fin A.length) : A.getD i [] = A[i] :=
  List.getD_eq_getElem _ _ i.2

theorem edgeWeight_cell (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length))
    (hσ : Good A σ) (i : Fin A.length) :
    edgeWeight A (A.length * (i : ℕ) + σ i) =
      2 ^ (blk A.length * i) + 2 ^ (blk A.length * (A.length + σ i)) := by
  rw [edgeWeight, cell_div (σ i).2, cell_mod (σ i).2, getD_table]
  simp only [hσ i, ↓reduceIte]

theorem sum_cells (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) (hσ : Good A σ) :
    ∑ k ∈ cells A σ, edgeWeight A k = capOf A.length := by
  rw [cells, sum_image fun i _ i' _ h => cellMap_injective A σ h]
  simp only [edgeWeight_cell A σ hσ, sum_add_distrib]
  rw [Equiv.sum_comp σ (fun j : Fin A.length => 2 ^ (blk A.length * (A.length + (j : ℕ)))),
    Fin.sum_univ_eq_sum_range (fun c => 2 ^ (blk A.length * c)),
    Fin.sum_univ_eq_sum_range (fun c => 2 ^ (blk A.length * (A.length + c))),
    capOf_eq, two_mul, sum_range_add]

theorem cells_subset (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) :
    cells A σ ⊆ range (A.length * A.length) := by
  intro k hk
  obtain ⟨i, -, rfl⟩ := mem_image.mp hk
  have h1 := (σ i).2
  have h2 := i.2
  rw [mem_range]
  calc A.length * (i : ℕ) + σ i < A.length * i + A.length := by omega
    _ = A.length * (i + 1) := by ring
    _ ≤ A.length * A.length := Nat.mul_le_mul_left _ h2


theorem exists_cells_of_mem_sols (A : List (List Bool)) {E : Finset ℕ} (hE : E ∈ sols A) :
    ∃ σ, Good A σ ∧ cells A σ = E := by
  obtain ⟨hsub, hsum⟩ : E ⊆ range (A.length * A.length) ∧
      ∑ k ∈ E, edgeWeight A k = capOf A.length := by
    simpa only [sols, mem_filter, mem_powerset] using hE
  set n := A.length with hn
  set B := blk n with hB
  have hlt : ∀ k ∈ E, k < n * n := fun k hk => mem_range.mp (hsub hk)
  have hpos : ∀ k ∈ E, 0 < n := fun k hk => by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := hlt k hk; rw [h] at this; omega
    · exact h
  have hrow : ∀ k ∈ E, k / n < n := fun k hk => Nat.div_lt_of_lt_mul (hlt k hk)
  have hcol : ∀ k ∈ E, k % n < n := fun k hk => Nat.mod_lt _ (hpos k hk)
  -- (a) every cell of `E` is an edge
  have hedge : ∀ k ∈ E, (A.getD (k / n) []).getD (k % n) false = true := by
    intro k hk
    by_contra h
    have hw : edgeWeight A k = capOf n + 1 := by rw [edgeWeight, ← hn]; simp only [h, ↓reduceIte]
    have := single_le_sum (f := edgeWeight A) (fun _ _ => Nat.zero_le _) hk
    omega
  -- (b) each weight as a digit vector
  have hw : ∀ k ∈ E, edgeWeight A k =
      ∑ c ∈ range (2 * n), if (k / n = c ∨ n + k % n = c) then 2 ^ (B * c) else 0 := by
    intro k hk
    have h1 := hrow k hk
    have h2 := hcol k hk
    rw [edgeWeight, ← hn]
    simp only [hedge k hk, ↓reduceIte]
    have hsplit : ∀ c, (if (k / n = c ∨ n + k % n = c) then 2 ^ (B * c) else 0) =
        (if k / n = c then 2 ^ (B * c) else 0) + (if n + k % n = c then 2 ^ (B * c) else 0) := by
      intro c
      by_cases e1 : k / n = c <;> by_cases e2 : n + k % n = c <;> simp [e1, e2]; omega
    rw [sum_congr rfl fun c _ => hsplit c, sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp only [mem_range, show k / n < 2 * n by omega, show n + k % n < 2 * n by omega,
      ↓reduceIte, hB]
  -- (c) the digit sums
  have hdig : ∑ c ∈ range (2 * n), (E.filter fun k => k / n = c ∨ n + k % n = c).card *
      (2 ^ B) ^ c = ∑ c ∈ range (2 * n), 1 * (2 ^ B) ^ c := by
    calc ∑ c ∈ range (2 * n), (E.filter fun k => k / n = c ∨ n + k % n = c).card * (2 ^ B) ^ c
        = ∑ c ∈ range (2 * n), ∑ k ∈ E,
            if (k / n = c ∨ n + k % n = c) then 2 ^ (B * c) else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, pow_mul]
      _ = ∑ k ∈ E, ∑ c ∈ range (2 * n),
            if (k / n = c ∨ n + k % n = c) then 2 ^ (B * c) else 0 := sum_comm
      _ = ∑ k ∈ E, edgeWeight A k := sum_congr rfl fun k hk => (hw k hk).symm
      _ = _ := by
          rw [hsum, capOf_eq]
          refine sum_congr rfl fun c _ => ?_
          rw [one_mul, pow_mul]
  -- (d) every digit is one
  have hcardE : E.card ≤ n * n := (card_le_card hsub).trans (card_range _).le
  have hbig : n * n < 2 ^ B := by
    have := Nat.lt_two_pow_self (n := n * n)
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp [hB, blk]))
  have hone := digits_unique (b := 2 ^ B) (by positivity) (2 * n)
    (fun c => (E.filter fun k => k / n = c ∨ n + k % n = c).card) (fun _ => 1)
    (fun c _ => ((card_filter_le _ _).trans hcardE).trans_lt hbig)
    (fun c _ => Nat.one_lt_two_pow (by simp [hB, blk])) hdig
  have hrow1 : ∀ i < n, (E.filter fun k => k / n = i).card = 1 := by
    intro i hi
    rw [← hone i (by omega)]
    congr 1
    refine filter_congr fun k hk => ?_
    have := hcol k hk
    omega
  have hcol1 : ∀ j < n, (E.filter fun k => k % n = j).card = 1 := by
    intro j hj
    rw [← hone (n + j) (by omega)]
    congr 1
    refine filter_congr fun k hk => ?_
    have := hrow k hk
    omega
  -- (e) the permutation
  have hex : ∀ i : Fin n, ∃ k, (E.filter fun k => k / n = i) = {k} :=
    fun i => card_eq_one.mp (hrow1 i i.2)
  choose r hr using hex
  have hrE : ∀ i, r i ∈ E ∧ r i / n = i := fun i => by
    have := hr i ▸ mem_singleton_self (r i)
    exact mem_filter.mp this
  let g : Fin n → Fin n := fun i => ⟨r i % n, hcol _ (hrE i).1⟩
  have ginj : Function.Injective g := by
    intro i i' h
    have h' : r i % n = r i' % n := congrArg Fin.val h
    obtain ⟨s, hs⟩ := card_eq_one.mp (hcol1 (r i % n) (hcol _ (hrE i).1))
    have m1 : r i ∈ E.filter fun k => k % n = r i % n := mem_filter.mpr ⟨(hrE i).1, rfl⟩
    have m2 : r i' ∈ E.filter fun k => k % n = r i % n := mem_filter.mpr ⟨(hrE i').1, h'.symm⟩
    rw [hs, mem_singleton] at m1 m2
    have : r i = r i' := m1.trans m2.symm
    apply Fin.ext
    rw [← (hrE i).2, ← (hrE i').2, this]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  have hσ : ∀ i, (σ i : ℕ) = r i % n := fun i => rfl
  have hcell : ∀ i : Fin n, n * (i : ℕ) + σ i = r i := by
    intro i
    rw [hσ, ← (hrE i).2]
    exact Nat.div_add_mod _ _
  refine ⟨σ, fun i => ?_, ?_⟩
  · have := hedge (r i) (hrE i).1
    rw [(hrE i).2, getD_table] at this
    rw [hσ]
    exact this
  · ext k
    simp only [cells, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hcell]
      exact (hrE i).1
    · intro hk
      refine ⟨⟨k / n, hrow k hk⟩, ?_⟩
      have hm : k ∈ E.filter fun k' => k' / n = ((⟨k / n, hrow k hk⟩ : Fin n) : ℕ) :=
        mem_filter.mpr ⟨hk, rfl⟩
      rw [hr, mem_singleton] at hm
      rw [hcell, ← hm]

instance (A : List (List Bool)) : DecidablePred (Good A) := fun σ => by
  unfold Good; infer_instance

theorem sols_eq (A : List (List Bool)) :
    sols A = (univ.filter (Good A)).image (cells A) := by
  ext E
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · exact exists_cells_of_mem_sols A
  · rintro ⟨σ, hσ, rfl⟩
    simp only [sols, mem_filter, mem_powerset]
    exact ⟨cells_subset A σ, sum_cells A σ hσ⟩

theorem card_sols (A : List (List Bool)) : (sols A).card = ZeroOnePermanent A := by
  rw [sols_eq, card_image_of_injective _ (cells_injective A), zeroOnePermanent_eq_card]
  rfl

theorem card_of_mem_sols (A : List (List Bool)) {E : Finset ℕ} (hE : E ∈ sols A) :
    E.card = A.length := by
  obtain ⟨σ, -, rfl⟩ := exists_cells_of_mem_sols A hE
  exact card_cells A σ

end Proof
