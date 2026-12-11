import Proof.Defs
import Proof.Rank

/-!
# Shape of the instance and reduction of the count to the clause rows

All rows of the matrix have `nc φ` entries; the instance is well formed; for a weight vector `u`,
the last row (a zero row) is among the top `k` exactly when `u` hits every clause row. The count
of the instance is then `2 ^ m · a + S`, where `S` is the number of weight vectors hitting all
clause rows.
-/

namespace Red

open Problem Cslib.Logic.PL

lemma length_row_range {N : ℕ} (f : ℕ → Bool) : ((List.range N).map f).length = N := by simp

lemma clauseRows_length (φ : CNF ℕ) : ∀ R ∈ clauseRows φ, R.length = nc φ := by
  intro R hR
  simp only [clauseRows, gadRows, gadRowsI, gadPair, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | ⟨C, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, j, -, rfl | rfl⟩ <;>
    simp [dRow, clauseRow, varRow, gadRow]

lemma zeroRow_eq (φ : CNF ℕ) : zeroRow φ = List.replicate (nc φ) false := by
  simp [zeroRow]

lemma matrix_length' (k : ℕ) (φ : CNF ℕ) : ∀ R ∈ matrix k φ, R.length = nc φ := by
  intro R hR
  simp only [matrix, List.mem_append, List.mem_replicate, List.mem_singleton] at hR
  rcases hR with ⟨-, rfl⟩ | hR | rfl
  · simp [zeroRow_eq]
  · exact clauseRows_length φ R hR
  · simp [zeroRow_eq]

lemma numCols_reduce (k : ℕ) (φ : CNF ℕ) : (reduce k φ).numCols = nc φ := by
  unfold Instance.numCols reduce
  dsimp only
  have hne : matrix k φ ≠ [] := by simp [matrix]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rw [hl, List.headD_cons]
  exact matrix_length' k φ a (by rw [hl]; exact List.mem_cons_self)

lemma valid_reduce (k : ℕ) (φ : CNF ℕ) : (reduce k φ).valid = true := by
  have h := numCols_reduce k φ
  unfold Instance.valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨fun R hR => ?_, ?_⟩, ?_⟩
  · rw [h]; exact matrix_length' k φ R hR
  · simp [reduce, matrix]; omega
  · simp [reduce, Instance.numRows]

lemma matrix_length (k : ℕ) (φ : CNF ℕ) :
    (matrix k φ).length = (k - 1) + (clauseRows φ).length + 1 := by
  simp [matrix]; omega

/-- Rows weighted by a Boolean vector. -/
def hitRow (w R : List Bool) : List Bool := List.zipWith (· && ·) R w

lemma toQ_mul (a b : Bool) : toQ a * toQ b = toQ (a && b) := by
  cases a <;> cases b <;> simp [toQ]

lemma weighted_reduce (k : ℕ) (φ : CNF ℕ) {N : ℕ} (u : Fin N → Bool) :
    weighted (reduce k φ).qmatrix (weightVector u) =
      (matrix k φ).map (fun R => (hitRow (List.ofFn u) R).map toQ) := by
  have hw : weightVector u = (List.ofFn u).map toQ := by
    simp [weightVector, List.map_ofFn, Function.comp_def, toQ]
  simp only [weighted, Instance.qmatrix, reduce, hw, List.map_map]
  apply List.map_congr_left
  intro R _
  simp only [Function.comp_apply, hitRow, List.map_zipWith, List.zipWith_map]
  congr 1
  funext a b; rw [← toQ_mul]; rfl

/-- The last row is among the top `k` (for `k ≥ 1`) exactly when the weight vector hits every
clause row. -/
lemma ranking_reduce_le_iff (r : RankingFunction) {k : ℕ} (hk : 1 ≤ k) (φ : CNF ℕ)
    (w : List Bool) (hw : w.length = nc φ) :
    ranking r ((matrix k φ).map (fun R => (hitRow w R).map toQ)) ((matrix k φ).length - 1) ≤ k ↔
      ∀ R ∈ clauseRows φ, (hitRow w R).any id = true := by
  set Ls := (List.replicate (k - 1) (zeroRow φ) ++ clauseRows φ).map (hitRow w) with hLs
  have hz : hitRow w (zeroRow φ) = List.replicate (nc φ) false := by
    rw [zeroRow_eq]
    apply List.ext_getElem (by simp [hitRow, hw])
    intro i h1 h2
    simp [hitRow]
  have hM : (matrix k φ).map (fun R => (hitRow w R).map toQ) =
      (Ls ++ [List.replicate (nc φ) false]).map (fun l => l.map toQ) := by
    simp only [matrix, hLs, List.map_append, List.map_map, ← hz]
    simp [Function.comp_def]
  have hlen : (matrix k φ).length - 1 = Ls.length := by
    rw [matrix_length]; simp [hLs]
  have hall : ∀ l ∈ Ls, l.length = nc φ := by
    intro l hl
    simp only [hLs, List.mem_map] at hl
    obtain ⟨R, hR, rfl⟩ := hl
    have : R.length = nc φ := by
      simp only [List.mem_append, List.mem_replicate] at hR
      rcases hR with ⟨-, rfl⟩ | hR
      · simp [zeroRow_eq]
      · exact clauseRows_length φ R hR
    simp [hitRow, this, hw]
  rw [hM, hlen, ranking_last r Ls (nc φ) hall]
  have hcount : Ls.countP (fun l => !l.any id) =
      (k - 1) + (clauseRows φ).countP (fun R => !(hitRow w R).any id) := by
    simp only [hLs, List.map_append, List.countP_append, List.countP_map, List.map_replicate, hz]
    simp [List.countP_replicate, Function.comp_def]
  rw [hcount]
  constructor
  · intro h R hR
    have h0 : (clauseRows φ).countP (fun R => !(hitRow w R).any id) = 0 := by omega
    rw [List.countP_eq_zero] at h0
    simpa using h0 R hR
  · intro h
    have h0 : (clauseRows φ).countP (fun R => !(hitRow w R).any id) = 0 := by
      rw [List.countP_eq_zero]
      intro R hR
      simp [h R hR]
    omega

end Red

namespace Red

open Problem Cslib.Logic.PL

/-- The count of the instance is `2 ^ m · a + S` for some `a`, where `S` is the number of weight
vectors hitting every clause row. -/
lemma count_reduce (p : Param) (φ : CNF ℕ) :
    ∃ a : ℕ, count p (reduce p.k φ) = 2 ^ (reduce p.k φ).numCols * a +
      (Finset.univ.filter (fun u : Fin (reduce p.k φ).numCols → Bool =>
        ∀ R ∈ clauseRows φ, (hitRow (List.ofFn u) R).any id = true)).card := by
  set x := reduce p.k φ with hx
  set G := fun u : Fin x.numCols → Bool =>
    ∀ R ∈ clauseRows φ, (hitRow (List.ofFn u) R).any id = true with hG
  have hk : 1 ≤ (p.k : ℕ) := p.k.pos
  have hrow : x.row - 1 = (matrix p.k φ).length - 1 := rfl
  have heff : ∀ u, effect p x u = (if G u then 1 else 0) -
      (if ranking p.ranking x.qmatrix (x.row - 1) ≤ (p.k : ℕ) then 1 else 0) := by
    intro u
    unfold effect topMembership
    rw [weighted_reduce, hrow]
    congr 1
    exact if_congr (ranking_reduce_le_iff p.ranking hk φ (List.ofFn u)
      (by rw [List.length_ofFn, hx, numCols_reduce])) rfl rfl
  unfold count
  simp only [show x.valid = true from valid_reduce _ φ, ↓reduceIte]
  simp_rw [heff]
  have hcard : ∑ u : Fin x.numCols → Bool, (if G u then (1 : ℤ) else 0) =
      ((Finset.univ.filter G).card : ℤ) := by
    rw [Finset.sum_boole]
  have huniv : ((Finset.univ : Finset (Fin x.numCols → Bool)).card : ℤ) = 2 ^ x.numCols := by
    simp
  split_ifs with h0
  · refine ⟨0, ?_⟩
    have : ∑ u : Fin x.numCols → Bool, (1 + ((if G u then (1 : ℤ) else 0) - 1)) =
        ((Finset.univ.filter G).card : ℤ) := by
      rw [← hcard]; congr 1; funext u; ring
    rw [this, Int.toNat_natCast, mul_zero, zero_add]
  · refine ⟨1, ?_⟩
    have : ∑ u : Fin x.numCols → Bool, (1 + ((if G u then (1 : ℤ) else 0) - 0)) =
        ((2 ^ x.numCols * 1 + (Finset.univ.filter G).card : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib]
      simp only [sub_zero, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      push_cast
      simp
    rw [this, Int.toNat_natCast]

end Red
