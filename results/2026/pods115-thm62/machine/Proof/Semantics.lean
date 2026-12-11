import Proof.Structure

namespace FNNRed
open Cslib.Logic.PL Problem

variable {ψ : CNF ℕ}

@[simp] theorem toReal_wt (z : ℤ) : (wt z).toReal = z := by
  simp [wt, Weight.toReal]

theorem preact_build (hH : Compact ψ) {u : ℕ} (hu : u < numN ψ) (g : ℕ → ℝ) :
    (build ψ).preact g u =
      (biasW ψ u).toReal + ((inEdges ψ u).map fun e => e.weight.toReal * g e.src).sum := by
  unfold Instance.preact Instance.biasOf
  rw [show (build ψ).edges = (List.range (numN ψ)).flatMap (inEdges ψ) from rfl,
    filter_flatMap_range (fun u e he => (inEdges_spec hH u e he).1) hu]
  congr 2
  simp only [build]
  rw [List.getD_eq_getElem _ _ (by simpa using hu)]
  simp

section Eval

variable (hH : Compact ψ) {x : ℝ} {g : ℕ → ℝ} (hg : (build ψ).IsEvaluation x g)
include hH hg

theorem g_zero : g 0 = x :=
  ((hg 0 (by rw [numNodes_build, numN_eq]; omega)).1 ((isSource_iff hH (by rw [numN_eq]; omega)).2
    rfl))

theorem g_hidden {u : ℕ} (hu0 : u ≠ 0) (hT : u < outNode ψ) :
    g u = max 0 ((biasW ψ u).toReal +
      ((inEdges ψ u).map fun e => e.weight.toReal * g e.src).sum) := by
  have hu : u < numN ψ := by rw [numN_eq]; omega
  rw [← preact_build hH hu]
  refine (hg u (by rw [numNodes_build]; exact hu)).2.2 ?_ ?_
  · rw [isSource_iff hH hu]; exact hu0
  · rw [isSink_iff hH hu]; omega

theorem g_nonneg {u : ℕ} (hu0 : u ≠ 0) (hT : u < outNode ψ) : 0 ≤ g u := by
  rw [g_hidden hH hg hu0 hT]; exact le_max_left _ _

theorem g_out : g (outNode ψ) = g (3 * ψ.vars.length + 2 * ψ.length + 1) := by
  have hu : outNode ψ < numN ψ := by rw [numN_eq]; omega
  have h := (hg _ (by rw [numNodes_build]; exact hu)).2.1
    (by rw [isSource_iff hH hu]; unfold outNode; omega) ((isSink_iff hH hu).2 rfl)
  rw [h, preact_build hH hu, inEdges_out]
  have hb : biasW ψ (outNode ψ) = wt 0 := by
    unfold biasW outNode
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hb]
  unfold outEdges
  rw [show outNode ψ = (3 * ψ.vars.length + 2 * ψ.length + 1) + 1 by unfold outNode; omega,
    List.range_succ]
  simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, toReal_wt]
  rw [List.sum_eq_zero]
  · simp
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    rw [if_neg (by omega)]
    simp

theorem g_r {i : ℕ} (hi : i < ψ.vars.length) : g (2 * i + 1) = max 0 (2 * g (2 * i) - 1) := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have he : inEdges ψ (2 * i + 1) = [⟨2 * i, 2 * i + 1, wt 2⟩] := by
    unfold inEdges
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    simp
  have hb : biasW ψ (2 * i + 1) = wt (-1) := by
    unfold biasW
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  rw [he, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toReal_wt]
  congr 1; push_cast; ring

theorem g_s {i : ℕ} (hi : i < ψ.vars.length) :
    g (2 * i + 2) = max 0 (2 * g (2 * i) - 2 * g (2 * i + 1)) := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have he : inEdges ψ (2 * i + 2) = [⟨2 * i, 2 * i + 2, wt 2⟩, ⟨2 * i + 1, 2 * i + 2, wt (-2)⟩] := by
    unfold inEdges
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    simp only [List.cons.injEq, Edge.mk.injEq, and_true]
    omega
  have hb : biasW ψ (2 * i + 2) = wt 0 := by
    unfold biasW
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  rw [he, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toReal_wt]
  congr 1; push_cast; ring

theorem g_lit {j : ℕ} (hj : j < ψ.vars.length) :
    g (2 * ψ.vars.length + 1 + j) = max 0
      ((if ((occurrences ψ).getD j default).lit.2 then (-1 : ℝ) else 1) +
        (if ((occurrences ψ).getD j default).lit.2 then (2 : ℝ) else -2) *
          g (2 * (((occurrences ψ).getD j default).lit.1 + 1))) := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have hidx : 2 * ψ.vars.length + 1 + j - 2 * ψ.vars.length - 1 = j := by omega
  have he : inEdges ψ (2 * ψ.vars.length + 1 + j) = [litEdge ψ (2 * ψ.vars.length + 1 + j)] := by
    unfold inEdges
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hb : biasW ψ (2 * ψ.vars.length + 1 + j) =
      wt (if ((occurrences ψ).getD j default).lit.2 then -1 else 1) := by
    unfold biasW
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hidx]
  rw [he, hb]
  simp only [litEdge, hidx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toReal_wt]
  congr 1
  split_ifs <;> push_cast <;> ring

theorem g_const : g (3 * ψ.vars.length + 1) = 1 := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have he : inEdges ψ (3 * ψ.vars.length + 1) = [⟨0, 3 * ψ.vars.length + 1, wt 0⟩] := by
    unfold inEdges
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hb : biasW ψ (3 * ψ.vars.length + 1) = wt 1 := by
    unfold biasW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  rw [he, hb]
  simp

/-- The sum of the literal-node values of clause `k`. -/
noncomputable def S (ψ : CNF ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (((occurrences ψ).zipIdx.filter fun p => decide (p.1.clause = k)).map
    fun p => g (2 * ψ.vars.length + 1 + p.2)).sum

omit hH hg in
theorem S_nonneg' (hnn : ∀ j < ψ.vars.length, 0 ≤ g (2 * ψ.vars.length + 1 + j)) (k : ℕ) :
    0 ≤ S ψ g k := by
  unfold S
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map, List.mem_filter] at ha
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := ha
  have := lt_of_mem_zipIdx hp
  rw [length_occurrences] at this
  exact hnn _ this

theorem S_nonneg (k : ℕ) : 0 ≤ S ψ g k :=
  S_nonneg' (fun j hj => g_nonneg hH hg (by omega) (by unfold outNode; omega)) k

theorem g_rk {k : ℕ} (hk : k < ψ.length) :
    g (3 * ψ.vars.length + 2 + 2 * k) =
      max 0 (g (3 * ψ.vars.length + 1 + 2 * k) - S ψ g k) := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have he : inEdges ψ (3 * ψ.vars.length + 2 + 2 * k) =
      ⟨3 * ψ.vars.length + 1 + 2 * k, 3 * ψ.vars.length + 2 + 2 * k, wt 1⟩ ::
        clauseEdges ψ (3 * ψ.vars.length + 2 + 2 * k) := by
    unfold inEdges
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_pos (by omega)]
    simp only [List.cons.injEq, Edge.mk.injEq, and_true]
    omega
  have hb : biasW ψ (3 * ψ.vars.length + 2 + 2 * k) = wt 0 := by
    unfold biasW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [he, hb]
  have hk2 : (3 * ψ.vars.length + 2 + 2 * k - 3 * ψ.vars.length - 2) / 2 = k := by omega
  simp only [clauseEdges, hk2, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    toReal_wt, S]
  rw [List.sum_map_mul_left]
  congr 1; push_cast; ring

theorem g_ak {k : ℕ} (hk : k < ψ.length) :
    g (3 * ψ.vars.length + 1 + 2 * (k + 1)) =
      max 0 (g (3 * ψ.vars.length + 1 + 2 * k) - g (3 * ψ.vars.length + 2 + 2 * k)) := by
  rw [g_hidden hH hg (by omega) (by unfold outNode; omega)]
  have he : inEdges ψ (3 * ψ.vars.length + 1 + 2 * (k + 1)) =
      [⟨3 * ψ.vars.length + 1 + 2 * k, 3 * ψ.vars.length + 1 + 2 * (k + 1), wt 1⟩,
       ⟨3 * ψ.vars.length + 2 + 2 * k, 3 * ψ.vars.length + 1 + 2 * (k + 1), wt (-1)⟩] := by
    unfold inEdges
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_neg (by omega)]
    simp only [List.cons.injEq, Edge.mk.injEq, and_true]
    omega
  have hb : biasW ψ (3 * ψ.vars.length + 1 + 2 * (k + 1)) = wt 0 := by
    unfold biasW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [he, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toReal_wt]
  congr 1; push_cast; ring

theorem chain (k : ℕ) (hk : k ≤ ψ.length) :
    0 ≤ g (3 * ψ.vars.length + 1 + 2 * k) ∧
      (g (3 * ψ.vars.length + 1 + 2 * k) ≠ 0 ↔ ∀ k' < k, 0 < S ψ g k') := by
  induction k with
  | zero => simp [g_const hH hg]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    rw [g_ak hH hg (by omega), g_rk hH hg (by omega)]
    have hS := S_nonneg hH hg k
    refine ⟨le_max_left _ _, ?_⟩
    set a := g (3 * ψ.vars.length + 1 + 2 * k)
    constructor
    · intro hne k' hk'
      by_cases ha : a = 0
      · exfalso; apply hne; rw [ha]; simp [max_eq_left (neg_nonpos.2 hS)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · exact (h1.1 ha) k' hk'
      · by_contra hSk
        have hS0 : S ψ g k' = 0 := le_antisymm (not_lt.1 hSk) hS
        apply hne; rw [hS0]; simp [max_eq_right h0]
    · intro hall
      have ha : a ≠ 0 := h1.2 (fun k' hk' => hall k' (by omega))
      have hapos : 0 < a := lt_of_le_of_ne h0 (Ne.symm ha)
      have hSpos := hall k (by omega)
      apply ne_of_gt
      rcases le_total a (S ψ g k) with h | h
      · rw [max_eq_left (by linarith : a - S ψ g k ≤ 0)]; simpa using hapos
      · rw [max_eq_right (by linarith : 0 ≤ a - S ψ g k)]
        rw [max_eq_right (by linarith)]; linarith

theorem out_ne_zero_iff : g (outNode ψ) ≠ 0 ↔ ∀ k < ψ.length, 0 < S ψ g k := by
  rw [g_out hH hg, show 3 * ψ.vars.length + 2 * ψ.length + 1 =
    3 * ψ.vars.length + 1 + 2 * ψ.length by omega]
  exact (chain hH hg ψ.length le_rfl).2

theorem S_pos_iff (k : ℕ) : 0 < S ψ g k ↔ ∃ p ∈ (occurrences ψ).zipIdx, p.1.clause = k ∧
    0 < g (2 * ψ.vars.length + 1 + p.2) := by
  have hnn : ∀ p ∈ (occurrences ψ).zipIdx, 0 ≤ g (2 * ψ.vars.length + 1 + p.2) := by
    intro p hp
    have := lt_of_mem_zipIdx hp
    rw [length_occurrences] at this
    exact g_nonneg hH hg (by omega) (by unfold outNode; omega)
  unfold S
  constructor
  · intro hpos
    by_contra hne
    push_neg at hne
    apply lt_irrefl (0 : ℝ)
    convert hpos using 1
    symm
    apply List.sum_eq_zero
    intro a ha
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨p, ⟨hp, hpk⟩, rfl⟩ := ha
    exact le_antisymm (hne p hp hpk) (hnn p hp)
  · rintro ⟨p, hp, hpk, hpos⟩
    refine lt_of_lt_of_le hpos (List.single_le_sum ?_ _ ?_)
    · intro a ha
      simp only [List.mem_map, List.mem_filter] at ha
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := ha
      exact hnn q hq
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨p, ⟨hp, hpk⟩, rfl⟩

theorem lit_pos_iff {p : Occurrence ℕ × ℕ} (hp : p ∈ (occurrences ψ).zipIdx) :
    0 < g (2 * ψ.vars.length + 1 + p.2) ↔
      (p.1.lit.2 = true ∧ 1 / 2 < g (2 * (p.1.lit.1 + 1))) ∨
      (p.1.lit.2 = false ∧ g (2 * (p.1.lit.1 + 1)) < 1 / 2) := by
  have hj := lt_of_mem_zipIdx hp
  rw [length_occurrences] at hj
  have hget : (occurrences ψ).getD p.2 default = p.1 := by
    obtain ⟨o, j⟩ := p
    rw [List.mem_zipIdx_iff_getElem?] at hp
    simp [List.getD_eq_getElem?_getD, hp]
  rw [g_lit hH hg hj, hget]
  cases p.1.lit.2 <;> simp <;> constructor <;> intro h <;> linarith

end Eval

end FNNRed
