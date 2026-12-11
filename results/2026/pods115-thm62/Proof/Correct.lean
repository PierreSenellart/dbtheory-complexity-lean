import Proof.Round

/-!
# Correctness of the reduction

* If the network computes a non-zero function, then the values `P v - Q v`
  lie in `[0, 1]`, the output is `ReLU(1 + Φ f - k)` for the fractional cut
  value `Φ f`, and rounding gives a cut of size at least `k`.
* If some cut `S` has size at least `k`, then on the input
  `x = ∑_{v ∈ S} 2^{r v}` the values `P v - Q v` are the indicator of `S`
  (the bit extraction of the paper's `N^split`), and the output is
  `1 + |cut S| - k ≥ 1`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

open Classical

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Fintype A]
  [Nonempty A]

theorem eval_hidden {x : ℝ} {g : M A → ℝ} (hg : Spec.IsEvaluation x g) (u : M A)
    (hu : (tg u).isNode = true) (h1 : tg u ≠ .inp) (h2 : tg u ≠ .out) :
    g u = max 0 (preact g u) := by
  have hn := (node_iff u).mpr hu
  exact (hg u hn).2.2 (fun h => h1 ((isInput_iff u hn).mp h))
    (fun h => h2 ((isOutput_iff u hn).mp h))

theorem lsig_bounds (z : ℝ) : 0 ≤ max 0 z - max 0 (z - 1) ∧ max 0 z - max 0 (z - 1) ≤ 1 := by
  rcases le_total z 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]; norm_num
  · rcases le_total z 1 with h' | h'
    · rw [max_eq_right h, max_eq_left (by linarith)]; constructor <;> linarith
    · rw [max_eq_right h, max_eq_right (by linarith)]; constructor <;> linarith

/-! ### From a non-zero output to a large cut -/

theorem no_dir (hc : ComputesNonZero (M A)) :
    ∃ S : A → Prop, {p : A × A | MAGMarked p.1 p.2}.ncard ≤
      {p : A × A | CutRel MAGAdj S p.1 p.2}.ncard := by
  obtain ⟨x, g, hg, hout⟩ := hc
  set f : A → ℝ := fun v => g (pqN false v) - g (pqN true v) with hfdef
  have hP : ∀ v, g (pqN false v) = max 0 (preact g (pqN false v)) := fun v =>
    eval_hidden hg _ rfl (by simp) (by simp)
  have hQ : ∀ v, g (pqN true v) = max 0 (preact g (pqN false v) - 1) := by
    intro v
    rw [eval_hidden hg _ rfl (by simp) (by simp), preact_pq, preact_pq]
    congr 1
    simp only [pqBias]
    simp
    ring
  have hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1 := by
    intro v
    simp only [hfdef, hP, hQ]
    exact lsig_bounds _
  have hC : ∀ p, g (cutN p) = max 0 (f p.1.1 - f p.1.2) := by
    intro p
    rw [eval_hidden hg _ rfl (by simp) (by simp), preact_cut]
  have hM : ∀ p, g (mkN p) = 1 := by
    intro p
    rw [eval_hidden hg _ rfl (by simp) (by simp), preact_mk]
    norm_num
  have hH : g (hidN A) = max 0 (1 + Φ f - Fintype.card (MarkP A)) := by
    rw [eval_hidden hg _ rfl (by simp) (by simp), preact_hid]
    simp only [hC, hM, Φ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hO : g (outN A) = g (hidN A) := by
    have hn : FNNode (outN A) := (node_iff _).mpr rfl
    rw [(hg _ hn).2.1 (fun h => by simpa using (isInput_iff _ hn).mp h)
      ((isOutput_iff _ hn).mpr rfl), preact_out]
  have hne := hout (outN A) ((node_iff _).mpr rfl) ((isOutput_iff _ ((node_iff _).mpr rfl)).mpr rfl)
  rw [hO, hH] at hne
  have hpos : 0 < 1 + Φ f - Fintype.card (MarkP A) := by
    by_contra hle
    exact hne (max_eq_left (not_lt.mp hle))
  obtain ⟨S, hS⟩ := round f hf
  refine ⟨S, ?_⟩
  rw [Φ_ind] at hS
  rw [card_markP] at hpos
  have : ({p : A × A | MAGMarked p.1 p.2}.ncard : ℝ) <
      1 + ({p : A × A | CutRel MAGAdj S p.1 p.2}.ncard : ℝ) := by linarith
  have h' : ({p : A × A | MAGMarked p.1 p.2}.ncard : ℝ) <
      ({p : A × A | CutRel MAGAdj S p.1 p.2}.ncard + 1 : ℕ) := by push_cast; linarith
  have h'' := Nat.cast_lt.mp h'
  omega

/-! ### From a large cut to a non-zero output -/

/-- The place value of an element. -/
def W (v : A) : ℝ := (2 : ℝ) ^ rk v

variable (S : A → Prop)

/-- The input encoding the set `S`. -/
def xv : ℝ := ∑ v, ind S v * W v

/-- The pre-activation of `P v` on the input `xv S`. -/
def zv (v : A) : ℝ := 1 - W v + xv S - ∑ w : {w : A // v < w}, W w.1 * ind S w.1

theorem sum_below_le (v : A) : ∑ u ∈ Finset.univ.filter (· < v), ind S u * W u ≤ W v - 1 := by
  have h1 : ∑ u ∈ Finset.univ.filter (· < v), ind S u * W u ≤
      ∑ u ∈ Finset.univ.filter (· < v), W u := by
    refine Finset.sum_le_sum fun u _ => ?_
    have : 0 ≤ W u := by unfold W; positivity
    by_cases h : S u <;> simp [ind, h, this]
  have h2 : ∑ u ∈ Finset.univ.filter (· < v), W u =
      ∑ i ∈ (Finset.univ.filter (· < v)).image rk, (2 : ℝ) ^ i := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact rk_inj.mp h
  have h3 : ∑ i ∈ (Finset.univ.filter (· < v)).image rk, (2 : ℝ) ^ i ≤
      ∑ i ∈ Finset.range (rk v), (2 : ℝ) ^ i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    exact Finset.mem_range.mpr (rk_lt_rk.mpr hu)
  have h4 : ∑ i ∈ Finset.range (rk v), (2 : ℝ) ^ i = W v - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    unfold W
    ring
  linarith

theorem sum_below_nonneg (v : A) : 0 ≤ ∑ u ∈ Finset.univ.filter (· < v), ind S u * W u := by
  refine Finset.sum_nonneg fun u _ => ?_
  have : 0 ≤ W u := by unfold W; positivity
  by_cases h : S u <;> simp [ind, h, this]

theorem zv_eq (v : A) :
    zv S v = 1 - W v + ind S v * W v + ∑ u ∈ Finset.univ.filter (· < v), ind S u * W u := by
  unfold zv xv
  have hsub : ∑ w : {w : A // v < w}, W w.1 * ind S w.1 =
      ∑ u ∈ Finset.univ.filter (v < ·), ind S u * W u := by
    rw [Finset.sum_subtype (Finset.univ.filter (v < ·)) (p := fun w => v < w) (by simp)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (v < ·)
    (fun u => ind S u * W u)
  have hnot : Finset.univ.filter (fun u => ¬ v < u) =
      insert v (Finset.univ.filter (· < v)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact le_iff_eq_or_lt
  rw [hnot, Finset.sum_insert (by simp)] at hsplit
  rw [hsub, ← hsplit]
  ring

theorem key (v : A) : max 0 (zv S v) - max 0 (zv S v - 1) = ind S v := by
  rw [zv_eq]
  have h1 := sum_below_le S v
  have h2 := sum_below_nonneg S v
  by_cases h : S v
  · have hv : ind S v = 1 := by simp [ind, h]
    rw [hv, one_mul]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have hv : ind S v = 0 := by simp [ind, h]
    rw [hv, zero_mul]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    norm_num

/-- The evaluation of the network on the input `xv S`. -/
def gYes (u : M A) : ℝ :=
  match u.1.1 with
  | .inp => xv S
  | .pq false => max 0 (zv S (u.1.2 0))
  | .pq true => max 0 (zv S (u.1.2 0) - 1)
  | .cut => max 0 (ind S (u.1.2 0) - ind S (u.1.2 1))
  | .mk => 1
  | .hid => max 0 (1 + Φ (ind S) - Fintype.card (MarkP A))
  | .out => max 0 (1 + Φ (ind S) - Fintype.card (MarkP A))
  | _ => 0

theorem gYes_pq (v : A) : gYes S (pqN false v) - gYes S (pqN true v) = ind S v := key S v

theorem preact_pq_yes (r : Bool) (v : A) :
    preact (gYes S) (pqN r v) = if r then zv S v - 1 else zv S v := by
  rw [preact_pq]
  simp only [gYes_pq]
  have hx : gYes S (inpN A) = xv S := rfl
  rw [hx]
  cases r
  · simp [pqBias, zv, W, mul_comm]
  · simp [pqBias, zv, W, mul_comm]
    ring

theorem yes_eval : Spec.IsEvaluation (xv S) (gYes S) := by
  intro u hu
  have hn := hu
  rw [node_iff] at hu
  have hin := isInput_iff u hn
  have hout := isOutput_iff u hn
  cases ht : tg u <;> rw [ht] at hu <;> simp [Tag.isNode] at hu <;> rw [ht] at hin hout <;>
    simp only [reduceCtorEq, iff_false, iff_true] at hin hout
  · -- input
    refine ⟨fun _ => ?_, fun h => absurd hin h, fun h => absurd hin h⟩
    rw [eq_inpN ht]
    rfl
  · -- hidden
    refine ⟨fun h => absurd h hin, fun _ h => absurd h hout, fun _ _ => ?_⟩
    rw [eq_hidN ht, preact_hid]
    have hc : ∀ p : AdjP A, gYes S (cutN p) = max 0 (ind S p.1.1 - ind S p.1.2) := fun _ => rfl
    have hm : ∀ p : MarkP A, gYes S (mkN p) = 1 := fun _ => rfl
    simp only [hc, hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  · -- output
    refine ⟨fun h => absurd h hin, fun _ _ => ?_, fun _ h => absurd hout h⟩
    rw [eq_outN ht, preact_out]
    rfl
  · -- P and Q
    rename_i r
    refine ⟨fun h => absurd h hin, fun _ h => absurd h hout, fun _ _ => ?_⟩
    rw [eq_pqN ht, preact_pq_yes]
    cases r <;> rfl
  · -- cut
    refine ⟨fun h => absurd h hin, fun _ h => absurd h hout, fun _ _ => ?_⟩
    obtain ⟨p, rfl⟩ := eq_cutN ht
    rw [preact_cut, gYes_pq, gYes_pq]
    rfl
  · -- marked
    refine ⟨fun h => absurd h hin, fun _ h => absurd h hout, fun _ _ => ?_⟩
    obtain ⟨p, rfl⟩ := eq_mkN ht
    rw [preact_mk]
    simp [gYes, mkN, mkPt]

theorem yes_dir (hS : {p : A × A | MAGMarked p.1 p.2}.ncard ≤
      {p : A × A | CutRel MAGAdj S p.1 p.2}.ncard) : ComputesNonZero (M A) := by
  refine ⟨xv S, gYes S, yes_eval S, fun t ht hto => ?_⟩
  rw [(isOutput_iff t ht)] at hto
  rw [eq_outN hto]
  show max 0 (1 + Φ (ind S) - Fintype.card (MarkP A)) ≠ 0
  rw [Φ_ind, card_markP]
  have : ({p : A × A | MAGMarked p.1 p.2}.ncard : ℝ) ≤
      ({p : A × A | CutRel MAGAdj S p.1 p.2}.ncard : ℝ) := by exact_mod_cast hS
  rw [max_eq_right (by linarith)]
  linarith

end FNNRed

end
