import Proof.Strings

/-!
# Counting the MCSs of the strings `S(H)` (paper, Section 4)

For a hypergraph on the vertices `0, …, n-1` whose hyperedges are given by characteristic masks
`es`, the instance `inst n es` consists of `S₀ = (01)ⁿ` and the strings `S_E` (`sE`). Under the
assumptions of the paper (no vertex lies in every hyperedge, and there is a hyperedge), its MCSs
are `(01)ⁿ⁻¹` (Lemma 4) and the block strings `blk u` of the maximal independent sets `u`
(Lemma 6). Hence the number of MCSs is the number of maximal independent sets plus one.
-/

namespace MCSProof

open List Problem

/-- `S₀ = (01)ⁿ`. -/
def S0 (n : ℕ) : List Bool := blk (List.replicate n true)

/-- The instance `S(H)` of the paper for the hypergraph on `n` vertices with masks `es`. -/
def inst (n : ℕ) (es : List (List Bool)) : Problem.Instance := S0 n :: es.map sE

/-- `u` is an independent set: no hyperedge is contained in it. -/
def Indep (es : List (List Bool)) (u : List Bool) : Prop := ∀ e ∈ es, hit e u = true

/-- `u` is a maximal independent set. -/
def MaxIndep (es : List (List Bool)) (u : List Bool) : Prop :=
  Indep es u ∧ ∀ i : ℕ, u[i]? = some false → ¬ Indep es (u.set i true)

/-- The string `(01)ⁿ⁻¹`. -/
def W (n : ℕ) : List Bool := blk (List.replicate (n - 1) true)

section

variable {n : ℕ} {es : List (List Bool)}

theorem common_iff {X : List Bool} :
    IsCommonSubseq (inst n es) X ↔ X <+ S0 n ∧ ∀ e ∈ es, X <+ sE e := by
  simp [IsCommonSubseq, inst, IsSubseq]

theorem indep_mono {u v : List Bool} (h : Le u v) (hv : Indep es v) : Indep es u :=
  fun e he => hit_of_le h (hv e he)

variable (hn : 0 < n) (hlen : ∀ e ∈ es, e.length = n)
include hn hlen

theorem common_blk_iff {u : List Bool} (hu : u.length = n) :
    IsCommonSubseq (inst n es) (blk u) ↔ Indep es u := by
  rw [common_iff]
  constructor
  · rintro ⟨-, h⟩ e he
    exact (blk_sub_sE_iff (by rw [hu, hlen e he]) (by rw [hlen e he]; exact hn)).1 (h e he)
  · intro h
    refine ⟨blk_sub_blk_replicate hu.le, fun e he => ?_⟩
    exact (blk_sub_sE_iff (by rw [hu, hlen e he]) (by rw [hlen e he]; exact hn)).2 (h e he)

omit hn hlen in
theorem mcs_eq_blk {X : List Bool} (hX : IsMCS (inst n es) X) : X = blk (toks X) := by
  have hc : IsCommonSubseq (inst n es) (blk (toks X)) := by
    intro S hS
    have : ∃ w, S = blk w := by
      simp only [inst, List.mem_cons, List.mem_map] at hS
      rcases hS with rfl | ⟨e, -, rfl⟩
      · exact ⟨_, rfl⟩
      · exact sE_eq_blk e
    obtain ⟨w, rfl⟩ := this
    exact toks_sub (hX.1 _ hS)
  exact (hX.2 _ (sub_blk_toks X) hc).symm

theorem W_common : IsCommonSubseq (inst n es) (W n) := by
  rw [common_iff]
  refine ⟨blk_sub_blk_replicate (by simp), fun e he => ?_⟩
  have hl := hlen e he
  cases e with
  | nil => simp at hl; omega
  | cons b rest =>
    rw [sE]
    exact (blk_sub_tailE (by simp at hl ⊢; omega)).trans (sublist_append_right _ _)

omit hn hlen in
theorem eq_single_false : ∀ {v : List Bool}, v.count false = 1 →
    ∃ a b : ℕ, v = List.replicate a true ++ false :: List.replicate b true
  | [], h => by simp at h
  | true :: v, h => by
    obtain ⟨a, b, rfl⟩ := eq_single_false (v := v) (by simpa using h)
    exact ⟨a + 1, b, by simp [List.replicate_succ]⟩
  | false :: v, h => by
    have h0 : v.count false = 0 := by simpa using h
    refine ⟨0, v.length, ?_⟩
    have : v = List.replicate v.length true := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      cases b
      · exact absurd hb (List.count_eq_zero.1 h0)
      · rfl
    simp only [List.replicate_zero, List.nil_append]
    rw [← this]

omit hn hlen in
theorem hit_single_false (e : List Bool) (a b : ℕ) (he : e.length = a + 1 + b) :
    hit e (List.replicate a true ++ false :: List.replicate b true) = e.getD a false := by
  have h1 : e = e.take a ++ e.drop a := (List.take_append_drop a e).symm
  rw [h1, hit_append _ _ (by simp; omega), hit_replicate_true, Bool.false_or]
  rw [← h1]
  obtain ⟨c, rest, hcr⟩ : ∃ c rest, e.drop a = c :: rest := by
    cases hd : e.drop a with
    | nil =>
      have := congrArg List.length hd
      simp at this; omega
    | cons c rest => exact ⟨c, rest, rfl⟩
  rw [hcr, hit_cons_cons, hit_replicate_true]
  have : e.getD a false = c := by
    have h2 : e[a]? = some c := by
      have := List.getElem?_drop (xs := e) (i := a) (j := 0)
      rw [hcr, Nat.add_zero] at this
      rw [← this]; rfl
    rw [List.getD_eq_getElem?_getD, h2]; rfl
  rw [this]
  cases c <;> rfl

/-- **Lemma 4 of the paper**: `(01)ⁿ⁻¹` is an MCS. -/
theorem W_mcs (hne : es ≠ []) (hcov : ∀ i < n, ∃ e ∈ es, e[i]? = some false) :
    IsMCS (inst n es) (W n) := by
  refine ⟨W_common hn hlen, fun Y hWY hY => ?_⟩
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil es hne
  have hYc := common_iff.1 hY
  have hct0 : (sE e₀).count true = n - 1 := by
    rw [count_true_sE (by rw [hlen e₀ he₀]; exact hn), hlen e₀ he₀]
  have hY1 : Y.count true ≤ n - 1 := hct0 ▸ (hYc.2 e₀ he₀).count_le true
  have hW1 : (W n).count true = n - 1 := by simp [W, count_true_blk]
  have hW0 : (W n).count false = n - 1 := by simp [W, count_false_blk]
  have hY1' : n - 1 ≤ Y.count true := hW1 ▸ hWY.count_le true
  have hY0 : Y.count false ≤ n := by
    have := hYc.1.count_le false
    rwa [S0, count_false_blk, List.length_replicate] at this
  have hY0' : n - 1 ≤ Y.count false := hW0 ▸ hWY.count_le false
  by_cases h0 : Y.count false = n
  · exfalso
    obtain ⟨v, rfl, hv⟩ := eq_blk_of_sub hYc.1 (by rw [h0, List.length_replicate])
    have hvl : v.length = n := by rw [hv.length_eq, List.length_replicate]
    have hv1 : v.count false = 1 := by
      have := List.count_true_add_count_false v
      rw [count_true_blk] at hY1 hY1'
      omega
    obtain ⟨a, b, rfl⟩ := eq_single_false hv1
    have hab : a + 1 + b = n := by simp at hvl; omega
    obtain ⟨e, he, hea⟩ := hcov a (by omega)
    have hhit := (blk_sub_sE_iff (by rw [hlen e he]; simp; omega)
      (by rw [hlen e he]; exact hn)).1 (hYc.2 e he)
    rw [hit_single_false e a b (by rw [hlen e he]; omega), List.getD_eq_getElem?_getD, hea]
      at hhit
    simp at hhit
  · have hlenY : Y.length = (W n).length := by
      rw [← List.count_true_add_count_false Y, ← List.count_true_add_count_false (W n)]
      omega
    exact (hWY.eq_of_length hlenY.symm).symm

theorem blk_mcs_of_maxIndep {u : List Bool} (hu : u.length = n) (h : MaxIndep es u) :
    IsMCS (inst n es) (blk u) := by
  refine ⟨(common_blk_iff hn hlen hu).2 h.1, fun Y huY hY => ?_⟩
  have hYc := common_iff.1 hY
  have hY0 : Y.count false = n := by
    have h1 := hYc.1.count_le false
    have h2 := huY.count_le false
    rw [S0, count_false_blk, List.length_replicate] at h1
    rw [count_false_blk, hu] at h2
    omega
  obtain ⟨v, rfl, hv⟩ := eq_blk_of_sub hYc.1 (by rw [hY0, List.length_replicate])
  have hvl : v.length = n := by rw [hv.length_eq, List.length_replicate]
  have hvi : Indep es v := (common_blk_iff hn hlen hvl).1 hY
  have huv : Le u v := le_of_blk_sub_blk huY (by rw [hu, hvl])
  by_cases heq : u = v
  · rw [heq]
  · obtain ⟨i, hi, hle⟩ := exists_set_le huv heq
    exact absurd (indep_mono hle hvi) (h.2 i hi)

theorem maxIndep_of_blk_mcs {u : List Bool} (hu : u.length = n) (h : IsMCS (inst n es) (blk u)) :
    MaxIndep es u := by
  refine ⟨(common_blk_iff hn hlen hu).1 h.1, fun i hi hind => ?_⟩
  have hl : (u.set i true).length = n := by rw [List.length_set, hu]
  have hc := (common_blk_iff hn hlen hl).2 hind
  have := h.2 _ (blk_sub_blk_of_le (le_set_true u i)) hc
  have h2 := congrArg (fun l => l[i]?) (blk_injective this)
  simp only [List.getElem?_set_self' ] at h2
  rw [hi] at h2
  have hi' : i < u.length := by
    by_contra hc'
    rw [List.getElem?_eq_none (by omega)] at hi
    simp at hi
  simp [hi'] at h2

theorem mcs_set_eq (hne : es ≠ []) (hcov : ∀ i < n, ∃ e ∈ es, e[i]? = some false) :
    {X | IsMCS (inst n es) X} = insert (W n) (blk '' {u | u.length = n ∧ MaxIndep es u}) := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · intro hX
    have hXe := mcs_eq_blk hX
    set u := toks X
    have hul : u.length ≤ n := by
      have := (common_iff.1 hX.1).1.count_le false
      rw [S0, count_false_blk, List.length_replicate, hXe, count_false_blk] at this
      exact this
    by_cases hlt : u.length < n
    · left
      have hsub : X <+ W n := by
        rw [hXe]; exact blk_sub_blk_replicate (by omega)
      exact (hX.2 _ hsub (W_common hn hlen)).symm
    · right
      have hun : u.length = n := by omega
      refine ⟨u, ⟨hun, maxIndep_of_blk_mcs hn hlen hun ?_⟩, hXe.symm⟩
      rw [← hXe]; exact hX
  · rintro (rfl | ⟨u, ⟨hu, hmax⟩, rfl⟩)
    · exact W_mcs hn hlen hne hcov
    · exact blk_mcs_of_maxIndep hn hlen hu hmax

/-- **The number of MCSs of `S(H)` is the number of maximal independent sets plus one**
(paper, Theorem 1.2 via Lemmas 4 and 6). -/
theorem count_inst (hne : es ≠ []) (hcov : ∀ i < n, ∃ e ∈ es, e[i]? = some false) :
    Problem.count (inst n es) = {u : List Bool | u.length = n ∧ MaxIndep es u}.ncard + 1 := by
  rw [count_eq_ncard, mcs_set_eq hn hlen hne hcov]
  have hfin : {u : List Bool | u.length = n ∧ MaxIndep es u}.Finite :=
    (List.finite_length_eq Bool n).subset fun u hu => hu.1
  have hnot : W n ∉ blk '' {u : List Bool | u.length = n ∧ MaxIndep es u} := by
    rintro ⟨u, ⟨hu, -⟩, he⟩
    have := congrArg List.length (blk_injective he)
    simp at this; omega
  rw [Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ blk_injective]

end

end MCSProof
