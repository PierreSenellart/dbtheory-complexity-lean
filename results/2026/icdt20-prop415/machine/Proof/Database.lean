import Proof.ProblemFacts

/-!
# The databases of the reduction

Given a bipartite graph between `U = {0, …, nU - 1}` (relation `R`) and `W = {0, …, nW - 1}`
(relation `T`), with adjacency `adj`, and a number `j` of pendant vertices, the database
`db nU nW j adj` has

* the facts `R(c 0)` (the fact `α` whose Shapley value is asked) and `R(c (i + 1))` for `i ∈ U`;
* the facts `T(c t)` for `t ∈ W` and the pendant facts `T(c t)` for `nW ≤ t < nW + j`;
* the facts `S(c i, c t)` for every pair that is *not* an edge of the graph `H`, where `H` joins
  `α` to the pendants and `R(c (i + 1))` to `T(c t)` when `adj i t`.

Here `c k = 2 ^ k - 1`. The Shapley value of `α` is
`∑_{B ⊆ U ∪ W independent} (beta |B| (m - |B|) - beta |B| (m + j - |B|))`, `m = nU + nW`
(`count_div_db`).
-/

open Finset ShapleyComb Problem

namespace Reduction

/-- The constants used: `c k = 2 ^ k - 1`, whose binary encoding is `k` ones. -/
def cst (k : ℕ) : ℕ := 2 ^ k - 1

theorem cst_injective : Function.Injective cst := by
  intro a b h
  unfold cst at h
  have ha := Nat.one_le_two_pow (n := a)
  have hb := Nat.one_le_two_pow (n := b)
  have : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective le_rfl this

/-- The edges of `H`, between the `R`-index `i` (`0` is `α`) and the `T`-index `t`. -/
def hEdge (nW : ℕ) (adj : ℕ → ℕ → Bool) (i t : ℕ) : Bool :=
  if i = 0 then decide (nW ≤ t) else decide (t < nW) && adj (i - 1) t

/-- The `S`-facts with first index `i`. -/
def sRow (nW j : ℕ) (adj : ℕ → ℕ → Bool) (i : ℕ) : List Fact :=
  ((List.range (nW + j)).filter (fun t => !hEdge nW adj i t)).map (fun t => Fact.S (cst i) (cst t))

/-- The list of facts, in the order of their encodings. -/
def factList (nU nW j : ℕ) (adj : ℕ → ℕ → Bool) : List Fact :=
  (List.range (nU + 1)).map (fun i => Fact.R (cst i)) ++
    (List.range (nU + 1)).flatMap (sRow nW j adj) ++
    (List.range (nW + j)).map (fun t => Fact.T (cst t))

/-- The database. -/
def db (nU nW j : ℕ) (adj : ℕ → ℕ → Bool) : Finset Fact := (factList nU nW j adj).toFinset

/-- The fact whose Shapley value is asked. -/
def alpha : Fact := Fact.R (cst 0)

variable {nU nW j : ℕ} {adj : ℕ → ℕ → Bool}

theorem mem_db_R {x : ℕ} : Fact.R x ∈ db nU nW j adj ↔ ∃ i < nU + 1, x = cst i := by
  simp only [db, factList, sRow, List.mem_toFinset, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.mem_filter, reduceCtorEq, and_false, exists_false,
    or_false, Fact.R.injEq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem mem_db_T {y : ℕ} : Fact.T y ∈ db nU nW j adj ↔ ∃ t < nW + j, y = cst t := by
  simp only [db, factList, sRow, List.mem_toFinset, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.mem_filter, reduceCtorEq, and_false, exists_false,
    false_or, or_false, Fact.T.injEq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem mem_db_S {x y : ℕ} : Fact.S x y ∈ db nU nW j adj ↔
    ∃ i < nU + 1, ∃ t < nW + j, hEdge nW adj i t = false ∧ x = cst i ∧ y = cst t := by
  simp only [db, factList, sRow, List.mem_toFinset, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    reduceCtorEq, and_false, exists_false, or_false, false_or, Fact.S.injEq]
  constructor
  · rintro ⟨i, hi, t, ⟨ht, he⟩, rfl, rfl⟩
    exact ⟨i, hi, t, ht, he, rfl, rfl⟩
  · rintro ⟨i, hi, t, ht, he, rfl, rfl⟩
    exact ⟨i, hi, t, ⟨ht, he⟩, rfl, rfl⟩

theorem alpha_mem : alpha ∈ db nU nW j adj := mem_db_R.2 ⟨0, by omega, rfl⟩

/-- For `R(c i)` and `T(c t)` in the database, `S(c i, c t)` is absent exactly on the edges. -/
theorem S_notMem_iff {i t : ℕ} (ht : t < nW + j) :
    Fact.S (cst i) (cst t) ∉ db nU nW j adj ↔ i < nU + 1 → hEdge nW adj i t = true := by
  rw [mem_db_S]
  constructor
  · intro h hi
    by_contra he
    exact h ⟨i, hi, t, ht, by simpa using he, rfl, rfl⟩
  · rintro h ⟨i', hi', t', _, he', hx, hy⟩
    rw [cst_injective hx, cst_injective hy] at h
    rw [h hi'] at he'
    exact absurd he' (by simp)

/-! ### The vertex sets -/

/-- The facts of `U`. -/
def Uf (nU : ℕ) : Finset Fact := (range nU).image fun i => Fact.R (cst (i + 1))

/-- The facts of `W`. -/
def Wf (nW : ℕ) : Finset Fact := (range nW).image fun t => Fact.T (cst t)

/-- The pendant facts. -/
def Pf (nW j : ℕ) : Finset Fact := (range j).image fun p => Fact.T (cst (nW + p))

/-- The facts of the graph `U ∪ W`. -/
def Gf (nU nW : ℕ) : Finset Fact := Uf nU ∪ Wf nW

/-- The `S`-facts. -/
def isS : Fact → Prop
  | .S _ _ => True
  | _ => False

instance : DecidablePred isS := fun f => by cases f <;> unfold isS <;> infer_instance

/-- The `S`-facts of the database. -/
def Sf (nU nW j : ℕ) (adj : ℕ → ℕ → Bool) : Finset Fact := (db nU nW j adj).filter isS

theorem card_Uf : (Uf nU).card = nU := by
  rw [Uf, card_image_of_injective _ (fun a b h => by
    simp only [Fact.R.injEq] at h; have := cst_injective h; omega), card_range]

theorem card_Wf : (Wf nW).card = nW := by
  rw [Wf, card_image_of_injective _ (fun a b h => by
    simp only [Fact.T.injEq] at h; exact cst_injective h), card_range]

theorem card_Pf : (Pf nW j).card = j := by
  rw [Pf, card_image_of_injective _ (fun a b h => by
    simp only [Fact.T.injEq] at h; have := cst_injective h; omega), card_range]

theorem disjoint_Uf_Wf : Disjoint (Uf nU) (Wf nW) := by
  rw [disjoint_left]
  intro f h1 h2
  simp only [Uf, Wf, mem_image] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  exact absurd h (by simp)

theorem card_Gf : (Gf nU nW).card = nU + nW := by
  rw [Gf, card_union_of_disjoint disjoint_Uf_Wf, card_Uf, card_Wf]

theorem disjoint_Gf_Pf : Disjoint (Gf nU nW) (Pf nW j) := by
  rw [disjoint_left]
  intro f h1 h2
  simp only [Gf, Uf, Wf, Pf, mem_union, mem_image, mem_range] at h1 h2
  obtain ⟨p, hp, rfl⟩ := h2
  rcases h1 with ⟨_, _, h⟩ | ⟨t, ht, h⟩
  · exact absurd h (by simp)
  · simp only [Fact.T.injEq] at h
    have := cst_injective h
    omega

theorem disjoint_GP_Sf : Disjoint (Gf nU nW ∪ Pf nW j) (Sf nU nW j adj) := by
  rw [disjoint_left]
  intro f h1 h2
  simp only [Sf, mem_filter] at h2
  simp only [Gf, Uf, Wf, Pf, mem_union, mem_image] at h1
  rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact h2.2

theorem erase_alpha_eq :
    (db nU nW j adj).erase alpha = (Gf nU nW ∪ Pf nW j) ∪ Sf nU nW j adj := by
  ext f
  simp only [mem_erase, Sf, mem_filter, Gf, Uf, Wf, Pf, mem_union, mem_image, mem_range]
  cases f with
  | R x =>
    simp only [isS, and_false, or_false, reduceCtorEq, exists_false, Fact.R.injEq, mem_db_R,
      alpha, ne_eq]
    constructor
    · rintro ⟨hne, i, hi, rfl⟩
      have : i ≠ 0 := fun h => hne (by rw [h])
      exact ⟨i - 1, by omega, by congr 1; omega⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun h => ?_, i + 1, by omega, rfl⟩
      have := cst_injective h
      omega
  | T y =>
    simp only [isS, and_false, or_false, reduceCtorEq, exists_false, Fact.T.injEq, mem_db_T,
      alpha, ne_eq, false_or, not_false_eq_true, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < nW
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr ⟨t - nW, by omega, by congr 1; omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨nW + p, by omega, rfl⟩
  | S x y =>
    simp only [isS, and_true, reduceCtorEq, and_false, exists_false, or_false, false_or, alpha,
      ne_eq, not_false_eq_true, true_and]

/-! ### Winning coalitions -/

/-- `B` is independent in the graph on `U ∪ W`. -/
def Indep (adj : ℕ → ℕ → Bool) (nU nW : ℕ) (B : Finset Fact) : Prop :=
  ¬ ∃ i < nU, ∃ t < nW, adj i t = true ∧ Fact.R (cst (i + 1)) ∈ B ∧ Fact.T (cst t) ∈ B

noncomputable instance (adj : ℕ → ℕ → Bool) (nU nW : ℕ) (B : Finset Fact) :
    Decidable (Indep adj nU nW B) := Classical.dec _

theorem wins_iff {B : Finset Fact} (hB : B ⊆ (db nU nW j adj).erase alpha) :
    Wins (db nU nW j adj) B ↔ ¬ Indep adj nU nW (B ∩ Gf nU nW) := by
  have hBD : B ⊆ db nU nW j adj := hB.trans (erase_subset _ _)
  unfold Wins Indep
  rw [not_not]
  constructor
  · rintro ⟨x, y, hR, hT, hS⟩
    obtain ⟨i, hi, rfl⟩ := mem_db_R.1 (hBD hR)
    obtain ⟨t, ht, rfl⟩ := mem_db_T.1 (hBD hT)
    have hi0 : i ≠ 0 := fun h => by
      subst h
      exact (mem_erase.1 (hB hR)).1 rfl
    have he := (S_notMem_iff ht).1 hS hi
    simp only [hEdge, hi0, if_false, Bool.and_eq_true, decide_eq_true_eq] at he
    refine ⟨i - 1, by omega, t, he.1, he.2, ?_, ?_⟩
    · refine mem_inter.2 ⟨by rw [show i - 1 + 1 = i by omega]; exact hR, ?_⟩
      exact mem_union_left _ (mem_image.2 ⟨i - 1, mem_range.2 (by omega), by
        rw [show i - 1 + 1 = i by omega]⟩)
    · exact mem_inter.2 ⟨hT, mem_union_right _ (mem_image.2 ⟨t, mem_range.2 he.1, rfl⟩)⟩
  · rintro ⟨i, hi, t, ht, hadj, hR, hT⟩
    refine ⟨cst (i + 1), cst t, (mem_inter.1 hR).1, (mem_inter.1 hT).1, ?_⟩
    rw [S_notMem_iff (by omega)]
    intro _
    simp [hEdge, ht, hadj]

theorem wins_insert_iff {B : Finset Fact} (hB : B ⊆ (db nU nW j adj).erase alpha) :
    Wins (db nU nW j adj) (insert alpha B) ↔
      Wins (db nU nW j adj) B ∨ ¬ Disjoint B (Pf nW j) := by
  have hBD : B ⊆ db nU nW j adj := hB.trans (erase_subset _ _)
  constructor
  · rintro ⟨x, y, hR, hT, hS⟩
    rcases mem_insert.1 hT with h | hT'
    · exact absurd h (by simp [alpha])
    rcases mem_insert.1 hR with h | hR'
    · -- `x` is the constant of `α`
      simp only [alpha, Fact.R.injEq] at h
      subst h
      obtain ⟨t, ht, rfl⟩ := mem_db_T.1 (hBD hT')
      have he := (S_notMem_iff ht).1 hS (by omega)
      simp only [hEdge, if_true, decide_eq_true_eq] at he
      right
      rw [not_disjoint_iff]
      exact ⟨_, hT', mem_image.2 ⟨t - nW, mem_range.2 (by omega), by congr 2; omega⟩⟩
    · exact Or.inl ⟨x, y, hR', hT', hS⟩
  · rintro (h | h)
    · exact wins_mono (subset_insert _ _) h
    · obtain ⟨f, hf, hfP⟩ := not_disjoint_iff.1 h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hfP
      refine ⟨cst 0, cst (nW + p), mem_insert_self _ _, mem_insert_of_mem hf, ?_⟩
      rw [S_notMem_iff (by simp at hp; omega)]
      intro _
      simp [hEdge]

/-- The marginal contribution of `α`. -/
theorem marginal_iff {B : Finset Fact} (hB : B ⊆ (db nU nW j adj).erase alpha) :
    (Wins (db nU nW j adj) (insert alpha B) ∧ ¬ Wins (db nU nW j adj) B) ↔
      Indep adj nU nW (B ∩ Gf nU nW) ∧ ¬ Disjoint B (Pf nW j) := by
  rw [wins_insert_iff hB, wins_iff hB, not_not]
  tauto

/-! ### The Shapley value -/

theorem indep_congr {B B' : Finset Fact} (h : B ∩ Gf nU nW = B' ∩ Gf nU nW) :
    Indep adj nU nW B ↔ Indep adj nU nW B' := by
  unfold Indep
  have key : ∀ f ∈ Gf nU nW, (f ∈ B ↔ f ∈ B') := by
    intro f hf
    constructor
    · intro hfB; have : f ∈ B ∩ Gf nU nW := mem_inter.2 ⟨hfB, hf⟩
      rw [h] at this; exact (mem_inter.1 this).1
    · intro hfB; have : f ∈ B' ∩ Gf nU nW := mem_inter.2 ⟨hfB, hf⟩
      rw [← h] at this; exact (mem_inter.1 this).1
  have hU : ∀ i < nU, Fact.R (cst (i + 1)) ∈ Gf nU nW := fun i hi =>
    mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)
  have hW : ∀ t < nW, Fact.T (cst t) ∈ Gf nU nW := fun t ht =>
    mem_union_right _ (mem_image.2 ⟨t, mem_range.2 ht, rfl⟩)
  constructor
  · rintro h1 ⟨i, hi, t, ht, ha, hR, hT⟩
    exact h1 ⟨i, hi, t, ht, ha, (key _ (hU i hi)).2 hR, (key _ (hW t ht)).2 hT⟩
  · rintro h1 ⟨i, hi, t, ht, ha, hR, hT⟩
    exact h1 ⟨i, hi, t, ht, ha, (key _ (hU i hi)).1 hR, (key _ (hW t ht)).1 hT⟩

/-- The indicator of independence, as a rational. -/
noncomputable def indInd (adj : ℕ → ℕ → Bool) (nU nW : ℕ) (B : Finset Fact) : ℚ :=
  if Indep adj nU nW B then 1 else 0

/-- **The Shapley value of `α`** in the database with `j` pendants. -/
theorem count_div_db :
    (count ⟨db nU nW j adj, alpha⟩ : ℚ) / ((db nU nW j adj).card.factorial : ℕ) =
      ∑ B ∈ (Gf nU nW).powerset,
        (beta B.card (nU + nW - B.card) - beta B.card (j + (nU + nW) - B.card)) *
          indInd adj nU nW B := by
  classical
  rw [count_div_eq alpha_mem]
  set A := Gf nU nW ∪ Pf nW j
  set Z := Sf nU nW j adj
  -- the marginal contribution only depends on the part in `A`
  let g : Finset Fact → ℚ := fun B =>
    if Indep adj nU nW (B ∩ Gf nU nW) ∧ ¬ Disjoint B (Pf nW j) then 1 else 0
  have h1 : ∀ B ∈ ((db nU nW j adj).erase alpha).powerset,
      beta B.card (((db nU nW j adj).erase alpha).card - B.card) *
        (if Wins (db nU nW j adj) (insert alpha B) ∧ ¬ Wins (db nU nW j adj) B then 1 else 0) =
      beta B.card (0 + (A ∪ Z).card - B.card) * g (B ∩ A) := by
    intro B hB
    have hB' := mem_powerset.1 hB
    rw [erase_alpha_eq] at hB' ⊢
    rw [zero_add]
    congr 1
    have hBA : (B ∩ A) ∩ Gf nU nW = B ∩ Gf nU nW := by
      ext f; simp only [mem_inter, A, mem_union]; tauto
    have hBP : Disjoint (B ∩ A) (Pf nW j) ↔ Disjoint B (Pf nW j) := by
      constructor
      · intro hd
        rw [disjoint_left] at hd ⊢
        intro f hfB hfP
        exact hd (mem_inter.2 ⟨hfB, mem_union_right _ hfP⟩) hfP
      · exact disjoint_of_subset_left inter_subset_left
    simp only [g, hBA, hBP]
    rw [← erase_alpha_eq] at hB'
    simp only [marginal_iff hB']
  rw [sum_congr rfl h1, erase_alpha_eq, sum_null A Z disjoint_GP_Sf 0 g]
  -- split the pendants
  have h2 : ∀ B ∈ A.powerset, beta B.card (0 + A.card - B.card) * g B =
      beta B.card (0 + A.card - B.card) * indInd adj nU nW (B ∩ Gf nU nW) -
        beta B.card (0 + A.card - B.card) *
          (if Disjoint B (Pf nW j) then indInd adj nU nW B else 0) := by
    intro B hB
    have hB' := mem_powerset.1 hB
    simp only [g, indInd]
    by_cases hd : Disjoint B (Pf nW j)
    · have : B ∩ Gf nU nW = B := by
        ext f
        simp only [mem_inter, and_iff_left_iff_imp]
        intro hf
        rcases mem_union.1 (hB' hf) with h | h
        · exact h
        · exact absurd h (disjoint_left.1 hd hf)
      simp only [hd, not_true_eq_false, and_false, if_false, if_true, this]
      split_ifs <;> ring
    · simp only [hd, not_false_eq_true, and_true, if_false]
      ring
  rw [sum_congr rfl h2, sum_sub_distrib]
  have e1 := sum_null (Gf nU nW) (Pf nW j) disjoint_Gf_Pf 0 (indInd adj nU nW)
  have e2 := sum_forced (Gf nU nW) (Pf nW j) disjoint_Gf_Pf 0 (indInd adj nU nW)
  rw [e1, e2, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  rw [card_Gf, card_Pf]
  ring_nf

end Reduction
