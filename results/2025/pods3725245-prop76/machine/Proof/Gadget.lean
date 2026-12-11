import Problem

/-!
# Resilience of `ab|bc|ca` on databases built from the gadget of Figure 13

We fix `n` vertices, `m` edges, and for each edge `j` its source `s j` and target `t j`.
Vertex `i` gets the endpoint fact `A i = s_i →ᵃ t_i` (nodes `2i`, `2i+1`); edge `j` gets
a copy of the pre-gadget of Figure 13 (internal nodes `2n + 5j + 0..4`), glued at the
in-element `t_{s j}` and the out-element `t_{t j}`:

```
A(s j) - P j - Q j - R j - S j - T j - U j - A(t j)
```

is the graph of matches of each completed gadget: an odd path (7 edges). The resilience of the
whole database is then `VC + 3m`.
-/

open Problem

namespace Proof

/-- Two facts forming an `L`-walk of length 2 (a match of `ab|bc|ca`). -/
def IsMatch (f g : Fact) : Prop :=
  f.head = g.tail ∧ [f.label, g.label] ∈ L

theorem satisfies_iff (D : Database) :
    Satisfies L D ↔ ∃ f ∈ D, ∃ g ∈ D, IsMatch f g := by
  constructor
  · rintro ⟨w, ⟨hmem, hchain⟩, hL⟩
    rcases w with _ | ⟨f, _ | ⟨g, _ | ⟨h, w⟩⟩⟩
    · simp [walkLabel, L] at hL
    · simp [walkLabel, L] at hL
    · refine ⟨f, hmem f (by simp), g, hmem g (by simp), ?_, ?_⟩
      · simpa using hchain
      · simpa [walkLabel] using hL
    · simp [walkLabel, L] at hL
  · rintro ⟨f, hf, g, hg, hh, hl⟩
    refine ⟨[f, g], ⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
    · simpa using hh
    · simpa [walkLabel] using hl

theorem resSet_le_iff (D : Database) (K : ℕ) :
    resSet L D ≤ (K : ℕ∞) ↔ ∃ D' ⊆ D, ¬ Satisfies L (D \ D') ∧ D'.card ≤ K := by
  constructor
  · intro h
    have h' : resSet L D < (K : ℕ∞) + 1 := lt_of_le_of_lt h (ENat.lt_add_one_iff
      (ENat.natCast_ne_top K) |>.mpr le_rfl)
    rw [resSet, iInf_lt_iff] at h'
    obtain ⟨D', h'⟩ := h'
    rw [iInf_lt_iff] at h'
    obtain ⟨⟨hsub, hsat⟩, hc⟩ := h'
    refine ⟨D', hsub, hsat, ?_⟩
    have := (ENat.lt_add_one_iff (ENat.natCast_ne_top K)).mp hc
    exact_mod_cast this
  · rintro ⟨D', hsub, hsat, hc⟩
    exact (iInf₂_le D' ⟨hsub, hsat⟩).trans (by exact_mod_cast hc)

/-- `D \ D'` has no match iff `D'` hits every match of `D`. -/
theorem not_satisfies_sdiff_iff (D D' : Database) :
    ¬ Satisfies L (D \ D') ↔ ∀ f ∈ D, ∀ g ∈ D, IsMatch f g → f ∈ D' ∨ g ∈ D' := by
  rw [satisfies_iff]
  constructor
  · intro h f hf g hg hm
    by_contra hc
    push Not at hc
    exact h ⟨f, Finset.mem_sdiff.2 ⟨hf, hc.1⟩, g, Finset.mem_sdiff.2 ⟨hg, hc.2⟩, hm⟩
  · rintro h ⟨f, hf, g, hg, hm⟩
    rw [Finset.mem_sdiff] at hf hg
    rcases h f hf.1 g hg.1 hm with h' | h'
    · exact hf.2 h'
    · exact hg.2 h'

section Gadget

variable (n : ℕ) (s t : ℕ → ℕ)

/-- The endpoint fact of vertex `i`. -/
def fA (i : ℕ) : Fact := ((2 * i : ℕ), .a, (2 * i + 1 : ℕ))
/-- Internal facts of the gadget of edge `j`. -/
def fP (j : ℕ) : Fact := ((2 * s j + 1 : ℕ), .b, (2 * n + 5 * j : ℕ))
def fQ (j : ℕ) : Fact := ((2 * n + 5 * j : ℕ), .c, (2 * n + 5 * j + 1 : ℕ))
def fR (j : ℕ) : Fact := ((2 * n + 5 * j + 1 : ℕ), .a, (2 * n + 5 * j + 2 : ℕ))
def fS (j : ℕ) : Fact := ((2 * n + 5 * j + 2 : ℕ), .b, (2 * n + 5 * j + 3 : ℕ))
def fT (j : ℕ) : Fact := ((2 * n + 5 * j + 3 : ℕ), .c, (2 * n + 5 * j + 4 : ℕ))
def fU (j : ℕ) : Fact := ((2 * t j + 1 : ℕ), .b, (2 * n + 5 * j + 3 : ℕ))

/-- The six internal facts of the gadget copy of edge `j`. -/
def gadget (j : ℕ) : Finset Fact :=
  {fP n s j, fQ n j, fR n j, fS n j, fT n j, fU n t j}

/-- The encoding database. -/
def gdb (m : ℕ) : Finset Fact :=
  (Finset.range n).image fA ∪ (Finset.range m).biUnion (gadget n s t)

variable {n s t}

theorem match_cases {m : ℕ} (hst : ∀ j < m, s j < n ∧ t j < n) {f g : Fact}
    (hf : f ∈ gdb n s t m) (hg : g ∈ gdb n s t m) (hm : IsMatch f g) :
    ∃ j < m, (f = fA (s j) ∧ g = fP n s j) ∨ (f = fP n s j ∧ g = fQ n j) ∨
      (f = fQ n j ∧ g = fR n j) ∨ (f = fR n j ∧ g = fS n j) ∨ (f = fS n j ∧ g = fT n j) ∨
      (f = fU n t j ∧ g = fT n j) ∨ (f = fA (t j) ∧ g = fU n t j) := by
  simp only [gdb, gadget, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hf hg
  rcases hf with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
  rcases hg with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
  simp only [Node, IsMatch, fA, fP, fQ, fR, fS, fT, fU, Fact.head, Fact.tail, Fact.label, L,
    Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, reduceCtorEq, and_true,
    and_false, or_false, false_or, and_self] at hm
  all_goals first
    | (exfalso; have := hst j hj; have := hst j' hj'; omega)
    | (exfalso; have := hst j hj; omega)
    | (exfalso; have := hst j' hj'; omega)
    | (refine ⟨j', hj', ?_⟩
       simp only [Node, fA, fP, fQ, fR, fS, fT, fU, Prod.mk.injEq, reduceCtorEq, and_true, and_false,
        false_and, or_false, false_or, true_and]
       omega)
    | (refine ⟨j, hj, ?_⟩
       simp only [Node, fA, fP, fQ, fR, fS, fT, fU, Prod.mk.injEq, reduceCtorEq, and_true, and_false,
        false_and, or_false, false_or, true_and]
       omega)

theorem fA_mem_gdb {m i : ℕ} (hi : i < n) : fA i ∈ gdb n s t m :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))

theorem mem_gdb_of_mem_gadget {m j : ℕ} (hj : j < m) {x : Fact} (hx : x ∈ gadget n s t j) :
    x ∈ gdb n s t m :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hx⟩)

theorem fP_mem_gdb {m j : ℕ} (hj : j < m) : fP n s j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])
theorem fQ_mem_gdb {m j : ℕ} (hj : j < m) : fQ n j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])
theorem fR_mem_gdb {m j : ℕ} (hj : j < m) : fR n j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])
theorem fS_mem_gdb {m j : ℕ} (hj : j < m) : fS n j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])
theorem fT_mem_gdb {m j : ℕ} (hj : j < m) : fT n j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])
theorem fU_mem_gdb {m j : ℕ} (hj : j < m) : fU n t j ∈ gdb n s t m :=
  mem_gdb_of_mem_gadget hj (by simp [gadget])

/-! ### Upper bound -/

variable (n s t) in
/-- The contingency set built from a vertex cover `C`. -/
def coverSet (m : ℕ) (C : Finset ℕ) : Finset Fact :=
  C.image fA ∪ (Finset.range m).biUnion (fun j =>
    if s j ∈ C then {fQ n j, fS n j, fU n t j} else {fP n s j, fR n j, fT n j})

theorem coverSet_subset {m : ℕ} {C : Finset ℕ} (hCn : C ⊆ Finset.range n) :
    coverSet n s t m C ⊆ gdb n s t m := by
  intro x hx
  simp only [coverSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, hx⟩
  · exact fA_mem_gdb (Finset.mem_range.1 (hCn hi))
  · refine mem_gdb_of_mem_gadget hj ?_
    split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp [gadget]

set_option linter.unnecessarySimpa false in
theorem coverSet_hits {m : ℕ} (hst : ∀ j < m, s j < n ∧ t j < n) {C : Finset ℕ}
    (hC : ∀ j < m, s j ∈ C ∨ t j ∈ C) :
    ∀ f ∈ gdb n s t m, ∀ g ∈ gdb n s t m, IsMatch f g →
      f ∈ coverSet n s t m C ∨ g ∈ coverSet n s t m C := by
  intro f hf g hg hm
  obtain ⟨j, hj, h⟩ := match_cases hst hf hg hm
  have hA : ∀ i ∈ C, fA i ∈ coverSet n s t m C := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hG : ∀ x, x ∈ (if s j ∈ C then ({fQ n j, fS n j, fU n t j} : Finset Fact)
      else {fP n s j, fR n j, fT n j}) → x ∈ coverSet n s t m C := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hx⟩)
  by_cases hs : s j ∈ C
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact Or.inl (hA _ hs)
    all_goals first
      | (left; apply hG; simpa [hs])
      | (right; apply hG; simpa [hs])
  · have ht : t j ∈ C := (hC j hj).resolve_left hs
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    all_goals first
      | exact Or.inl (hA _ ht)
      | (left; apply hG; simpa [hs])
      | (right; apply hG; simpa [hs])

theorem card_coverSet_le (m : ℕ) (C : Finset ℕ) :
    (coverSet n s t m C).card ≤ C.card + 3 * m := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ j ∈ Finset.range m, (if s j ∈ C then ({fQ n j, fS n j, fU n t j} : Finset Fact)
        else {fP n s j, fR n j, fT n j}).card
      ≤ ∑ _j ∈ Finset.range m, 3 := Finset.sum_le_sum fun j _ => by
        split_ifs <;> exact Finset.card_le_three
    _ = 3 * m := by simp [mul_comm]

/-! ### Lower bound -/

/-- Indicator of membership. -/
def ind (D' : Finset Fact) (x : Fact) : ℕ := if x ∈ D' then 1 else 0

theorem ind_le (D' : Finset Fact) (x : Fact) : ind D' x ≤ 1 := by
  unfold ind; split_ifs <;> omega

theorem ind_of_mem {D' : Finset Fact} {x : Fact} (h : x ∈ D') : ind D' x = 1 := by
  simp [ind, h]

theorem ind_or {D' : Finset Fact} {x y : Fact} (h : x ∈ D' ∨ y ∈ D') :
    1 ≤ ind D' x + ind D' y := by
  rcases h with h | h <;> simp [ind, h]

theorem ind_not_mem {D' : Finset Fact} {x : Fact} (h : x ∉ D') : ind D' x = 0 := by
  simp [ind, h]

theorem card_filter_gadget (D' : Finset Fact) (j : ℕ) (ht : t j < n) :
    ((gadget n s t j).filter (· ∈ D')).card = ind D' (fP n s j) + ind D' (fQ n j) +
      ind D' (fR n j) + ind D' (fS n j) + ind D' (fT n j) + ind D' (fU n t j) := by
  rw [Finset.card_filter, gadget]
  rw [Finset.sum_insert (by simp [Node, fP, fQ, fR, fS, fT, fU]),
    Finset.sum_insert (by simp [Node, fQ, fR, fS, fT, fU]),
    Finset.sum_insert (by simp [Node, fR, fS, fT, fU]),
    Finset.sum_insert (by simp [Node, fS, fT, fU]; omega),
    Finset.sum_insert (by simp [Node, fT, fU]), Finset.sum_singleton]
  simp only [ind]
  omega

theorem isMatch_A_P (j : ℕ) : IsMatch (fA (s j)) (fP n s j) := by
  simp [IsMatch, fA, fP, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_P_Q (j : ℕ) : IsMatch (fP n s j) (fQ n j) := by
  simp [IsMatch, fP, fQ, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_Q_R (j : ℕ) : IsMatch (fQ n j) (fR n j) := by
  simp [IsMatch, fQ, fR, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_R_S (j : ℕ) : IsMatch (fR n j) (fS n j) := by
  simp [IsMatch, fR, fS, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_S_T (j : ℕ) : IsMatch (fS n j) (fT n j) := by
  simp [IsMatch, fS, fT, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_U_T (j : ℕ) : IsMatch (fU n t j) (fT n j) := by
  simp [IsMatch, fU, fT, Fact.head, Fact.tail, Fact.label, L]
theorem isMatch_A_U (j : ℕ) : IsMatch (fA (t j)) (fU n t j) := by
  simp [IsMatch, fA, fU, Fact.head, Fact.tail, Fact.label, L]

/-- Each gadget needs three deleted facts, and four when neither endpoint fact is deleted. -/
theorem gadget_count {m : ℕ} (hst : ∀ j < m, s j < n ∧ t j < n) {D' : Finset Fact}
    (hhit : ∀ f ∈ gdb n s t m, ∀ g ∈ gdb n s t m, IsMatch f g → f ∈ D' ∨ g ∈ D')
    {j : ℕ} (hj : j < m) :
    3 + (if fA (s j) ∉ D' ∧ fA (t j) ∉ D' then 1 else 0) ≤
      ((gadget n s t j).filter (· ∈ D')).card := by
  have hs := (hst j hj).1
  have ht := (hst j hj).2
  rw [card_filter_gadget D' j ht]
  have h1 := ind_or (hhit _ (fP_mem_gdb hj) _ (fQ_mem_gdb hj) (isMatch_P_Q j))
  have h2 := ind_or (hhit _ (fQ_mem_gdb hj) _ (fR_mem_gdb hj) (isMatch_Q_R j))
  have h3 := ind_or (hhit _ (fR_mem_gdb hj) _ (fS_mem_gdb hj) (isMatch_R_S j))
  have h4 := ind_or (hhit _ (fS_mem_gdb hj) _ (fT_mem_gdb hj) (isMatch_S_T j))
  have h5 := ind_or (hhit _ (fU_mem_gdb hj) _ (fT_mem_gdb hj) (isMatch_U_T j))
  have := ind_le D' (fP n s j)
  have := ind_le D' (fQ n j)
  have := ind_le D' (fR n j)
  have := ind_le D' (fS n j)
  have := ind_le D' (fT n j)
  have := ind_le D' (fU n t j)
  split_ifs with h
  · have hP := (hhit _ (fA_mem_gdb hs) _ (fP_mem_gdb hj) (isMatch_A_P j)).resolve_left h.1
    have hU := (hhit _ (fA_mem_gdb ht) _ (fU_mem_gdb hj) (isMatch_A_U j)).resolve_left h.2
    rw [ind_of_mem hP, ind_of_mem hU]
    omega
  · omega

theorem lower {m : ℕ} (hst : ∀ j < m, s j < n ∧ t j < n) (D' : Finset Fact)
    (hhit : ∀ f ∈ gdb n s t m, ∀ g ∈ gdb n s t m, IsMatch f g → f ∈ D' ∨ g ∈ D') :
    ∃ C ⊆ Finset.range n, (∀ j < m, s j ∈ C ∨ t j ∈ C) ∧ C.card + 3 * m ≤ D'.card := by
  classical
  set unc := (Finset.range m).filter (fun j => fA (s j) ∉ D' ∧ fA (t j) ∉ D') with hunc
  set CA := (Finset.range n).filter (fun i => fA i ∈ D') with hCA
  refine ⟨CA ∪ unc.image s, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact (Finset.mem_filter.1 hi).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hst j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).1
  · intro j hj
    by_cases hs : fA (s j) ∈ D'
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (hst j hj).1, hs⟩))
    by_cases ht : fA (t j) ∈ D'
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (hst j hj).2, ht⟩))
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hs, ht⟩)))
  · -- the facts of `D'` that are endpoint facts or lie in a gadget
    have hfA : Function.Injective fA := by
      intro i i' h
      simp only [fA, Prod.mk.injEq] at h
      dsimp only [Node] at h
      omega
    have hdisj : Disjoint (CA.image fA)
        ((Finset.range m).biUnion fun j => (gadget n s t j).filter (· ∈ D')) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have hin := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx'
      have hj := (Finset.mem_filter.1 hj).1
      simp only [gadget, Finset.mem_insert, Finset.mem_singleton, fA, fP, fQ, fR, fS, fT, fU,
        Prod.mk.injEq, reduceCtorEq, false_and, and_false, or_false, false_or, Node] at hj
      omega
    have hpd : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => (gadget n s t j).filter (· ∈ D')) := by
      intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hx := (Finset.mem_filter.1 hx).1
      have hx' := (Finset.mem_filter.1 hx').1
      simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      apply hjj'
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fP, fQ, fR, fS, fT, fU, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
        or_false, false_or, Node] at hx' <;> omega
    have hsub : CA.image fA ∪
        ((Finset.range m).biUnion fun j => (gadget n s t j).filter (· ∈ D')) ⊆ D' := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_filter.1 hi).2
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
        exact (Finset.mem_filter.1 hj).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfA,
      Finset.card_biUnion hpd] at hcard
    have hsum : 3 * m + unc.card ≤
        ∑ j ∈ Finset.range m, ((gadget n s t j).filter (· ∈ D')).card := by
      calc 3 * m + unc.card
          = ∑ j ∈ Finset.range m, (3 + if fA (s j) ∉ D' ∧ fA (t j) ∉ D' then 1 else 0) := by
            rw [Finset.sum_add_distrib, hunc, Finset.card_filter]
            simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j hj => gadget_count hst hhit (Finset.mem_range.1 hj)
    have hC : (CA ∪ unc.image s).card ≤ CA.card + unc.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega

/-- **Resilience of the encoding**: `RES ≤ K` iff some vertex cover `C` has `|C| + 3m ≤ K`. -/
theorem resSet_gdb_le_iff {m : ℕ} (hst : ∀ j < m, s j < n ∧ t j < n) (K : ℕ) :
    resSet L (gdb n s t m) ≤ (K : ℕ∞) ↔
      ∃ C ⊆ Finset.range n, (∀ j < m, s j ∈ C ∨ t j ∈ C) ∧ C.card + 3 * m ≤ K := by
  rw [resSet_le_iff]
  constructor
  · rintro ⟨D', -, hsat, hc⟩
    obtain ⟨C, h1, h2, h3⟩ := lower hst D' ((not_satisfies_sdiff_iff _ _).1 hsat)
    exact ⟨C, h1, h2, h3.trans hc⟩
  · rintro ⟨C, hCn, hC, hK⟩
    exact ⟨coverSet n s t m C, coverSet_subset hCn,
      (not_satisfies_sdiff_iff _ _).2 (coverSet_hits hst hC), (card_coverSet_le m C).trans hK⟩

end Gadget

end Proof
