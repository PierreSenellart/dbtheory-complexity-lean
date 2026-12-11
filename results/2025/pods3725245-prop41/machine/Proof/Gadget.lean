import Problem

/-!
# The `aa`-gadget database of Proposition 4.1

For an oriented multigraph with vertices `0, …, n-1` and edges `j < m` going from `tl j` to
`hd j`, the database `db n tl hd m` of the paper's proof of Proposition 4.1 has the nodes

* `s_i = i` and `t_i = n + i` for each vertex `i < n`,
* `t_{j,1} = 2n + 3j`, `t_{j,2} = 2n + 3j + 1`, `t_{j,3} = 2n + 3j + 2` for each edge `j < m`,

and the facts `s_i → t_i` (`SF`), and for each edge `j`: `t_{tl j} → t_{j,1}` (`AF`),
`t_{j,1} → t_{j,2}` (`BF`), `t_{j,2} → t_{j,3}` (`CF`), `t_{hd j} → t_{j,2}` (`DF`).

The graph of `aa`-matches is the 5-subdivision of the multigraph (`pair`), and we show directly
(combining the paper's argument with Proposition 4.2 for `ℓ = 5`) that a vertex cover `CI`
gives a cut of size `|CI| + 2m` (`dir1`), and that a cut `X` gives a vertex cover of size at
most `|X| - 2m` (`dir2`).
-/

namespace Gadget

open Problem

variable (n : ℕ) (tl hd : ℕ → ℕ)

/-- `s_i → t_i`. -/
def SF (i : ℕ) : Fact := (i, .a, n + i)
/-- `t_{tl j} → t_{j,1}`. -/
def AF (j : ℕ) : Fact := (n + tl j, .a, 2 * n + 3 * j)
/-- `t_{j,1} → t_{j,2}`. -/
def BF (j : ℕ) : Fact := (2 * n + 3 * j, .a, 2 * n + 3 * j + 1)
/-- `t_{j,2} → t_{j,3}`. -/
def CF (j : ℕ) : Fact := (2 * n + 3 * j + 1, .a, 2 * n + 3 * j + 2)
/-- `t_{hd j} → t_{j,2}`. -/
def DF (j : ℕ) : Fact := (n + hd j, .a, 2 * n + 3 * j + 1)

/-- The facts `D_e` of the gadget of edge `j`. -/
def gad (j : ℕ) : Database := {AF n tl j, BF n j, CF n j, DF n hd j}

/-- The database `Ξ`. -/
def db (m : ℕ) : Database :=
  (Finset.range n).image (SF n) ∪ (Finset.range m).biUnion (gad n tl hd)

variable {n tl hd}

theorem mem_gad {j : ℕ} {f : Fact} :
    f ∈ gad n tl hd j ↔ f = AF n tl j ∨ f = BF n j ∨ f = CF n j ∨ f = DF n hd j := by
  simp [gad]

theorem mem_db {m : ℕ} {f : Fact} :
    f ∈ db n tl hd m ↔ (∃ i < n, f = SF n i) ∨
      ∃ j < m, f = AF n tl j ∨ f = BF n j ∨ f = CF n j ∨ f = DF n hd j := by
  simp only [db, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
    mem_gad]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hj, h⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hj, h⟩

/-- `Q_{aa}` holds exactly when two facts are consecutive. -/
theorem satisfies_aa_iff (D : Database) :
    Satisfies langAA D ↔ ∃ p q r, (p, Letter.a, q) ∈ D ∧ (q, Letter.a, r) ∈ D := by
  simp [Satisfies, langAA, HasWalk, WalkFrom]

theorem fact_eq {p q p' q' : ℕ} :
    ((p, Letter.a, q) : Fact) = (p', Letter.a, q') ↔ p = p' ∧ q = q' := by
  simp

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The graph of `aa`-matches**: two consecutive facts of `Ξ` are two consecutive facts of
the path `SF (tl j) - AF j - BF j - CF j - DF j - SF (hd j)` of some edge `j`. -/
theorem pair {m : ℕ} (hb : ∀ j < m, tl j < n ∧ hd j < n) {p q r : ℕ}
    (h1 : (p, Letter.a, q) ∈ db n tl hd m) (h2 : (q, Letter.a, r) ∈ db n tl hd m) :
    ∃ j < m,
      ((p, Letter.a, q) = SF n (tl j) ∧ (q, Letter.a, r) = AF n tl j) ∨
      ((p, Letter.a, q) = SF n (hd j) ∧ (q, Letter.a, r) = DF n hd j) ∨
      ((p, Letter.a, q) = AF n tl j ∧ (q, Letter.a, r) = BF n j) ∨
      ((p, Letter.a, q) = BF n j ∧ (q, Letter.a, r) = CF n j) ∨
      ((p, Letter.a, q) = DF n hd j ∧ (q, Letter.a, r) = CF n j) := by
  rw [mem_db] at h1 h2
  simp only [SF, AF, BF, CF, DF, fact_eq] at h1 h2 ⊢
  rcases h1 with ⟨i, hi, h1⟩ | ⟨j, hj, h1 | h1 | h1 | h1⟩ <;>
  rcases h2 with ⟨i', hi', h2⟩ | ⟨j', hj', h2 | h2 | h2 | h2⟩
  all_goals
    first
    | (exfalso; omega)
    | (have := hb j' hj'; first | (exfalso; omega) | exact ⟨j', hj', by omega⟩)
    | (have := hb j hj; first | (exfalso; omega) | exact ⟨j, hj, by omega⟩)

theorem SF_mem {m i : ℕ} (hi : i < n) : SF n i ∈ db n tl hd m := by
  rw [mem_db]; exact Or.inl ⟨i, hi, rfl⟩

theorem gad_subset {m j : ℕ} (hj : j < m) : gad n tl hd j ⊆ db n tl hd m := fun f hf => by
  rw [mem_db]; exact Or.inr ⟨j, hj, mem_gad.1 hf⟩

theorem AF_mem_gad {j : ℕ} : AF n tl j ∈ gad n tl hd j := by simp [gad]
theorem BF_mem_gad {j : ℕ} : BF n j ∈ gad n tl hd j := by simp [gad]
theorem CF_mem_gad {j : ℕ} : CF n j ∈ gad n tl hd j := by simp [gad]
theorem DF_mem_gad {j : ℕ} : DF n hd j ∈ gad n tl hd j := by simp [gad]

theorem resAtMost_mono {L : Set (List Letter)} {D : Database} {k k' : ℕ} (h : ResAtMost L D k)
    (hk : k ≤ k') : ResAtMost L D k' := by
  obtain ⟨X, h1, h2, h3⟩ := h
  exact ⟨X, h1, h2, h3.trans hk⟩

/-- **From a vertex cover to a cut** (the "only if" direction of Proposition 4.2, read on the
graph of `aa`-matches): a cover `CI` of the multigraph gives a cut of `Ξ` with `|CI| + 2m`
facts. -/
theorem dir1 {m : ℕ} (hb : ∀ j < m, tl j < n ∧ hd j < n) (CI : Finset ℕ)
    (hcov : ∀ j < m, tl j ∈ CI ∨ hd j ∈ CI) :
    ResAtMost langAA (db n tl hd m) (CI.card + 2 * m) := by
  classical
  let X : Database := (CI.filter (· < n)).image (SF n) ∪
    (Finset.range m).biUnion fun j =>
      if tl j ∈ CI then ({BF n j, DF n hd j} : Database) else {AF n tl j, CF n j}
  have hSX : ∀ i ∈ CI, i < n → SF n i ∈ X := fun i hi hin =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, hin⟩))
  have hGX : ∀ j < m, ∀ f, f ∈ (if tl j ∈ CI then ({BF n j, DF n hd j} : Database)
      else {AF n tl j, CF n j}) → f ∈ X := fun j hj f hf =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hf⟩)
  refine ⟨X, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      exact SF_mem (Finset.mem_filter.1 hi).2
    · obtain ⟨j, hj, hf⟩ := Finset.mem_biUnion.1 hf
      rw [Finset.mem_range] at hj
      refine gad_subset hj ?_
      split_ifs at hf <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hf <;>
        rcases hf with rfl | rfl <;> simp [gad]
  · rw [satisfies_aa_iff]
    rintro ⟨p, q, r, h1, h2⟩
    rw [Finset.mem_sdiff] at h1 h2
    obtain ⟨j, hj, h⟩ := pair hb h1.1 h2.1
    have hbj := hb j hj
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;>
      rw [e2] at h2
    · by_cases ht : tl j ∈ CI
      · exact h1.2 (hSX _ ht hbj.1)
      · exact h2.2 (hGX j hj _ (by simp [ht]))
    · by_cases ht : tl j ∈ CI
      · exact h2.2 (hGX j hj _ (by simp [ht]))
      · exact h1.2 (hSX _ ((hcov j hj).resolve_left ht) hbj.2)
    · by_cases ht : tl j ∈ CI
      · exact h2.2 (hGX j hj _ (by simp [ht]))
      · exact h1.2 (hGX j hj _ (by simp [ht]))
    · by_cases ht : tl j ∈ CI
      · exact h1.2 (hGX j hj _ (by simp [ht]))
      · exact h2.2 (hGX j hj _ (by simp [ht]))
    · by_cases ht : tl j ∈ CI
      · exact h1.2 (hGX j hj _ (by simp [ht]))
      · exact h2.2 (hGX j hj _ (by simp [ht]))
  · calc X.card ≤ ((CI.filter (· < n)).image (SF n)).card + ((Finset.range m).biUnion fun j =>
          if tl j ∈ CI then ({BF n j, DF n hd j} : Database) else {AF n tl j, CF n j}).card :=
          Finset.card_union_le _ _
      _ ≤ CI.card + ∑ j ∈ Finset.range m, 2 := by
          gcongr
          · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
          · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
            split_ifs
            · exact Finset.card_le_two
            · exact Finset.card_le_two
      _ = CI.card + 2 * m := by simp [mul_comm]

/-- Heads of gadget facts. -/
theorem head_gad {j : ℕ} {f : Fact} (hf : f ∈ gad n tl hd j) :
    2 * n + 3 * j ≤ f.2.2 ∧ f.2.2 ≤ 2 * n + 3 * j + 2 := by
  rcases mem_gad.1 hf with rfl | rfl | rfl | rfl <;> simp [AF, BF, CF, DF]

theorem gad_disjoint {j j' : ℕ} (h : j ≠ j') : Disjoint (gad n tl hd j) (gad n tl hd j') :=
  Finset.disjoint_left.2 fun f hf hf' => by
    have := head_gad hf
    have := head_gad hf'
    omega

theorem SF_not_mem_gad {i j : ℕ} (hi : i < n) : SF n i ∉ gad n tl hd j := fun hf => by
  have := head_gad hf
  simp [SF] at this
  omega

/-- **From a cut to a vertex cover** (the "if" direction of Proposition 4.2, read on the graph of
`aa`-matches): a cut `X` of `Ξ` gives a cover of the multigraph with at most `|X| - 2m`
vertices. -/
theorem dir2 {m : ℕ} (hb : ∀ j < m, tl j < n ∧ hd j < n) (X : Database)
    (hno : ¬ Satisfies langAA (db n tl hd m \ X)) :
    ∃ CI : Finset ℕ, CI ⊆ Finset.range n ∧ CI.card + 2 * m ≤ X.card ∧
      ∀ j < m, tl j ∈ CI ∨ hd j ∈ CI := by
  classical
  have hcut : ∀ p q r, (p, Letter.a, q) ∈ db n tl hd m → (q, Letter.a, r) ∈ db n tl hd m →
      (p, Letter.a, q) ∈ X ∨ (q, Letter.a, r) ∈ X := by
    intro p q r h1 h2
    by_contra h
    push Not at h
    exact hno ((satisfies_aa_iff _).2 ⟨p, q, r, Finset.mem_sdiff.2 ⟨h1, h.1⟩,
      Finset.mem_sdiff.2 ⟨h2, h.2⟩⟩)
  -- the five `aa`-matches of each gadget
  have hSA : ∀ j < m, SF n (tl j) ∈ X ∨ AF n tl j ∈ X := fun j hj =>
    hcut _ _ _ (SF_mem (hb j hj).1) (gad_subset hj AF_mem_gad)
  have hSD : ∀ j < m, SF n (hd j) ∈ X ∨ DF n hd j ∈ X := fun j hj =>
    hcut _ _ _ (SF_mem (hb j hj).2) (gad_subset hj DF_mem_gad)
  have hAB : ∀ j < m, AF n tl j ∈ X ∨ BF n j ∈ X := fun j hj =>
    hcut _ _ _ (gad_subset hj AF_mem_gad) (gad_subset hj BF_mem_gad)
  have hBC : ∀ j < m, BF n j ∈ X ∨ CF n j ∈ X := fun j hj =>
    hcut _ _ _ (gad_subset hj BF_mem_gad) (gad_subset hj CF_mem_gad)
  have hDC : ∀ j < m, DF n hd j ∈ X ∨ CF n j ∈ X := fun j hj =>
    hcut _ _ (2 * n + 3 * j + 2) (gad_subset hj DF_mem_gad) (gad_subset hj CF_mem_gad)
  -- distinctness of the facts of a gadget
  have hne : ∀ j < m, AF n tl j ≠ BF n j ∧ AF n tl j ≠ CF n j ∧ AF n tl j ≠ DF n hd j ∧
      BF n j ≠ CF n j ∧ BF n j ≠ DF n hd j ∧ CF n j ≠ DF n hd j := by
    intro j hj
    have := hb j hj
    simp only [AF, BF, CF, DF, ne_eq, fact_eq]
    omega
  let c : ℕ → ℕ := fun j => (X ∩ gad n tl hd j).card
  have hpair : ∀ j, ∀ f g, f ≠ g → f ∈ X → g ∈ X → f ∈ gad n tl hd j → g ∈ gad n tl hd j →
      2 ≤ c j := by
    intro j f g hfg hf hg hf' hg'
    have : ({f, g} : Database) ⊆ X ∩ gad n tl hd j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [*]
    exact (Finset.card_pair hfg).symm.le.trans (Finset.card_le_card this)
  have htwo : ∀ j < m, 2 ≤ c j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne j hj
    rcases hAB j hj with hA | hB <;> rcases hDC j hj with hD | hC
    · exact hpair j _ _ h3 hA hD AF_mem_gad DF_mem_gad
    · exact hpair j _ _ h2 hA hC AF_mem_gad CF_mem_gad
    · exact hpair j _ _ h5 hB hD BF_mem_gad DF_mem_gad
    · exact hpair j _ _ h4 hB hC BF_mem_gad CF_mem_gad
  let J3 : Finset ℕ := (Finset.range m).filter fun j => 3 ≤ c j
  let V0 : Finset ℕ := (Finset.range n).filter fun i => SF n i ∈ X
  refine ⟨V0 ∪ J3.image tl, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact (Finset.mem_filter.1 hi).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hb j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).1
  · -- counting
    have hinj : Set.InjOn (SF n) V0 := fun i _ i' _ h => by
      simp only [SF, fact_eq] at h; exact h.1
    have hdisj : Disjoint (V0.image (SF n))
        ((Finset.range m).biUnion fun j => X ∩ gad n tl hd j) := by
      refine Finset.disjoint_left.2 fun f hf hf' => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hf'
      exact SF_not_mem_gad (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
        (Finset.mem_inter.1 hj).2
    have hsub : V0.image (SF n) ∪ ((Finset.range m).biUnion fun j => X ∩ gad n tl hd j) ⊆ X := by
      intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
        exact (Finset.mem_filter.1 hi).2
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hf
        exact (Finset.mem_inter.1 hj).1
    have hcardX := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Finset.card_biUnion (fun j _ j' _ h =>
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right (gad_disjoint h)))]
      at hcardX
    have hsum : 2 * m + J3.card ≤ ∑ j ∈ Finset.range m, c j := by
      have : ∑ j ∈ Finset.range m, (2 + if 3 ≤ c j then 1 else 0) ≤
          ∑ j ∈ Finset.range m, c j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := htwo j (Finset.mem_range.1 hj)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.card_filter] at this
      simpa [mul_comm] using this
    have hsum' : 2 * m + J3.card ≤ ∑ j ∈ Finset.range m, (X ∩ gad n tl hd j).card := hsum
    have := (Finset.card_union_le V0 (J3.image tl)).trans
      (Nat.add_le_add_left (Finset.card_image_le (s := J3) (f := tl)) _)
    omega
  · intro j hj
    by_contra hcon
    push Not at hcon
    have ht : SF n (tl j) ∉ X := fun h =>
      hcon.1 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hb j hj).1, h⟩))
    have hh : SF n (hd j) ∉ X := fun h =>
      hcon.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hb j hj).2, h⟩))
    have hA := (hSA j hj).resolve_left ht
    have hD := (hSD j hj).resolve_left hh
    have h3 : 3 ≤ c j := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne j hj
      rcases hBC j hj with hB | hC
      · have : ({AF n tl j, BF n j, DF n hd j} : Database) ⊆ X ∩ gad n tl hd j := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [*, gad]
        refine le_trans ?_ (Finset.card_le_card this)
        rw [Finset.card_insert_of_notMem (by simp [h1, h3]), Finset.card_pair h5]
      · have : ({AF n tl j, CF n j, DF n hd j} : Database) ⊆ X ∩ gad n tl hd j := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [*, gad]
        refine le_trans ?_ (Finset.card_le_card this)
        rw [Finset.card_insert_of_notMem (by simp [h2, h3]), Finset.card_pair h6]
    exact hcon.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h3⟩)))

end Gadget
