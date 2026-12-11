import Proof.Core
import Proof.Tuples

/-!
# Correctness of the reduction

`IsYes` holds for the reduced instance exactly when `CoreYes` holds (`isYes_reduce_iff`). This
follows the proof of Theorem 4.4: every satisfying assignment of a repair takes the value `0` on
the variables other than `A` and `B`, so it is determined by its `A`- and `B`-values, which form
an incidence `(u, c)` whose `R`- and `T`-facts were added.
-/

open Cslib.Complexity Problem

namespace Proof

variable {Q : Query} (W : NH Q) (G : Graph)

theorem toFinset_tupL (j : Q.Atom) (u c : ℕ) :
    (tupL (Xs Q j) W.A W.B u c).toFinset = graphOf (Q.atomVars j) (val W.A W.B u c) := by
  ext p
  simp [tupL, Xs, graphOf]

/-- The `R`-fact of the vertex `u`. -/
def Rf (u : ℕ) : Fact := ((W.r : ℕ), graphOf (Q.atomVars W.r) (val W.A W.B u 0))

/-- The `T`-fact of the code `c`. -/
def Tf (c : ℕ) : Fact := ((W.t : ℕ), graphOf (Q.atomVars W.t) (val W.A W.B 0 c))

theorem A_ne_B : W.A ≠ W.B := fun h => W.hBr (h ▸ W.hAr)

theorem r_ne_t : W.r ≠ W.t := fun h => W.hAt (h ▸ W.hAr)

theorem s_ne_r : W.s ≠ W.r := fun h => W.hBr (h ▸ W.hBs)

theorem s_ne_t : W.s ≠ W.t := fun h => W.hAt (h ▸ W.hAs)

theorem mem_D {f : Fact} :
    f ∈ (Dlist W G).toFinset ↔ ∃ j : Q.Atom, j ≠ W.r ∧ j ≠ W.t ∧ ∃ uc ∈ incid G,
      f = ((j : ℕ), graphOf (Q.atomVars j) (val W.A W.B uc.1 uc.2)) := by
  simp only [List.mem_toFinset, Dlist, List.mem_flatMap, List.mem_map, others, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, toFinset_tupL]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, uc, huc, rfl⟩; exact ⟨j, h1, h2, uc, huc, rfl⟩
  · rintro ⟨j, h1, h2, uc, huc, rfl⟩; exact ⟨j, ⟨h1, h2⟩, uc, huc, rfl⟩

theorem mem_Dr {f : Fact} :
    f ∈ (Drlist W G).toFinset ↔
      (∃ u ∈ G.vertices, f = Rf W u) ∨ (∃ e ∈ goodEdges G, f = Tf W (code e)) := by
  simp only [List.mem_toFinset, Drlist, List.mem_append, List.mem_map, toFinset_tupL, Rf, Tf]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

/-- Every fact of `D ∪ Dr` has the form `R_j(val u c)` restricted to the variables of `j`. -/
theorem form_of_mem {f : Fact} (hf : f ∈ (Dlist W G).toFinset ∪ (Drlist W G).toFinset) :
    ∃ j : Q.Atom, f.1 = j ∧ ∃ u c, f.2 = graphOf (Q.atomVars j) (val W.A W.B u c) := by
  rcases Finset.mem_union.1 hf with h | h
  · obtain ⟨j, -, -, uc, -, rfl⟩ := (mem_D W G).1 h
    exact ⟨j, rfl, uc.1, uc.2, rfl⟩
  · rcases (mem_Dr W G).1 h with ⟨u, -, rfl⟩ | ⟨e, -, rfl⟩
    · exact ⟨W.r, rfl, u, 0, rfl⟩
    · exact ⟨W.t, rfl, 0, code e, rfl⟩

theorem val_of_ne {u c v : ℕ} (hA : v ≠ W.A) (hB : v ≠ W.B) : val W.A W.B u c v = 0 := by
  simp [val, hA, hB]

theorem val_A (u c : ℕ) : val W.A W.B u c W.A = u := by simp [val]

theorem val_B (u c : ℕ) : val W.A W.B u c W.B = c := by
  simp [val, (A_ne_B W).symm]

theorem fact_s {g : Finset (ℕ × ℕ)}
    (hf : ((W.s : ℕ), g) ∈ (Dlist W G).toFinset ∪ (Drlist W G).toFinset) :
    ∃ uc ∈ incid G, g = graphOf (Q.atomVars W.s) (val W.A W.B uc.1 uc.2) := by
  rcases Finset.mem_union.1 hf with h | h
  · obtain ⟨j, -, -, uc, huc, h⟩ := (mem_D W G).1 h
    simp only [Prod.mk.injEq] at h
    have : W.s = j := Fin.ext h.1
    subst this
    exact ⟨uc, huc, h.2⟩
  · rcases (mem_Dr W G).1 h with ⟨u, -, h⟩ | ⟨e, -, h⟩
    · simp only [Rf, Prod.mk.injEq] at h
      exact absurd (Fin.ext h.1) (s_ne_r W)
    · simp only [Tf, Prod.mk.injEq] at h
      exact absurd (Fin.ext h.1) (s_ne_t W)

theorem not_mem_D_r {g : Finset (ℕ × ℕ)} : ((W.r : ℕ), g) ∉ (Dlist W G).toFinset := by
  intro h
  obtain ⟨j, hj, -, uc, -, h⟩ := (mem_D W G).1 h
  simp only [Prod.mk.injEq] at h
  exact hj (Fin.ext h.1).symm

theorem not_mem_D_t {g : Finset (ℕ × ℕ)} : ((W.t : ℕ), g) ∉ (Dlist W G).toFinset := by
  intro h
  obtain ⟨j, -, hj, uc, -, h⟩ := (mem_D W G).1 h
  simp only [Prod.mk.injEq] at h
  exact hj (Fin.ext h.1).symm

theorem Rf_inj {u u' : ℕ} (h : Rf W u = Rf W u') : u = u' := by
  simp only [Rf, Prod.mk.injEq, true_and] at h
  have := apply_eq_of_graphOf_eq h W.hAr
  rwa [val_A, val_A] at this

theorem Tf_inj {c c' : ℕ} (h : Tf W c = Tf W c') : c = c' := by
  simp only [Tf, Prod.mk.injEq, true_and] at h
  have := apply_eq_of_graphOf_eq h W.hBt
  rwa [val_B, val_B] at this

theorem Rf_ne_Tf (u c : ℕ) : Rf W u ≠ Tf W c := by
  intro h
  simp only [Rf, Tf, Prod.mk.injEq] at h
  exact r_ne_t W (Fin.ext h.1)

theorem Rf_mem_Dr {u : ℕ} (hu : u ∈ G.vertices) : Rf W u ∈ (Drlist W G).toFinset :=
  (mem_Dr W G).2 (Or.inl ⟨u, hu, rfl⟩)

theorem Tf_mem_Dr {c : ℕ} (hc : c ∈ codes G) : Tf W c ∈ (Drlist W G).toFinset := by
  obtain ⟨e, he, rfl⟩ := mem_codes.1 hc
  exact (mem_Dr W G).2 (Or.inr ⟨e, he, rfl⟩)

/-- The assignment with `A ↦ u`, `B ↦ c`, everything else `↦ 0`. -/
def psi (uc : ℕ × ℕ) : Finset (ℕ × ℕ) := graphOf Q.vars (val W.A W.B uc.1 uc.2)

theorem restrict_psi (uc : ℕ × ℕ) (j : Q.Atom) :
    restrict (psi W uc) (Q.atomVars j) = graphOf (Q.atomVars j) (val W.A W.B uc.1 uc.2) :=
  restrict_graphOf _ (atomVars_subset_vars j)

theorem restrict_psi_r (uc : ℕ × ℕ) :
    ((W.r : ℕ), restrict (psi W uc) (Q.atomVars W.r)) = Rf W uc.1 := by
  rw [restrict_psi, Rf]
  congr 1
  refine graphOf_congr fun v hv => ?_
  have hvB : v ≠ W.B := fun h => W.hBr (h ▸ hv)
  simp [val, hvB]

theorem restrict_psi_t (uc : ℕ × ℕ) :
    ((W.t : ℕ), restrict (psi W uc) (Q.atomVars W.t)) = Tf W uc.2 := by
  rw [restrict_psi, Tf]
  congr 1
  refine graphOf_congr fun v hv => ?_
  have hvA : v ≠ W.A := fun h => W.hAt (h ▸ hv)
  simp [val, hvA]

theorem psi_injective : Function.Injective (psi W) := by
  intro uc uc' h
  have hA := apply_eq_of_graphOf_eq h (atomVars_subset_vars W.r W.hAr)
  have hB := apply_eq_of_graphOf_eq h (atomVars_subset_vars W.t W.hBt)
  rw [val_A, val_A] at hA
  rw [val_B, val_B] at hB
  exact Prod.ext hA hB

theorem mem_of_mem_incid {uc : ℕ × ℕ} (h : uc ∈ incid G) :
    uc.1 ∈ G.vertices ∧ uc.2 ∈ codes G := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_incid.1 h
  · exact ⟨(mem_goodEdges.1 he).2.2.1, mem_codes.2 ⟨e, he, rfl⟩⟩
  · exact ⟨(mem_goodEdges.1 he).2.2.2, mem_codes.2 ⟨e, he, rfl⟩⟩

theorem isDatabaseFor_of_form {D : Database}
    (h : ∀ f ∈ D, ∃ j : Q.Atom, f.1 = j ∧ ∃ u c, f.2 = graphOf (Q.atomVars j) (val W.A W.B u c)) :
    IsDatabaseFor Q D := by
  intro f hf
  obtain ⟨j, h1, u, c, h2⟩ := h f hf
  refine ⟨h1 ▸ j.2, ?_⟩
  have : (⟨f.1, h1 ▸ j.2⟩ : Q.Atom) = j := Fin.ext h1
  rw [this, h2]
  exact isTupleOver_graphOf _ _

theorem sat_form {D' : Database} (hD' : D' ⊆ (Dlist W G).toFinset ∪ (Drlist W G).toFinset)
    {w : Finset (ℕ × ℕ)} (hw : IsSatisfyingAssignment Q D' w) :
    ∃ uc ∈ incid G, w = psi W uc ∧ Rf W uc.1 ∈ D' ∧ Tf W uc.2 ∈ D' := by
  obtain ⟨uc, huc, hs⟩ := fact_s W G (hD' (hw.2 W.s))
  have hsub : w ⊆ psi W uc := by
    intro p hp
    have hp1 : p.1 ∈ Q.vars := by rw [← hw.1.1]; exact Finset.mem_image_of_mem _ hp
    rw [psi, mem_graphOf]
    refine ⟨hp1, ?_⟩
    by_cases hA : p.1 = W.A
    · have : p ∈ restrict w (Q.atomVars W.s) := Finset.mem_filter.2 ⟨hp, hA ▸ W.hAs⟩
      rw [hs, mem_graphOf] at this
      exact this.2
    by_cases hB : p.1 = W.B
    · have : p ∈ restrict w (Q.atomVars W.s) := Finset.mem_filter.2 ⟨hp, hB ▸ W.hBs⟩
      rw [hs, mem_graphOf] at this
      exact this.2
    obtain ⟨i, hi⟩ := mem_vars.1 hp1
    obtain ⟨j, hj, u', c', hg⟩ := form_of_mem W G (hD' (hw.2 i))
    have hij : i = j := Fin.ext hj
    subst hij
    have : p ∈ restrict w (Q.atomVars i) := Finset.mem_filter.2 ⟨hp, hi⟩
    simp only at hg
    rw [hg, mem_graphOf] at this
    rw [this.2, val_of_ne W hA hB, val_of_ne W hA hB]
  have hw' : w = psi W uc := eq_of_subset_of_isTupleOver hw.1 (isTupleOver_graphOf _ _) hsub
  refine ⟨uc, huc, hw', ?_, ?_⟩
  · rw [← restrict_psi_r, ← hw']; exact hw.2 W.r
  · rw [← restrict_psi_t, ← hw']; exact hw.2 W.t

theorem psi_sat {D' : Database} (hD : (Dlist W G).toFinset ⊆ D') {uc : ℕ × ℕ}
    (huc : uc ∈ incid G) (hr : Rf W uc.1 ∈ D') (ht : Tf W uc.2 ∈ D') :
    IsSatisfyingAssignment Q D' (psi W uc) := by
  refine ⟨isTupleOver_graphOf _ _, fun i => ?_⟩
  by_cases hir : i = W.r
  · subst hir; rw [restrict_psi_r]; exact hr
  by_cases hit : i = W.t
  · subst hit; rw [restrict_psi_t]; exact ht
  · apply hD
    rw [mem_D]
    exact ⟨i, hir, hit, uc, huc, by rw [restrict_psi]⟩

theorem isYes_reduce_iff (q : Param) (W : NH q.1) (x : CliqueInstance) :
    IsYes q (reduce W x) ↔ CoreYes x.graph x.m := by
  classical
  set G := x.graph
  have hform : ∀ f ∈ (Dlist W G).toFinset ∪ (Drlist W G).toFinset,
      ∃ j : q.1.Atom, f.1 = j ∧ ∃ u c, f.2 = graphOf (q.1.atomVars j) (val W.A W.B u c) :=
    fun f hf => form_of_mem W G hf
  constructor
  · rintro ⟨-, -, D', ⟨h1, h2, h3⟩, hτ⟩
    change (Dlist W G).toFinset ⊆ D' at h1
    change D' ⊆ (Dlist W G).toFinset ∪ (Drlist W G).toFinset at h2
    change (D' \ (Dlist W G).toFinset).card ≤ theta x.m at h3
    change tau G x.m ≤ bagSetValue q.1 D' at hτ
    set U₁ := G.vertices.toFinset.filter (fun u => Rf W u ∈ D')
    set U₂ := (codes G).filter (fun c => Tf W c ∈ D')
    refine ⟨U₁, U₂, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_⟩
    · have hsub : U₁.image (Rf W) ∪ U₂.image (Tf W) ⊆ D' \ (Dlist W G).toFinset := by
        intro f hf
        rcases Finset.mem_union.1 hf with hf | hf
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
          exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hu).2, not_mem_D_r W G⟩
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
          exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hc).2, not_mem_D_t W G⟩
      have hdisj : Disjoint (U₁.image (Rf W)) (U₂.image (Tf W)) := by
        rw [Finset.disjoint_left]
        intro f hf hf'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hf'
        exact Rf_ne_Tf W u c hc.symm
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Rf_inj W h),
        Finset.card_image_of_injective _ (fun _ _ h => Tf_inj W h)] at this
      omega
    · refine hτ.trans ?_
      set P := (incid G).toFinset.filter (fun p => p.1 ∈ U₁ ∧ p.2 ∈ U₂)
      have hsub : {w | IsSatisfyingAssignment q.1 D' w} ⊆ psi W '' (P : Set (ℕ × ℕ)) := by
        intro w hw
        obtain ⟨uc, huc, rfl, hr, ht⟩ := sat_form W G h2 hw
        have hm := mem_of_mem_incid G huc
        refine ⟨uc, ?_, rfl⟩
        simp only [P, U₁, U₂, Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset,
          Finset.mem_filter]
        exact ⟨huc, ⟨hm.1, hr⟩, ⟨hm.2, ht⟩⟩
      calc bagSetValue q.1 D' ≤ (psi W '' (P : Set (ℕ × ℕ))).ncard :=
            Set.ncard_le_ncard hsub ((P.finite_toSet).image _)
        _ ≤ (P : Set (ℕ × ℕ)).ncard := Set.ncard_image_le P.finite_toSet
        _ = Nc G U₁ U₂ := Set.ncard_coe_finset _
  · rintro ⟨U₁, U₂, hU₁, hU₂, hcost, hτ⟩
    refine ⟨isDatabaseFor_of_form W fun f hf => hform f (Finset.mem_union_left _ hf),
      isDatabaseFor_of_form W fun f hf => hform f (Finset.mem_union_right _ hf),
      (Dlist W G).toFinset ∪ U₁.image (Rf W) ∪ U₂.image (Tf W), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro f hf; exact Finset.mem_union_left _ (Finset.mem_union_left _ hf)
    · intro f hf
      change f ∈ (Dlist W G).toFinset ∪ (Drlist W G).toFinset
      rcases Finset.mem_union.1 hf with hf | hf
      · rcases Finset.mem_union.1 hf with hf | hf
        · exact Finset.mem_union_left _ hf
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
          exact Finset.mem_union_right _ (Rf_mem_Dr W G (by simpa using hU₁ hu))
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
        exact Finset.mem_union_right _ (Tf_mem_Dr W G (hU₂ hc))
    · change (((Dlist W G).toFinset ∪ U₁.image (Rf W) ∪ U₂.image (Tf W)) \
        (Dlist W G).toFinset).card ≤ theta x.m
      have hsub : ((Dlist W G).toFinset ∪ U₁.image (Rf W) ∪ U₂.image (Tf W)) \
          (Dlist W G).toFinset ⊆ U₁.image (Rf W) ∪ U₂.image (Tf W) := by
        intro f hf
        rw [Finset.mem_sdiff] at hf
        rcases Finset.mem_union.1 hf.1 with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact absurd h hf.2
          · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      calc _ ≤ (U₁.image (Rf W) ∪ U₂.image (Tf W)).card := Finset.card_le_card hsub
        _ ≤ (U₁.image (Rf W)).card + (U₂.image (Tf W)).card := Finset.card_union_le _ _
        _ ≤ U₁.card + U₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ theta x.m := hcost
    · change tau G x.m ≤ bagSetValue q.1 _
      refine hτ.trans ?_
      set D' := (Dlist W G).toFinset ∪ U₁.image (Rf W) ∪ U₂.image (Tf W)
      set P := (incid G).toFinset.filter (fun p => p.1 ∈ U₁ ∧ p.2 ∈ U₂)
      have hsub : psi W '' (P : Set (ℕ × ℕ)) ⊆ {w | IsSatisfyingAssignment q.1 D' w} := by
        rintro _ ⟨uc, huc, rfl⟩
        simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset] at huc
        refine psi_sat W G (fun f hf => ?_) huc.1 ?_ ?_
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hf)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ huc.2.1))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ huc.2.2)
      calc Nc G U₁ U₂ = (P : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
        _ = (psi W '' (P : Set (ℕ × ℕ))).ncard :=
            (Set.ncard_image_of_injective _ (psi_injective W)).symm
        _ ≤ bagSetValue q.1 D' := Set.ncard_le_ncard hsub (finite_satisfying _ _)

end Proof
