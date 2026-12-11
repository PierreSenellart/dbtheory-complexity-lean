import Problem

/-!
# Composites of copies of a hypergraph, and condensation on the copies

This is the abstract core of Claim 4.12 combined with Claim 4.8: if the hypergraph of the
completion of a gadget condenses to some hypergraph, then a composite made of copies of it
(glued along the images of the frozen nodes `B = {F_in, F_out}`) has a hitting set of size `≤ k`
iff the composite of the condensed copies has one.
-/

namespace Proof

open Problem (CondenseStep IsCondensationOf)

variable {α β : Type}

/-- `H` has a hitting set of at most `k` nodes. -/
def Hit (H : Problem.Hypergraph β) (k : ℕ) : Prop :=
  ∃ X : Finset β, (↑X : Set β) ⊆ H.V ∧ (∀ e ∈ H.E, ∃ y ∈ X, y ∈ e) ∧ X.card ≤ k

/-- Data for a composite of `M` copies of hypergraphs on `α`, embedded in `β` by `φ i`. -/
structure CompData (α β : Type) where
  B : Set α
  C : Set α
  M : ℕ
  φ : ℕ → α → β
  VF : Set β

/-- The composite of the copies `f i` (`i < M`), plus the extra nodes `VF`. -/
def CompData.comp (d : CompData α β) (f : ℕ → Problem.Hypergraph α) : Problem.Hypergraph β where
  V := d.VF ∪ {z | ∃ i < d.M, ∃ x ∈ (f i).V, z = d.φ i x}
  E := {e | ∃ i < d.M, ∃ x ∈ (f i).E, e = d.φ i '' x}

/-- The copies are injective, and the images of nodes outside of `B` are private to their copy
and are not extra nodes. -/
structure CompData.Valid (d : CompData α β) : Prop where
  inj : ∀ i < d.M, Function.Injective (d.φ i)
  sep : ∀ i < d.M, ∀ j < d.M, ∀ x ∈ d.C, x ∉ d.B → ∀ y ∈ d.C, d.φ i x = d.φ j y → i = j
  vf : ∀ i < d.M, ∀ x ∈ d.C, x ∉ d.B → d.φ i x ∉ d.VF

/-- All nodes and hyperedges are within `C`. -/
def Good (C : Set α) (H : Problem.Hypergraph α) : Prop := H.V ⊆ C ∧ ∀ e ∈ H.E, e ⊆ C

theorem _root_.Problem.CondenseStep.V_subset {H H' : Problem.Hypergraph α} (h : CondenseStep H H') : H'.V ⊆ H.V := by
  cases h with
  | edgeDom => exact le_rfl
  | nodeDom => exact Set.sdiff_subset

theorem _root_.Problem.CondenseStep.good {C : Set α} {H H' : Problem.Hypergraph α} (h : CondenseStep H H')
    (hg : Good C H) : Good C H' := by
  cases h with
  | edgeDom => exact ⟨hg.1, fun e he => hg.2 e he.1⟩
  | nodeDom =>
    refine ⟨Set.sdiff_subset.trans hg.1, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact Set.sdiff_subset.trans (hg.2 e he)

theorem condensation_V_subset {H H' : Problem.Hypergraph α} (h : IsCondensationOf H' H) :
    H'.V ⊆ H.V := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (hs.V_subset).trans ih

theorem condensation_good {C : Set α} {H H' : Problem.Hypergraph α} (h : IsCondensationOf H' H)
    (hg : Good C H) : Good C H' := by
  induction h with
  | refl => exact hg
  | tail _ hs ih => exact hs.good ih

section Step

variable [DecidableEq β] (d : CompData α β)

/-- Monotonicity: fewer nodes allowed, and every hyperedge of `H` contains one of `H'`. -/
theorem hit_mono {H H' : Problem.Hypergraph β} (hV : H'.V ⊆ H.V)
    (hE : ∀ e ∈ H.E, ∃ e' ∈ H'.E, e' ⊆ e) {k : ℕ} (h : Hit H' k) : Hit H k := by
  obtain ⟨X, hXV, hX, hk⟩ := h
  refine ⟨X, hXV.trans hV, fun e he => ?_, hk⟩
  obtain ⟨e', he', hsub⟩ := hE e he
  obtain ⟨y, hy, hye⟩ := hX e' he'
  exact ⟨y, hy, hsub hye⟩

theorem comp_step (hd : d.Valid) {f : ℕ → Problem.Hypergraph α} (hgood : ∀ j < d.M, Good d.C (f j))
    {i : ℕ} (hi : i < d.M) {H' : Problem.Hypergraph α} (hs : CondenseStep (f i) H') (hB : d.B ⊆ H'.V)
    (k : ℕ) : Hit (d.comp f) k ↔ Hit (d.comp (Function.update f i H')) k := by
  set f' := Function.update f i H' with hf'
  have hfi : f' i = H' := by simp [hf']
  have hfj : ∀ j, j ≠ i → f' j = f j := fun j hj => by simp [hf', hj]
  -- the nodes of the new composite are nodes of the old one
  have hV : (d.comp f').V ⊆ (d.comp f).V := by
    rintro z (hz | ⟨j, hj, x, hx, rfl⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨j, hj, x, ?_, rfl⟩
      by_cases hji : j = i
      · subst hji; rw [hfi] at hx; exact hs.V_subset hx
      · rwa [hfj j hji] at hx
  cases hs with
  | edgeDom e e' he he' hne hsub =>
    constructor
    · refine hit_mono ?_ ?_
      · rintro z (hz | ⟨j, hj, x, hx, rfl⟩)
        · exact Or.inl hz
        · refine Or.inr ⟨j, hj, x, ?_, rfl⟩
          by_cases hji : j = i
          · subst hji; rw [hfi]; exact hx
          · rwa [hfj j hji]
      · rintro _ ⟨j, hj, x, hx, rfl⟩
        refine ⟨_, ⟨j, hj, x, ?_, rfl⟩, le_rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hfi] at hx; exact hx.1
        · rwa [hfj j hji] at hx
    · refine hit_mono hV ?_
      rintro _ ⟨j, hj, x, hx, rfl⟩
      by_cases hji : j = i
      · subst hji
        by_cases hxe : x = e'
        · subst hxe
          refine ⟨_, ⟨j, hj, e, ?_, rfl⟩, Set.image_mono hsub⟩
          rw [hfi]; exact ⟨he, hne⟩
        · exact ⟨_, ⟨j, hj, x, by rw [hfi]; exact ⟨hx, hxe⟩, rfl⟩, le_rfl⟩
      · exact ⟨_, ⟨j, hj, x, by rwa [hfj j hji], rfl⟩, le_rfl⟩
  | nodeDom v v' hv hv' hne hinc =>
    have hvB : v ∉ d.B := fun h => (hB h).2 rfl
    have hvC : v ∈ d.C := (hgood i hi).1 hv
    constructor
    · rintro ⟨X, hXV, hX, hk⟩
      classical
      let X' := if d.φ i v ∈ X then insert (d.φ i v') (X.erase (d.φ i v)) else X
      have hmem : ∀ y ∈ X, y ≠ d.φ i v → y ∈ X' := by
        intro y hy hyv
        simp only [X']
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyv, hy⟩)
        · exact hy
      have hmem' : d.φ i v ∈ X → d.φ i v' ∈ X' := by
        intro h; simp only [X', if_pos h]; exact Finset.mem_insert_self _ _
      refine ⟨X', ?_, ?_, ?_⟩
      · intro z hz
        have hz' : (z = d.φ i v' ∧ d.φ i v ∈ X) ∨ (z ∈ X ∧ z ≠ d.φ i v) := by
          simp only [X'] at hz
          split_ifs at hz with h
          · rcases Finset.mem_insert.1 hz with rfl | hz
            · exact Or.inl ⟨rfl, h⟩
            · exact Or.inr ⟨(Finset.mem_erase.1 hz).2, (Finset.mem_erase.1 hz).1⟩
          · exact Or.inr ⟨hz, fun e => h (e ▸ hz)⟩
        rcases hz' with ⟨rfl, -⟩ | ⟨hzX, hzv⟩
        · exact Or.inr ⟨i, hi, v', by rw [hfi]; exact ⟨hv', fun e => hne e.symm⟩, rfl⟩
        · rcases hXV hzX with hz | ⟨j, hj, x, hx, rfl⟩
          · exact Or.inl hz
          · refine Or.inr ⟨j, hj, x, ?_, rfl⟩
            by_cases hji : j = i
            · subst hji; rw [hfi]
              exact ⟨hx, fun e => hzv (by rw [show x = v from e])⟩
            · rwa [hfj j hji]
      · rintro _ ⟨j, hj, x, hx, rfl⟩
        by_cases hji : j = i
        · subst hji
          rw [hfi] at hx
          obtain ⟨x0, hx0, rfl⟩ := hx
          obtain ⟨y, hy, z, hz, rfl⟩ := hX _ ⟨j, hj, x0, hx0, rfl⟩
          by_cases hzv : z = v
          · subst hzv
            have := hinc ⟨hx0, hz⟩
            exact ⟨_, hmem' hy, v', ⟨this.2, fun e => hne e.symm⟩, rfl⟩
          · exact ⟨_, hmem _ hy (fun e => hzv (hd.inj j hj e)), z, ⟨hz, hzv⟩, rfl⟩
        · rw [hfj j hji] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := hX _ ⟨j, hj, x, hx, rfl⟩
          refine ⟨_, hmem _ hy ?_, z, hz, rfl⟩
          intro e
          exact hji (hd.sep i hi j hj v hvC hvB z ((hgood j hj).2 x hx hz) e.symm).symm
      · simp only [X']
        split_ifs with h
        · exact (Finset.card_insert_le _ _).trans
            (by rw [Finset.card_erase_of_mem h]; have := Finset.card_pos.2 ⟨_, h⟩; omega)
        · exact hk
    · refine hit_mono hV ?_
      rintro _ ⟨j, hj, x, hx, rfl⟩
      by_cases hji : j = i
      · subst hji
        exact ⟨_, ⟨j, hj, x \ {v}, by rw [hfi]; exact ⟨x, hx, rfl⟩, rfl⟩,
          Set.image_mono Set.sdiff_subset⟩
      · exact ⟨_, ⟨j, hj, x, by rwa [hfj j hji], rfl⟩, le_rfl⟩

/-- Changing the copies only at indices `≥ M` does not change the composite. -/
theorem comp_congr {f g : ℕ → Problem.Hypergraph α} (h : ∀ i < d.M, f i = g i) : d.comp f = d.comp g := by
  unfold CompData.comp
  congr 1
  · ext z
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (hz | ⟨i, hi, x, hx, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, hi, x, by rwa [← h i hi], rfl⟩
    · rintro (hz | ⟨i, hi, x, hx, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, hi, x, by rwa [h i hi], rfl⟩
  · ext e
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, x, hx, rfl⟩
      exact ⟨i, hi, x, by rwa [← h i hi], rfl⟩
    · rintro ⟨i, hi, x, hx, rfl⟩
      exact ⟨i, hi, x, by rwa [h i hi], rfl⟩

/-- A condensation step applied to all copies. -/
theorem comp_step_all (hd : d.Valid) {H H' : Problem.Hypergraph α} (hg : Good d.C H)
    (hs : CondenseStep H H') (hB : d.B ⊆ H'.V) (k : ℕ) :
    Hit (d.comp fun _ => H) k ↔ Hit (d.comp fun _ => H') k := by
  let g : ℕ → ℕ → Problem.Hypergraph α := fun j i => if i < j then H' else H
  have hg' : Good d.C H' := hs.good hg
  have key : ∀ j ≤ d.M, Hit (d.comp fun _ => H) k ↔ Hit (d.comp (g j)) k := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [comp_congr d (g := g 0) (fun i _ => by simp [g])]
    | succ j ih =>
      intro hj
      rw [ih (by omega)]
      have hgj : g (j + 1) = Function.update (g j) j H' := by
        funext i
        simp only [g, Function.update_apply]
        split_ifs <;> first | rfl | omega
      rw [hgj]
      refine comp_step d hd (fun i _ => ?_) (by omega) ?_ hB k
      · simp only [g]; split_ifs
        · exact hg'
        · exact hg
      · simpa [g] using hs
  rw [key d.M le_rfl, comp_congr d (g := fun _ => H') (fun i hi => by simp [g, hi])]

/-- A condensation applied to all copies. -/
theorem comp_condensation (hd : d.Valid) {H H' : Problem.Hypergraph α} (hg : Good d.C H)
    (hc : IsCondensationOf H' H) (hB : d.B ⊆ H'.V) (k : ℕ) :
    Hit (d.comp fun _ => H) k ↔ Hit (d.comp fun _ => H') k := by
  induction hc with
  | refl => exact Iff.rfl
  | tail hc hs ih =>
    rw [ih ((hB.trans hs.V_subset))]
    exact comp_step_all d hd (condensation_good hc hg) hs hB k

end Step

end Proof
