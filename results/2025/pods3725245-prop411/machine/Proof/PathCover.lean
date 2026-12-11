import Proof.Composite

/-!
# Hitting sets of a composite of odd paths (Proposition 4.2)

When every copy is an odd path `W 0, …, W (2m - 1)` from `F_in` to `F_out`, glued along the
images of `F_in` and `F_out`, the composite is an odd subdivision of the graph whose edges are
the pairs `(u i, v i)`: it has a hitting set of size `k + M (m - 1)` iff the graph has a vertex
cover of size `k`.
-/

namespace Proof

open Problem (CondenseStep IsCondensationOf)

/-- Counting lemma: a set hitting all edges `{j, j + 1}` of the path `0, …, 2m - 1` has at least
`m - 1` internal nodes, and at least `m` if it avoids both endpoints. -/
theorem path_count (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hedge : ∀ j, j + 1 < 2 * m → P j ∨ P (j + 1)) :
    m - 1 ≤ ((Finset.Ioo 0 (2 * m - 1)).filter P).card ∧
      (¬ P 0 → ¬ P (2 * m - 1) → m ≤ ((Finset.Ioo 0 (2 * m - 1)).filter P).card) := by
  constructor
  · have := Finset.card_le_card_of_injOn (s := Finset.range (m - 1))
      (t := (Finset.Ioo 0 (2 * m - 1)).filter P)
      (fun t => if P (2 * t + 1) then 2 * t + 1 else 2 * t + 2) ?_ ?_
    · simpa using this
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_Ioo, Set.mem_setOf_eq]
      split_ifs with h
      · exact ⟨⟨by omega, by omega⟩, h⟩
      · exact ⟨⟨by omega, by omega⟩, (hedge (2 * t + 1) (by omega)).resolve_left h⟩
    · intro t _ t' _ h
      simp only at h
      split_ifs at h <;> omega
  · intro h0 hlast
    have := Finset.card_le_card_of_injOn (s := Finset.range m)
      (t := (Finset.Ioo 0 (2 * m - 1)).filter P)
      (fun t => if P (2 * t) then 2 * t else 2 * t + 1) ?_ ?_
    · simpa using this
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_Ioo, Set.mem_setOf_eq]
      split_ifs with h
      · have : 2 * t ≠ 0 := fun e => h0 (e ▸ h)
        exact ⟨⟨by omega, by omega⟩, h⟩
      · have h' := (hedge (2 * t) (by omega)).resolve_left h
        have : 2 * t + 1 ≠ 2 * m - 1 := fun e => hlast (e ▸ h')
        exact ⟨⟨by omega, by omega⟩, h'⟩
    · intro t _ t' _ h
      simp only at h
      split_ifs at h <;> omega

variable {α β : Type} [DecidableEq β]

theorem path_cover (d : Proof.CompData α β) (hd : d.Valid) (P : Problem.Hypergraph α)
    (hP : Good d.C P) (m : ℕ) (hm : 1 ≤ m) (W : ℕ → α)
    (hWinj : ∀ j < 2 * m, ∀ j' < 2 * m, W j = W j' → j = j')
    (hPE : P.E = {e | ∃ j, j + 1 < 2 * m ∧ e = {W j, W (j + 1)}})
    (hPV : ∀ j < 2 * m, W j ∈ P.V)
    (hint : ∀ j, 0 < j → j + 1 < 2 * m → W j ∉ d.B)
    (vf : ℕ → β) (hvf : Function.Injective vf) (U : Finset ℕ) (hVF : d.VF = vf '' U)
    (u v : ℕ → ℕ) (hu : ∀ i < d.M, d.φ i (W 0) = vf (u i))
    (hv : ∀ i < d.M, d.φ i (W (2 * m - 1)) = vf (v i))
    (huU : ∀ i < d.M, u i ∈ U) (hvU : ∀ i < d.M, v i ∈ U) (k : ℕ) :
    Hit (d.comp fun _ => P) (k + d.M * (m - 1)) ↔
      ∃ S : Finset ℕ, S ⊆ U ∧ (∀ i < d.M, u i ∈ S ∨ v i ∈ S) ∧ S.card ≤ k := by
  have hWC : ∀ j < 2 * m, W j ∈ d.C := fun j hj => hP.1 (hPV j hj)
  constructor
  · rintro ⟨X, hXV, hX, hk⟩
    classical
    -- hitting the edges of each copy
    have hedge : ∀ i < d.M, ∀ j, j + 1 < 2 * m →
        d.φ i (W j) ∈ X ∨ d.φ i (W (j + 1)) ∈ X := by
      intro i hi j hj
      obtain ⟨y, hy, z, hz, rfl⟩ := hX _ ⟨i, hi, {W j, W (j + 1)}, by rw [hPE]; exact ⟨j, hj, rfl⟩,
        rfl⟩
      rcases hz with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    let S1 := U.filter (fun s => vf s ∈ X)
    let bad := (Finset.range d.M).filter
      (fun i => d.φ i (W 0) ∉ X ∧ d.φ i (W (2 * m - 1)) ∉ X)
    let J : ℕ → Finset ℕ := fun i => (Finset.Ioo 0 (2 * m - 1)).filter (fun j => d.φ i (W j) ∈ X)
    let T : ℕ → Finset β := fun i => (J i).image (fun j => d.φ i (W j))
    refine ⟨S1 ∪ bad.image u, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact (Finset.mem_filter.1 hs).1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        exact huU i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    · intro i hi
      by_cases h0 : d.φ i (W 0) ∈ X
      · left; rw [hu i hi] at h0
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huU i hi, h0⟩)
      · by_cases h1 : d.φ i (W (2 * m - 1)) ∈ X
        · right; rw [hv i hi] at h1
          exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvU i hi, h1⟩)
        · left
          exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h0, h1⟩, rfl⟩)
    · -- counting
      have hJ : ∀ i ∈ Finset.range d.M, m - 1 + (if i ∈ bad then 1 else 0) ≤ (J i).card := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        obtain ⟨c1, c2⟩ := path_count m (fun j => d.φ i (W j) ∈ X) (hedge i hi')
        change _ ≤ ((Finset.Ioo 0 (2 * m - 1)).filter (fun j => d.φ i (W j) ∈ X)).card
        split_ifs with hb
        · have hb' := (Finset.mem_filter.1 hb).2
          have := c2 hb'.1 hb'.2
          omega
        · rw [add_zero]; exact c1
      have hT : ∀ i ∈ Finset.range d.M, (T i).card = (J i).card := by
        intro i hi
        apply Finset.card_image_of_injOn
        intro j hj j' hj' h
        simp only [J, Finset.coe_filter, Finset.mem_Ioo, Set.mem_setOf_eq] at hj hj'
        exact hWinj j (by omega) j' (by omega) (hd.inj i (Finset.mem_range.1 hi) h)
      have hdisj : (↑(Finset.range d.M) : Set ℕ).PairwiseDisjoint T := by
        intro i hi i' hi' hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hy'
        simp only [J, Finset.mem_filter, Finset.mem_Ioo] at hj hj'
        exact hne (hd.sep i (by simpa using hi) i' (by simpa using hi') (W j) (hWC j (by omega))
          (hint j hj.1.1 (by omega)) (W j') (hWC j' (by omega)) e.symm)
      have hdisj2 : Disjoint (S1.image vf) ((Finset.range d.M).biUnion T) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.1 hy'
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hyi
        simp only [J, Finset.mem_filter, Finset.mem_Ioo] at hj
        have hi' := Finset.mem_range.1 hi
        refine hd.vf i hi' (W j) (hWC j (by omega)) (hint j hj.1.1 (by omega)) ?_
        rw [e, hVF]
        exact ⟨s, (Finset.mem_filter.1 hs).1, rfl⟩
      have hsub : S1.image vf ∪ (Finset.range d.M).biUnion T ⊆ X := by
        intro y hy
        rcases Finset.mem_union.1 hy with hy | hy
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
          exact (Finset.mem_filter.1 hs).2
        · obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.1 hy
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hyi
          exact (Finset.mem_filter.1 hj).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_biUnion hdisj,
        Finset.card_image_of_injective _ hvf] at hcard
      have hsum : ∑ i ∈ Finset.range d.M, (m - 1 + (if i ∈ bad then 1 else 0)) ≤
          ∑ i ∈ Finset.range d.M, (T i).card :=
        Finset.sum_le_sum fun i hi => (hJ i hi).trans (hT i hi).ge
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_boole] at hsum
      have hbad : (Finset.filter (fun i => i ∈ bad) (Finset.range d.M)).card = bad.card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, bad]
        tauto
      rw [hbad] at hsum
      have h1 := Finset.card_union_le S1 (bad.image u)
      have h2 : (bad.image u).card ≤ bad.card := Finset.card_image_le
      push_cast at hsum
      nlinarith
  · rintro ⟨S, hSU, hS, hk⟩
    classical
    let pick : ℕ → ℕ → ℕ := fun i t => if u i ∈ S then 2 * t + 2 else 2 * t + 1
    let Y : ℕ → Finset β := fun i => (Finset.range (m - 1)).image (fun t => d.φ i (W (pick i t)))
    refine ⟨S.image vf ∪ (Finset.range d.M).biUnion Y, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        exact Or.inl (by rw [hVF]; exact ⟨s, hSU hs, rfl⟩)
      · obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.1 hy
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hyi
        have ht' := Finset.mem_range.1 ht
        refine Or.inr ⟨i, Finset.mem_range.1 hi, W (pick i t), hPV _ ?_, rfl⟩
        simp only [pick]; split_ifs <;> omega
    · rintro _ ⟨i, hi, x, hx, rfl⟩
      rw [hPE] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hY : ∀ t < m - 1, d.φ i (W (pick i t)) ∈ S.image vf ∪ (Finset.range d.M).biUnion Y :=
        fun t ht => Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_range.2 hi, Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩⟩)
      by_cases huS : u i ∈ S
      · have hp : ∀ t, pick i t = 2 * t + 2 := fun t => by simp [pick, huS]
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨u i, huS, rfl⟩), W 0,
            Or.inl rfl, hu i hi⟩
        · rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨_, hY (t - 1) (by omega), W j, Or.inl rfl, ?_⟩
            rw [hp]; congr 2 <;> omega
          · refine ⟨_, hY t (by omega), W (j + 1), Or.inr rfl, ?_⟩
            rw [hp]; congr 2 <;> omega
      · have hvS : v i ∈ S := (hS i hi).resolve_left huS
        have hp : ∀ t, pick i t = 2 * t + 1 := fun t => by simp [pick, huS]
        by_cases hjl : j + 1 = 2 * m - 1
        · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨v i, hvS, rfl⟩), W (j + 1),
            Or.inr rfl, ?_⟩
          rw [hjl, hv i hi]
        · rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨_, hY t (by omega), W (j + 1), Or.inr rfl, ?_⟩
            rw [hp]; congr 2 <;> omega
          · refine ⟨_, hY t (by omega), W j, Or.inl rfl, ?_⟩
            rw [hp]; congr 2 <;> omega
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 : (S.image vf).card ≤ S.card := Finset.card_image_le
      have h2 : ((Finset.range d.M).biUnion Y).card ≤ d.M * (m - 1) := by
        refine (Finset.card_biUnion_le).trans ?_
        have : ∀ i ∈ Finset.range d.M, (Y i).card ≤ m - 1 := fun i _ =>
          Finset.card_image_le.trans (by simp)
        refine (Finset.sum_le_sum this).trans ?_
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl]
      omega

end Proof
