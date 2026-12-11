import Proof.Count

/-!
# The two directions of the reduction

* A perfect matching `M` gives a set of `1 + 3 |V| + 2 B` pairwise disjoint tuples: the
  isolated tuple, and in each copy, `EX, EY, EZ` for the triples of `M` and `EP` for the
  other valid triples.
* Conversely, in each copy, `3 · #(chosen tuples) ≤ 3 |V| + 2 B`, and equality (forced by a
  set of `1 + 3 |V| + 2 B` pairwise disjoint tuples) makes the triples whose `EX` is chosen a
  perfect matching.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open Classical

set_option linter.unusedSectionVars false

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem valid_role {v : Fin 3 → A} (h : Valid v) (k : TK) (hk : k ≠ .ep) :
    Role k.bidx (v k.bidx) := by
  obtain ⟨h0, h1, h2, -⟩ := h
  cases k
  · exact h0
  · exact h1
  · exact h2
  · exact absurd rfl hk

theorem vec3_eta (v : Fin 3 → A) : ![v 0, v 1, v 2] = v := fin3_ext rfl rfl rfl

/-! ### From a matching to a large set of pairwise disjoint tuples -/

section Yes

variable (Mrel : A → A → A → Prop) (hM : IsMatchingOn (TSXEl (A := A)) TSYEl TSZEl TSTrip Mrel)

include hM

/-- The triples of the matching. -/
noncomputable def mt : Finset (Fin 3 → A) := Finset.univ.filter fun v => Mrel (v 0) (v 1) (v 2)

omit hM in
theorem mem_mt {v : Fin 3 → A} : v ∈ mt Mrel ↔ Mrel (v 0) (v 1) (v 2) := by simp [mt]

theorem mt_valid {v : Fin 3 → A} (h : v ∈ mt Mrel) : Valid v := by
  obtain ⟨h1, h2, h3, h4⟩ := hM.1 _ _ _ ((mem_mt Mrel).mp h)
  exact ⟨h2, h3, h4, h1⟩

theorem mt_sub : mt Mrel ⊆ VS A := fun _ h => mem_VS.mpr (mt_valid Mrel hM h)

theorem mt_inj {v v' : Fin 3 → A} (h : v ∈ mt Mrel) (h' : v' ∈ mt Mrel) (c : Fin 3)
    (hc : v c = v' c) : v = v' := by
  obtain ⟨-, -, -, -, hux, huy, huz⟩ := hM
  rw [mem_mt] at h h'
  fin_cases c
  · simp only [Fin.zero_eta] at hc
    rw [hc] at h
    obtain ⟨h1, h2⟩ := hux _ _ _ _ _ h h'
    exact fin3_ext hc h1 h2
  · simp only [Fin.mk_one] at hc
    rw [hc] at h
    obtain ⟨h1, h2⟩ := huy _ _ _ _ _ h h'
    exact fin3_ext h1 hc h2
  · change v 2 = v' 2 at hc
    rw [hc] at h
    obtain ⟨h1, h2⟩ := huz _ _ _ _ _ h h'
    exact fin3_ext h1 h2 hc

theorem card_mt (c : Fin 3) : (mt Mrel).card = (RS A c).card := by
  have himg : (mt Mrel).image (fun v => v c) = RS A c := by
    ext a
    rw [Finset.mem_image, mem_RS]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h0, h1, h2, -⟩ := mt_valid Mrel hM hv
      fin_cases c
      · exact h0
      · exact h1
      · exact h2
    · intro ha
      obtain ⟨-, hx, hy, hz, -⟩ := hM
      fin_cases c
      · obtain ⟨y, z, h⟩ := hx a ha
        exact ⟨![a, y, z], (mem_mt Mrel).mpr h, rfl⟩
      · obtain ⟨x, z, h⟩ := hy a ha
        exact ⟨![x, a, z], (mem_mt Mrel).mpr h, rfl⟩
      · obtain ⟨x, y, h⟩ := hz a ha
        exact ⟨![x, y, a], (mem_mt Mrel).mpr h, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro v hv v' hv' h
  exact mt_inj Mrel hM hv hv' c h

theorem bB_eq : bB A = 3 * (mt Mrel).card := by
  rw [bB, ← card_mt Mrel hM 0, ← card_mt Mrel hM 1, ← card_mt Mrel hM 2]
  ring

/-- The gadget map. -/
noncomputable def gmap : (TK × Fin 3) × (Fin 3 → A) → interp.Map A :=
  fun p => pt (.g p.1.1 p.1.2) p.2

omit hM in
theorem gmap_injective : Function.Injective (gmap (A := A)) := by
  rintro ⟨⟨k, r⟩, v⟩ ⟨⟨k', r'⟩, v'⟩ h
  simp only [gmap, pt_eq_iff, Tg.g.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

omit hM in
/-- The chosen gadget tuples, for the matching. -/
noncomputable def S1 : Finset ((TK × Fin 3) × (Fin 3 → A)) :=
  (({.ex, .ey, .ez} : Finset TK) ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ mt Mrel

omit hM in
/-- The chosen pivot tuples, for the triples outside the matching. -/
noncomputable def S2 : Finset ((TK × Fin 3) × (Fin 3 → A)) :=
  (({.ep} : Finset TK) ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ (VS A \ mt Mrel)

omit hM in
/-- The large set of pairwise disjoint tuples. -/
noncomputable def indepSet : Finset (interp.Map A) :=
  insert (isoPt A) ((S1 Mrel ∪ S2 Mrel).image gmap)

theorem S_prop {p : (TK × Fin 3) × (Fin 3 → A)} (hp : p ∈ S1 Mrel ∪ S2 Mrel) :
    p.2 ∈ VS A ∧ (p.1.1 ≠ .ep → p.2 ∈ mt Mrel) ∧ (p.1.1 = .ep → p.2 ∉ mt Mrel) := by
  obtain ⟨⟨k, r⟩, v⟩ := p
  simp only [S1, S2, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true, Finset.mem_sdiff] at hp
  rcases hp with ⟨hk, hv⟩ | ⟨hk, hv, hv'⟩
  · refine ⟨mt_sub Mrel hM hv, fun _ => hv, fun he => ?_⟩
    rcases hk with rfl | rfl | rfl <;> cases he
  · subst hk
    exact ⟨hv, fun h => absurd rfl h, fun _ => hv'⟩

theorem card_indepSet :
    (indepSet Mrel).card = 3 * (VS A).card + 2 * bB A + 1 := by
  have hdisj : Disjoint (S1 Mrel) (S2 Mrel) := by
    rw [Finset.disjoint_left]
    rintro ⟨⟨k, r⟩, v⟩ h1 h2
    simp only [S1, S2, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨⟨hk | hk | hk, -⟩, -⟩ <;> rw [h2.1.1] at hk <;> exact absurd hk (by decide)
  have hnot : isoPt A ∉ (S1 Mrel ∪ S2 Mrel).image gmap := by
    simp [isoPt, gmap, pt_eq_iff]
  have hsub := mt_sub Mrel hM
  have hcs : (VS A \ mt Mrel).card + (mt Mrel).card = (VS A).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [indepSet, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ gmap_injective, Finset.card_union_of_disjoint hdisj,
    S1, S2, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, bB_eq Mrel hM]
  have h3 : ({.ex, .ey, .ez} : Finset TK).card = 3 := by decide
  have h1 : ({.ep} : Finset TK).card = 1 := rfl
  rw [h3, h1]
  omega

theorem indepSet_sub : indepSet Mrel ⊆ TT A := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact isoPt_mem_TT
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact mem_TT_pt.mpr (mem_VS.mp (S_prop Mrel hM hp).1)

theorem indepSet_indep :
    ∀ a ∈ indepSet Mrel, ∀ b ∈ indepSet Mrel, a ≠ b → ∀ i, valOf a i ≠ valOf b i := by
  have hcases : ∀ a ∈ indepSet Mrel, a = isoPt A ∨ ∃ k r v, a = pt (.g k r) v ∧
      (k ≠ .ep → v ∈ mt Mrel) ∧ (k = .ep → v ∉ mt Mrel) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inl rfl
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact Or.inr ⟨p.1.1, p.1.2, p.2, rfl, (S_prop Mrel hM hp).2⟩
  intro a ha b hb hab i h
  rcases hcases a ha with rfl | ⟨k, r, v, rfl, hk1, hk2⟩ <;>
    rcases hcases b hb with rfl | ⟨k', r', v', rfl, hk1', hk2'⟩
  · exact hab rfl
  · exact valOf_iso_g h
  · exact valOf_iso_g h.symm
  · obtain ⟨rfl, h'⟩ := valOf_g_eq h
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, hk, -, hv⟩ | ⟨hk, rfl, -, rfl⟩ | ⟨rfl, hk, -, rfl⟩
    · exact hab rfl
    · exact hab (by rw [mt_inj Mrel hM (hk1 hk) (hk1' hk) _ hv])
    · exact hk2' rfl (hk1 hk)
    · exact hk2 rfl (hk1' hk)

end Yes

/-! ### From a large set of pairwise disjoint tuples to a matching -/

section No

variable (I : Finset (interp.Map A)) (hIT : I ⊆ TT A)
  (hind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ i, valOf a i ≠ valOf b i)

/-- The triples whose gadget tuple of kind `k` in copy `r` is chosen. -/
noncomputable def SS (k : TK) (r : Fin 3) : Finset (Fin 3 → A) :=
  (VS A).filter fun v => pt (.g k r) v ∈ I

theorem mem_SS {k : TK} {r : Fin 3} {v : Fin 3 → A} :
    v ∈ SS I k r ↔ v ∈ VS A ∧ pt (.g k r) v ∈ I := by
  simp [SS]

include hind

theorem SS_inj {k : TK} (hk : k ≠ .ep) {r : Fin 3} {v v' : Fin 3 → A} (h : v ∈ SS I k r)
    (h' : v' ∈ SS I k r) (hc : v k.bidx = v' k.bidx) : v = v' := by
  by_contra hne
  rw [mem_SS] at h h'
  exact hind _ h.2 _ h'.2 (fun he => hne (pt_eq_iff.mp he).2) k.base (valOf_base hk hc)

theorem SS_disj {k : TK} (hk : k ≠ .ep) {r : Fin 3} {v : Fin 3 → A} (h : v ∈ SS I k r) :
    v ∉ SS I .ep r := by
  intro h'
  rw [mem_SS] at h h'
  refine hind _ h.2 _ h'.2 (fun he => hk ?_) k.piv (valOf_piv hk)
  have := (pt_eq_iff.mp he).1
  simpa using this

omit hind in
theorem SS_image_sub {k : TK} (hk : k ≠ .ep) (r : Fin 3) :
    (SS I k r).image (fun v => v k.bidx) ⊆ RS A k.bidx := by
  intro a ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  exact mem_RS.mpr (valid_role (mem_VS.mp ((mem_SS I).mp hv).1) k hk)

theorem card_SS_image {k : TK} (hk : k ≠ .ep) (r : Fin 3) :
    ((SS I k r).image (fun v => v k.bidx)).card = (SS I k r).card :=
  Finset.card_image_of_injOn fun _ hv _ hv' h => SS_inj I hind hk hv hv' h

theorem card_SS_le {k : TK} (hk : k ≠ .ep) (r : Fin 3) :
    (SS I k r).card ≤ (RS A k.bidx).card := by
  rw [← card_SS_image I hind hk r]
  exact Finset.card_le_card (SS_image_sub I hk r)

/-- The union of the chosen gadget tuples other than the pivots. -/
noncomputable def UU (r : Fin 3) : Finset (Fin 3 → A) := SS I .ex r ∪ SS I .ey r ∪ SS I .ez r

theorem card_UU (r : Fin 3) : (SS I .ep r).card + (UU I r).card ≤ (VS A).card := by
  have hdisj : Disjoint (SS I .ep r) (UU I r) := by
    rw [Finset.disjoint_right]
    intro v hv
    simp only [UU, Finset.mem_union] at hv
    rcases hv with (hv | hv) | hv
    · exact SS_disj I hind (by decide) hv
    · exact SS_disj I hind (by decide) hv
    · exact SS_disj I hind (by decide) hv
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)))

theorem copy_bound (r : Fin 3) :
    3 * ((SS I .ex r).card + (SS I .ey r).card + (SS I .ez r).card + (SS I .ep r).card) ≤
      3 * (VS A).card + 2 * bB A := by
  have h1 := card_UU I hind r
  have hx : (SS I .ex r).card ≤ (UU I r).card :=
    Finset.card_le_card (by intro v hv; simp [UU, hv])
  have hy : (SS I .ey r).card ≤ (UU I r).card :=
    Finset.card_le_card (by intro v hv; simp [UU, hv])
  have hz : (SS I .ez r).card ≤ (UU I r).card :=
    Finset.card_le_card (by intro v hv; simp [UU, hv])
  have hx' := card_SS_le I hind (k := .ex) (by decide) r
  have hy' := card_SS_le I hind (k := .ey) (by decide) r
  have hz' := card_SS_le I hind (k := .ez) (by decide) r
  simp only [TK.bidx] at hx' hy' hz'
  rw [bB]
  omega

theorem copy_tight (r : Fin 3)
    (h : 3 * (VS A).card + 2 * bB A ≤
      3 * ((SS I .ex r).card + (SS I .ey r).card + (SS I .ez r).card + (SS I .ep r).card)) :
    ∃ M : A → A → A → Prop, IsMatchingOn (TSXEl (A := A)) TSYEl TSZEl TSTrip M := by
  have h1 := card_UU I hind r
  have hxU : SS I .ex r ⊆ UU I r := by intro v hv; simp [UU, hv]
  have hyU : SS I .ey r ⊆ UU I r := by intro v hv; simp [UU, hv]
  have hzU : SS I .ez r ⊆ UU I r := by intro v hv; simp [UU, hv]
  have hx := Finset.card_le_card hxU
  have hy := Finset.card_le_card hyU
  have hz := Finset.card_le_card hzU
  have hx' := card_SS_le I hind (k := .ex) (by decide) r
  have hy' := card_SS_le I hind (k := .ey) (by decide) r
  have hz' := card_SS_le I hind (k := .ez) (by decide) r
  simp only [TK.bidx] at hx' hy' hz'
  rw [bB] at h
  have ex_eq : SS I .ex r = UU I r := Finset.eq_of_subset_of_card_le hxU (by omega)
  have ey_eq : SS I .ey r = UU I r := Finset.eq_of_subset_of_card_le hyU (by omega)
  have ez_eq : SS I .ez r = UU I r := Finset.eq_of_subset_of_card_le hzU (by omega)
  have imx : (SS I .ex r).image (fun v => v 0) = RS A 0 :=
    Finset.eq_of_subset_of_card_le (SS_image_sub I (k := .ex) (by decide) r)
      (by have e := card_SS_image I hind (k := .ex) (by decide) r
          simp only [TK.bidx] at e
          omega)
  have imy : (SS I .ey r).image (fun v => v 1) = RS A 1 :=
    Finset.eq_of_subset_of_card_le (SS_image_sub I (k := .ey) (by decide) r)
      (by have e := card_SS_image I hind (k := .ey) (by decide) r
          simp only [TK.bidx] at e
          omega)
  have imz : (SS I .ez r).image (fun v => v 2) = RS A 2 :=
    Finset.eq_of_subset_of_card_le (SS_image_sub I (k := .ez) (by decide) r)
      (by have e := card_SS_image I hind (k := .ez) (by decide) r
          simp only [TK.bidx] at e
          omega)
  rw [ey_eq, ← ex_eq] at imy
  rw [ez_eq, ← ex_eq] at imz
  have injy := fun {v v'} (hv : v ∈ SS I .ex r) (hv' : v' ∈ SS I .ex r) =>
    SS_inj I hind (k := .ey) (by decide) (v := v) (v' := v') (ey_eq.trans ex_eq.symm ▸ hv)
      (ey_eq.trans ex_eq.symm ▸ hv')
  have injz := fun {v v'} (hv : v ∈ SS I .ex r) (hv' : v' ∈ SS I .ex r) =>
    SS_inj I hind (k := .ez) (by decide) (v := v) (v' := v') (ez_eq.trans ex_eq.symm ▸ hv)
      (ez_eq.trans ex_eq.symm ▸ hv')
  have injx := fun {v v'} (hv : v ∈ SS I .ex r) (hv' : v' ∈ SS I .ex r) =>
    SS_inj I hind (k := .ex) (by decide) (v := v) (v' := v') hv hv'
  simp only [TK.bidx] at injx injy injz
  refine ⟨fun x y z => ![x, y, z] ∈ SS I .ex r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hm
    obtain ⟨h0, h1, h2, h3⟩ := mem_VS.mp ((mem_SS I).mp hm).1
    exact ⟨h3, h0, h1, h2⟩
  · intro x hx
    have hm : x ∈ RS A 0 := mem_RS.mpr hx
    rw [← imx] at hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨v 1, v 2, by simp only [vec3_eta]; exact hv⟩
  · intro y hy
    have hm : y ∈ RS A 1 := mem_RS.mpr hy
    rw [← imy] at hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨v 0, v 2, by simp only [vec3_eta]; exact hv⟩
  · intro z hz
    have hm : z ∈ RS A 2 := mem_RS.mpr hz
    rw [← imz] at hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨v 0, v 1, by simp only [vec3_eta]; exact hv⟩
  · intro x y z y' z' hm hm'
    have := injx hm hm' rfl
    exact ⟨congrFun this 1, congrFun this 2⟩
  · intro x y z x' z' hm hm'
    have := injy hm hm' rfl
    exact ⟨congrFun this 0, congrFun this 2⟩
  · intro x y z x' y' hm hm'
    have := injz hm hm' rfl
    exact ⟨congrFun this 0, congrFun this 1⟩

include hIT in
theorem card_le_SS :
    I.card ≤ 1 + ∑ r : Fin 3,
      ((SS I .ex r).card + (SS I .ey r).card + (SS I .ez r).card + (SS I .ep r).card) := by
  have hsub : I ⊆ insert (isoPt A)
      ((Finset.univ : Finset (TK × Fin 3)).biUnion fun p => (SS I p.1 p.2).image (pt (.g p.1 p.2))) := by
    intro x hx
    rcases isTup_cases (mem_TT.mp (hIT hx)) with ⟨k, r, v, rfl, hv⟩ | ⟨v, rfl, hv⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(k, r), Finset.mem_univ _, ?_⟩)
      exact Finset.mem_image.mpr ⟨v, (mem_SS I).mpr ⟨mem_VS.mpr hv, hx⟩, rfl⟩
    · have : v = fun _ => a0 A := funext fun j => isBot_iff.mp (hv j)
      subst this
      exact Finset.mem_insert_self _ _
  have hb : ((Finset.univ : Finset (TK × Fin 3)).biUnion
      fun p => (SS I p.1 p.2).image (pt (A := A) (.g p.1 p.2))).card ≤
      ∑ r : Fin 3,
        ((SS I .ex r).card + (SS I .ey r).card + (SS I .ez r).card + (SS I .ep r).card) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun p _ => Finset.card_image_le).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type, sum_TK]
    simp only [Fin.sum_univ_three]
    ring
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le (isoPt A) ((Finset.univ : Finset (TK × Fin 3)).biUnion
      fun p => (SS I p.1 p.2).image (pt (A := A) (.g p.1 p.2)))
  omega

include hIT in
theorem no_dir (hcard : 3 * (VS A).card + 2 * bB A + 1 ≤ I.card) :
    ∃ M : A → A → A → Prop, IsMatchingOn (TSXEl (A := A)) TSYEl TSZEl TSTrip M := by
  have h := card_le_SS I hIT hind
  rw [Fin.sum_univ_three] at h
  have h1 := copy_bound I hind 1
  have h2 := copy_bound I hind 2
  exact copy_tight I hind 0 (by omega)

end No

end Proof
