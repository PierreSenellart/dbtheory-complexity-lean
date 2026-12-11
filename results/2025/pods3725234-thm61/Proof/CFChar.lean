import Proof.Classify

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The yes-instances, characterized by farthest points

For a structure with `(k+1)/2` points of each of `S⁺`, `S⁻` (`k` odd), `CFHolds k A` holds iff
the vectors of the points of `S⁺ ∪ S⁻` are pairwise distinct, `ℓ > 0`, and for some `ȳ` in
the ball, some point `a_x` (for `x̄`) and some point `a_y` (for `ȳ`) on opposite sides are
farthest from `x̄`, resp. `ȳ`, among the points of the other side — strictly so when they
lie in `S⁺` (`cfHolds_iff_char`).
-/

namespace CF

open Spec

variable {A : Type} [Spec.cfLang.Structure A] [Finite A]

/-- The side condition of a farthest point: `b` lies on the side opposite to `a`. -/
def Opp (a b : A) : Prop := (CFPos a ∧ CFNeg b) ∨ (CFNeg a ∧ CFPos b)

open Classical in
/-- `a` is a farthest point from `w` among those of the opposite side (strictly if `a` is in
`S⁺`). -/
def Far (w : Coords A → ℝ) (a : A) : Prop :=
  ∀ b, Opp a b → (if CFPos a then dist1 w (vecOf b) < dist1 w (vecOf a)
    else dist1 w (vecOf b) ≤ dist1 w (vecOf a))

/-- The characterization. -/
def Char (k : ℕ) (A : Type) [Spec.cfLang.Structure A] : Prop :=
  (∀ u v : A, (CFPos u ∨ CFNeg u) → (CFPos v ∨ CFNeg v) → u ≠ v → vecOf u ≠ vecOf v) ∧
  0 < ellVal A ∧
  ∃ x : A, CFQuery x ∧ ∃ ax ay : A, (CFPos ax ∨ CFNeg ax) ∧ (CFPos ay ∨ CFNeg ay) ∧
    (CFPos ax ↔ CFNeg ay) ∧ ∃ y : Coords A → ℝ, dist1 (vecOf x) y ≤ (ellVal A : ℝ) ∧
      Far (vecOf x) ax ∧ Far y ay

/-- The sorts are exclusive (as in well-formed structures). -/
structure Sorts (A : Type) [Spec.cfLang.Structure A] : Prop where
  pn : ∀ a : A, CFPos a → ¬ CFNeg a

theorem posSet_finite : (posSet A).Finite := by
  have : posSet A = (fun p => vecOf p) '' {p | CFPos p} := by
    ext v; simp [posSet]
  rw [this]; exact (Set.toFinite _).image _

theorem negSet_finite : (negSet A).Finite := by
  have : negSet A = (fun p => vecOf p) '' {p | CFNeg p} := by
    ext v; simp [negSet]
  rw [this]; exact (Set.toFinite _).image _

theorem posSet_ncard (hinj : ∀ a b : A, CFPos a → CFPos b → vecOf a = vecOf b → a = b) :
    (posSet A).ncard = Nat.card {a : A // CFPos a} := by
  have hrange : posSet A = Set.range (fun o : {o : A // CFPos o} => vecOf o.1) := by
    ext v
    exact ⟨fun ⟨o, ho, hv⟩ => ⟨⟨o, ho⟩, hv⟩, fun ⟨o, hv⟩ => ⟨o.1, o.2, hv⟩⟩
  rw [hrange, Set.ncard_range_of_injective]
  exact fun o o' h => Subtype.ext (hinj _ _ o.2 o'.2 h)

theorem negSet_ncard (hinj : ∀ a b : A, CFNeg a → CFNeg b → vecOf a = vecOf b → a = b) :
    (negSet A).ncard = Nat.card {a : A // CFNeg a} := by
  have hrange : negSet A = Set.range (fun o : {o : A // CFNeg o} => vecOf o.1) := by
    ext v
    exact ⟨fun ⟨o, ho, hv⟩ => ⟨⟨o, ho⟩, hv⟩, fun ⟨o, hv⟩ => ⟨o.1, o.2, hv⟩⟩
  rw [hrange, Set.ncard_range_of_injective]
  exact fun o o' h => Subtype.ext (hinj _ _ o.2 o'.2 h)

variable {k : ℕ}

/-- The classifier in terms of points. -/
theorem knn_iff_pt (hk : k + 1 = 2 * ((k + 1) / 2)) (hS : Sorts A)
    (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2) (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2)
    (hd : ∀ u v : A, (CFPos u ∨ CFNeg u) → (CFPos v ∨ CFNeg v) → u ≠ v → vecOf u ≠ vecOf v)
    (w : Coords A → ℝ) :
    knnPos k (posSet A) (negSet A) w ↔
      ∃ z, CFNeg z ∧ ∀ u, CFPos u → dist1 w (vecOf u) ≤ dist1 w (vecOf z) := by
  have hip : ∀ a b : A, CFPos a → CFPos b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
    by_contra fun hne => hd a b (Or.inl ha) (Or.inl hb) hne h
  have hin : ∀ a b : A, CFNeg a → CFNeg b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
    by_contra fun hne => hd a b (Or.inr ha) (Or.inr hb) hne h
  have hdisj : Disjoint (posSet A) (negSet A) := by
    rw [Set.disjoint_left]
    rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hd a b (Or.inl ha) (Or.inr hb) (fun h => hS.pn a ha (h ▸ hb)) hab.symm
  rw [knnPos_iff_of_disjoint hk posSet_finite negSet_finite ((posSet_ncard hip).trans hp)
    ((negSet_ncard hin).trans hn) hdisj]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, fun u hu => h _ ⟨u, hu, rfl⟩⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, ⟨z, hz, rfl⟩, fun _ ⟨u, hu, hv⟩ => hv ▸ h u hu⟩

theorem not_knn_iff_pt (hk : k + 1 = 2 * ((k + 1) / 2)) (hS : Sorts A)
    (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2) (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2)
    (hd : ∀ u v : A, (CFPos u ∨ CFNeg u) → (CFPos v ∨ CFNeg v) → u ≠ v → vecOf u ≠ vecOf v)
    (w : Coords A → ℝ) :
    ¬ knnPos k (posSet A) (negSet A) w ↔
      ∃ u, CFPos u ∧ ∀ z, CFNeg z → dist1 w (vecOf z) < dist1 w (vecOf u) := by
  have hip : ∀ a b : A, CFPos a → CFPos b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
    by_contra fun hne => hd a b (Or.inl ha) (Or.inl hb) hne h
  have hin : ∀ a b : A, CFNeg a → CFNeg b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
    by_contra fun hne => hd a b (Or.inr ha) (Or.inr hb) hne h
  have hdisj : Disjoint (posSet A) (negSet A) := by
    rw [Set.disjoint_left]
    rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hd a b (Or.inl ha) (Or.inr hb) (fun h => hS.pn a ha (h ▸ hb)) hab.symm
  rw [not_knnPos_iff_of_disjoint hk posSet_finite negSet_finite ((posSet_ncard hip).trans hp)
    ((negSet_ncard hin).trans hn) hdisj]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    exact ⟨u, hu, fun z hz => h _ ⟨z, hz, rfl⟩⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨_, ⟨u, hu, rfl⟩, fun _ ⟨z, hz, hv⟩ => hv ▸ h z hz⟩

/-- **The characterization of the yes-instances.** -/
theorem cfHolds_iff_char (hk : k + 1 = 2 * ((k + 1) / 2)) (hS : Sorts A)
    (hp : Nat.card {a : A // CFPos a} = (k + 1) / 2)
    (hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2) :
    CFHolds k A ↔ Char k A := by
  constructor
  · rintro ⟨-, -, hip, hin, hk', hell, x, hx, y, hy, hcf⟩
    -- the vectors are pairwise distinct: otherwise the classifier is constant
    have hd : ∀ u v : A, (CFPos u ∨ CFNeg u) → (CFPos v ∨ CFNeg v) → u ≠ v → vecOf u ≠ vecOf v := by
      intro u v hu hv hne heq
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hne (hip u v hu hv heq)
      · have hov : (posSet A ∩ negSet A).Nonempty := ⟨vecOf u, ⟨u, hu, rfl⟩, ⟨v, hv, heq.symm⟩⟩
        have hc := knnPos_of_overlap hk posSet_finite negSet_finite ((posSet_ncard hip).trans hp)
          ((negSet_ncard hin).trans hn) hov hk'
        exact hcf (iff_of_true (hc _) (hc _))
      · have hov : (posSet A ∩ negSet A).Nonempty := ⟨vecOf u, ⟨v, hv, heq.symm⟩, ⟨u, hu, rfl⟩⟩
        have hc := knnPos_of_overlap hk posSet_finite negSet_finite ((posSet_ncard hip).trans hp)
          ((negSet_ncard hin).trans hn) hov hk'
        exact hcf (iff_of_true (hc _) (hc _))
      · exact hne (hin u v hu hv heq)
    refine ⟨hd, hell, x, hx, ?_⟩
    by_cases hfx : knnPos k (posSet A) (negSet A) (vecOf x)
    · have hfy : ¬ knnPos k (posSet A) (negSet A) y := fun h => hcf (iff_of_true hfx h)
      obtain ⟨ax, hax, hax'⟩ := (knn_iff_pt hk hS hp hn hd _).mp hfx
      obtain ⟨ay, hay, hay'⟩ := (not_knn_iff_pt hk hS hp hn hd _).mp hfy
      refine ⟨ax, ay, Or.inr hax, Or.inl hay, ⟨fun h => absurd hax (hS.pn ax h),
        fun h => absurd h (hS.pn ay hay)⟩, y, hy, ?_, ?_⟩
      · intro b hb
        rw [if_neg (fun h => hS.pn ax h hax)]
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd hax (hS.pn ax h1)
        · exact hax' b h2
      · intro b hb
        rw [if_pos hay]
        rcases hb with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hay' b h2
        · exact absurd h1 (hS.pn ay hay)
    · have hfy : knnPos k (posSet A) (negSet A) y := by
        by_contra h
        exact hcf (iff_of_false hfx h)
      obtain ⟨ax, hax, hax'⟩ := (not_knn_iff_pt hk hS hp hn hd _).mp hfx
      obtain ⟨ay, hay, hay'⟩ := (knn_iff_pt hk hS hp hn hd _).mp hfy
      refine ⟨ax, ay, Or.inl hax, Or.inr hay, ⟨fun _ => hay, fun _ => hax⟩, y, hy, ?_, ?_⟩
      · intro b hb
        rw [if_pos hax]
        rcases hb with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hax' b h2
        · exact absurd h1 (hS.pn ax hax)
      · intro b hb
        rw [if_neg (fun h => hS.pn ay h hay)]
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd hay (hS.pn ay h1)
        · exact hay' b h2
  · rintro ⟨hd, hell, x, hx, ax, ay, hax, hay, hside, y, hy, hfx, hfy⟩
    have hip : ∀ a b : A, CFPos a → CFPos b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
      by_contra fun hne => hd a b (Or.inl ha) (Or.inl hb) hne h
    have hin : ∀ a b : A, CFNeg a → CFNeg b → vecOf a = vecOf b → a = b := fun a b ha hb h =>
      by_contra fun hne => hd a b (Or.inr ha) (Or.inr hb) hne h
    have hdisj : Disjoint (posSet A) (negSet A) := by
      rw [Set.disjoint_left]
      rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hd a b (Or.inl ha) (Or.inr hb) (fun h => hS.pn a ha (h ▸ hb)) hab.symm
    refine ⟨hp, hn, hip, hin, ?_, hell, x, hx, y, hy, ?_⟩
    · rw [Set.ncard_union_eq hdisj posSet_finite negSet_finite, posSet_ncard hip,
        negSet_ncard hin, hp, hn]
      omega
    · rcases hax with hax | hax
      · -- `x` is classified `0`, `y` is classified `1`
        have hay' : CFNeg ay := hside.mp hax
        have h1 : ¬ knnPos k (posSet A) (negSet A) (vecOf x) := by
          rw [not_knn_iff_pt hk hS hp hn hd]
          refine ⟨ax, hax, fun z hz => ?_⟩
          have := hfx z (Or.inl ⟨hax, hz⟩)
          rwa [if_pos hax] at this
        have h2 : knnPos k (posSet A) (negSet A) y := by
          rw [knn_iff_pt hk hS hp hn hd]
          refine ⟨ay, hay', fun u hu => ?_⟩
          have := hfy u (Or.inr ⟨hay', hu⟩)
          rwa [if_neg (fun h => hS.pn ay h hay')] at this
        exact fun h => h1 (h.mpr h2)
      · have hay' : CFPos ay := by
          rcases hay with h | h
          · exact h
          · exact absurd (hside.mpr h) (fun h' => hS.pn ax h' hax)
        have h1 : knnPos k (posSet A) (negSet A) (vecOf x) := by
          rw [knn_iff_pt hk hS hp hn hd]
          refine ⟨ax, hax, fun u hu => ?_⟩
          have := hfx u (Or.inr ⟨hax, hu⟩)
          rwa [if_neg (fun h => hS.pn ax h hax)] at this
        have h2 : ¬ knnPos k (posSet A) (negSet A) y := by
          rw [not_knn_iff_pt hk hS hp hn hd]
          refine ⟨ay, hay', fun z hz => ?_⟩
          have := hfy z (Or.inl ⟨hay', hz⟩)
          rwa [if_pos hay'] at this
        exact fun h => h2 (h.mp h1)

end CF
