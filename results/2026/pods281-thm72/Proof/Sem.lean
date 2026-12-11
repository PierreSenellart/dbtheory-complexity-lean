import Proof.Decode

/-! # The instance: answers are closed walks from the least vertex -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem Tok Cell Dig Pin

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

theorem val_ne_zero (a : A) : val a ≠ 0 := (val_pos a).ne'

theorem mem_dbI (f : Fact) : f ∈ dbI R ↔
    (∃ u v, R u v ∧ f = ⟨0, [val u, val v]⟩) ∨ f = ⟨1, [val (bot A)]⟩ ∨
      ∃ v : A, f = ⟨2, [val v]⟩ := by
  classical
  simp only [dbI, List.mem_append, List.mem_flatMap, List.mem_singleton, List.mem_map]
  constructor
  · rintro ((⟨u, -, v, -, h⟩ | h) | ⟨v, -, rfl⟩)
    · split_ifs at h with hr
      · exact Or.inl ⟨u, v, hr, List.mem_singleton.mp h⟩
      · simp at h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨v, rfl⟩)
  · rintro (⟨u, v, hr, rfl⟩ | h | ⟨v, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, mem_As u, v, mem_As v, by simp [hr]⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨v, mem_As v, rfl⟩

theorem mem_bodyI (a : Atom) : a ∈ bodyI A ↔
    a = ⟨1, [val (bot A)]⟩ ∨ (∃ v : A, a = ⟨0, [val v, valS v]⟩) ∨ a = ⟨1, [0]⟩ ∨
      ∃ v : A, a = ⟨2, [val v]⟩ := by
  simp only [bodyI, List.mem_append, List.mem_singleton, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (((h | ⟨v, -, rfl⟩) | h) | ⟨v, -, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
  · rintro (h | ⟨v, rfl⟩ | h | ⟨v, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨v, mem_As v, rfl⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨v, mem_As v, rfl⟩

theorem S_mem (x : ℕ) : (⟨1, [x]⟩ : Fact) ∈ dbI R ↔ x = val (bot A) := by
  rw [mem_dbI]
  simp

theorem V_mem (x : ℕ) : (⟨2, [x]⟩ : Fact) ∈ dbI R ↔ ∃ v : A, x = val v := by
  rw [mem_dbI]
  simp

theorem E_mem (x y : ℕ) : (⟨0, [x, y]⟩ : Fact) ∈ dbI R ↔
    ∃ u v : A, R u v ∧ x = val u ∧ y = val v := by
  rw [mem_dbI]
  simp

theorem isHom_iff (h : ℕ → ℕ) : IsHom (queryI A) (dbI R) h ↔
    h (val (bot A)) = val (bot A) ∧ h 0 = val (bot A) ∧ (∀ v : A, ∃ a : A, h (val v) = val a) ∧
      ∀ v : A, ∃ a b : A, R a b ∧ h (val v) = val a ∧ h (valS v) = val b := by
  unfold IsHom
  simp only [queryI]
  constructor
  · intro H
    refine ⟨?_, ?_, fun v => ?_, fun v => ?_⟩
    · simpa [S_mem] using H _ ((mem_bodyI _).mpr (Or.inl rfl))
    · simpa [S_mem] using H _ ((mem_bodyI _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    · have := H _ ((mem_bodyI _).mpr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))))
      simpa [V_mem] using this
    · have := H _ ((mem_bodyI _).mpr (Or.inr (Or.inl ⟨v, rfl⟩)))
      simpa [E_mem] using this
  · rintro ⟨h1, h2, h3, h4⟩ a ha
    rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
    · simpa [S_mem] using h1
    · simpa [E_mem] using h4 v
    · simpa [S_mem] using h2
    · simpa [V_mem] using h3 v

/-- A closed walk from the least vertex, indexed by the elements in increasing order. -/
def Good (g : A → A) : Prop :=
  g (bot A) = bot A ∧ (∀ v w, IsSucc v w → R (g v) (g w)) ∧
    ∀ v, (∀ w, ¬IsSucc v w) → R (g v) (bot A)

open Classical in
/-- The homomorphism of a walk. -/
noncomputable def hOf (g : A → A) (k : ℕ) : ℕ :=
  if hk : ∃ a, val a = k then val (g hk.choose) else val (bot A)

theorem hOf_val (g : A → A) (a : A) : hOf g (val a) = val (g a) := by
  have hk : ∃ b, val b = val a := ⟨a, rfl⟩
  rw [hOf, dite_eq_left_of_eq_true (eq_true hk), val_injective hk.choose_spec]

theorem hOf_zero (g : A → A) : hOf g 0 = val (bot A) := by
  have hk : ¬∃ b : A, val b = 0 := fun ⟨b, hb⟩ => val_ne_zero b hb
  rw [hOf, dite_eq_right_of_eq_false (eq_false hk)]

theorem hOf_valS {g : A → A} (hg : Good R g) (v : A) :
    ∃ b, R (g v) b ∧ hOf g (valS v) = val b := by
  by_cases hs : ∃ w, IsSucc v w
  · obtain ⟨w, hw⟩ := hs
    exact ⟨g w, hg.2.1 v w hw, by rw [valS_of_succ hw, hOf_val]⟩
  · push Not at hs
    exact ⟨bot A, hg.2.2 v hs, by rw [valS_of_max hs, hOf_zero]⟩

theorem isHom_hOf {g : A → A} (hg : Good R g) : IsHom (queryI A) (dbI R) (hOf g) := by
  rw [isHom_iff]
  refine ⟨by rw [hOf_val, hg.1], hOf_zero g, fun v => ⟨g v, hOf_val g v⟩, fun v => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hOf_valS R hg v
  exact ⟨g v, b, hb, hOf_val g v, hb'⟩

theorem head_map (h : ℕ → ℕ) : (queryI A).head.map h = (As A).map (h ∘ val) := by
  simp [queryI, Function.comp_def]

/-- A homomorphism with the answer of `g` agrees with `hOf g` on the values. -/
theorem hom_eq_on {g : A → A} {h : ℕ → ℕ}
    (hh : (queryI A).head.map h = (As A).map (val ∘ g)) (a : A) : h (val a) = val (g a) := by
  rw [head_map, List.map_inj_left] at hh
  exact hh a (mem_As a)

theorem mem_answers_iff (t : List ℕ) : t ∈ answers (queryI A) (dbI R) ↔
    ∃ g, Good R g ∧ t = (As A).map (val ∘ g) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (isHom_iff R h).mp hh
    choose g hg using h3
    refine ⟨g, ⟨?_, fun v w hvw => ?_, fun v hv => ?_⟩, ?_⟩
    · apply val_injective
      rw [← hg, h1]
    · obtain ⟨a, b, hab, ha, hb⟩ := h4 v
      rw [hg] at ha
      rw [valS_of_succ hvw, hg] at hb
      rw [val_injective ha, val_injective hb]
      exact hab
    · obtain ⟨a, b, hab, ha, hb⟩ := h4 v
      rw [hg] at ha
      rw [valS_of_max hv, h2] at hb
      rw [val_injective ha, val_injective hb]
      exact hab
    · rw [head_map]
      apply List.map_congr_left
      intro a _
      exact hg a
  · rintro ⟨g, hg, rfl⟩
    refine ⟨hOf g, isHom_hOf R hg, ?_⟩
    rw [head_map]
    apply List.map_congr_left
    intro a _
    simp [hOf_val]

theorem exists_answer_iff (P : List ℕ → Prop) :
    (∃ t ∈ answers (queryI A) (dbI R), P t) ↔ ∃ g, Good R g ∧ P ((As A).map (val ∘ g)) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨g, hg, rfl⟩ := (mem_answers_iff R t).mp ht
    exact ⟨g, hg, hp⟩
  · rintro ⟨g, hg, hp⟩
    exact ⟨_, (mem_answers_iff R _).mpr ⟨g, hg, rfl⟩, hp⟩

theorem toFinset_map_As {β : Type} [DecidableEq β] (f : A → β) :
    ((As A).map f).toFinset = Finset.univ.image f := by
  ext x
  simp [mem_As]

theorem card_le_image_iff (g : A → A) :
    Fintype.card A ≤ (Finset.univ.image g).card ↔ Function.Bijective g := by
  constructor
  · intro h
    have heq : Finset.univ.image g = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)
    have hs : Function.Surjective g := fun b => by
      have : b ∈ Finset.univ.image g := by rw [heq]; exact Finset.mem_univ b
      simpa using this
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    have heq : Finset.univ.image g = Finset.univ := by
      ext b
      simpa using h.2 b
    rw [heq, Finset.card_univ]

theorem card_image_val (g : A → A) :
    (Finset.univ.image (val ∘ g)).card = (Finset.univ.image g).card := by
  rw [← Finset.image_image, Finset.card_image_of_injective _ val_injective]

theorem delta_elem (g : A → A) :
    delta .elem (queryI A) (dbI R) {(As A).map (val ∘ g)} = ((Finset.univ.image g).card : ℝ) := by
  simp only [delta, Finset.singleton_biUnion, betaElem, toFinset_map_As, card_image_val]

theorem delta_elemW (g : A → A) :
    delta (.elemW fun k => (k : NNReal)) (queryI A) (dbI R) {(As A).map (val ∘ g)} =
      ∑ a ∈ Finset.univ.image g, (val a : ℝ) := by
  simp only [delta, Finset.singleton_biUnion, betaElem, toFinset_map_As]
  rw [← Finset.image_image, Finset.sum_image (fun a _ b _ h => val_injective h)]
  simp

theorem sum_le_iff (g : A → A) :
    (∑ a : A, (val a : ℝ)) ≤ ∑ a ∈ Finset.univ.image g, (val a : ℝ) ↔ Function.Bijective g := by
  constructor
  · intro h
    by_contra hb
    have hs : ¬Function.Surjective g := fun hs =>
      hb ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    obtain ⟨b, hb'⟩ : ∃ b, ∀ a, g a ≠ b := by simpa [Function.Surjective] using hs
    have hlt : ∑ a ∈ Finset.univ.image g, (val a : ℝ) < ∑ a : A, (val a : ℝ) := by
      apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ b)
      · simpa using hb'
      · exact_mod_cast val_pos b
      · intro j _ _; positivity
    linarith
  · intro h
    have heq : Finset.univ.image g = Finset.univ := by
      ext b
      simpa using h.2 b
    rw [heq]

/-- The fact of an atom under a homomorphism. -/
def atomImg (h : ℕ → ℕ) (a : Atom) : Fact := ⟨a.rel, a.vars.map h⟩

theorem agree_valS {g : A → A} {h : ℕ → ℕ} (h1 : ∀ a : A, h (val a) = hOf g (val a))
    (h0 : h 0 = hOf g 0) (v : A) : h (valS v) = hOf g (valS v) := by
  by_cases hs : ∃ w, IsSucc v w
  · obtain ⟨w, hw⟩ := hs
    rw [valS_of_succ hw, h1]
  · push Not at hs
    rw [valS_of_max hs, h0]

theorem betaQD_eq {g : A → A} (hg : Good R g) :
    betaQD (queryI A) (dbI R) ((As A).map (val ∘ g)) =
      ↑(((bodyI A).map (atomImg (hOf g))).toFinset) := by
  rw [List.coe_toFinset]
  ext f
  simp only [betaQD, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨h, hh, hht, a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    have h1 : ∀ a : A, h (val a) = hOf g (val a) := fun a => by rw [hom_eq_on hht, hOf_val]
    have h0 : h 0 = hOf g 0 := by rw [((isHom_iff R h).mp hh).2.1, hOf_zero]
    simp only [atomImg, Fact.mk.injEq, true_and]
    apply List.map_congr_left
    intro x hx
    rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rw [hx, h1]
    · rcases hx with rfl | rfl
      · rw [h1]
      · rw [agree_valS h1 h0]
    · rw [hx, h0]
    · rw [hx, h1]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨hOf g, isHom_hOf R hg, ?_, a, ha, rfl⟩
    rw [head_map]
    apply List.map_congr_left
    intro a _
    simp [hOf_val]

/-- The facts of the answer of a walk. -/
noncomputable def factOf (g : A → A) : Option (A ⊕ A) → Fact
  | none => ⟨1, [val (bot A)]⟩
  | some (.inl v) => ⟨0, [val (g v), hOf g (valS v)]⟩
  | some (.inr v) => ⟨2, [val (g v)]⟩

theorem toFinset_atoms {g : A → A} (hg0 : g (bot A) = bot A) :
    ((bodyI A).map (atomImg (hOf g))).toFinset = Finset.univ.image (factOf g) := by
  ext f
  rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
    · exact ⟨none, by simp [factOf, atomImg, hOf_val, hg0]⟩
    · exact ⟨some (.inl v), by simp [factOf, atomImg, hOf_val]⟩
    · exact ⟨none, by simp [factOf, atomImg, hOf_zero]⟩
    · exact ⟨some (.inr v), by simp [factOf, atomImg, hOf_val]⟩
  · rintro ⟨o, rfl⟩
    rcases o with _ | v | v
    · exact ⟨_, (mem_bodyI _).mpr (Or.inl rfl), by simp [factOf, atomImg, hOf_val, hg0]⟩
    · exact ⟨_, (mem_bodyI _).mpr (Or.inr (Or.inl ⟨v, rfl⟩)), by
        simp [factOf, atomImg, hOf_val]⟩
    · exact ⟨_, (mem_bodyI _).mpr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))), by
        simp [factOf, atomImg, hOf_val]⟩

theorem card_factOf_iff (g : A → A) :
    2 * Fintype.card A + 1 ≤ (Finset.univ.image (factOf g)).card ↔ Function.Bijective g := by
  constructor
  · intro h
    rw [← card_le_image_iff]
    have hsub : Finset.univ.image (factOf g) ⊆
        ({⟨1, [val (bot A)]⟩} ∪ Finset.univ.image (fun v => factOf g (some (.inl v)))) ∪
          (Finset.univ.image g).image (fun u => (⟨2, [val u]⟩ : Fact)) := by
      intro f hf
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨o, rfl⟩ := hf
      rcases o with _ | v | v
      · simp [factOf]
      · simp
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨g v, ⟨v, rfl⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({⟨1, [val (bot A)]⟩} ∪
      Finset.univ.image (fun v => factOf g (some (.inl v))))
      ((Finset.univ.image g).image (fun u => (⟨2, [val u]⟩ : Fact)))
    have h3 := Finset.card_union_le ({⟨1, [val (bot A)]⟩} : Finset Fact)
      (Finset.univ.image (fun v => factOf g (some (.inl v))))
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset A))
      (f := fun v => factOf g (some (.inl v)))
    have h5 := Finset.card_image_le (s := Finset.univ.image g)
      (f := fun u => (⟨2, [val u]⟩ : Fact))
    simp only [Finset.card_singleton, Finset.card_univ] at h3 h4
    omega
  · intro hb
    have hinj : Function.Injective (factOf g) := by
      intro o o' h
      rcases o with _ | v | v <;> rcases o' with _ | v' | v' <;> simp [factOf] at h ⊢
      · exact hb.1 (val_injective h.1)
      · exact hb.1 (val_injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [Fintype.card_option, Fintype.card_sum]
    omega

end Proof
