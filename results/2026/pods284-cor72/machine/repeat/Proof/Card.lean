import Proof.Cover

/-!
# The number of base facts
-/

namespace Problem

open Finset Cslib.Logic.PL

theorem card_image_eq {f : ℕ → ℚ} (hf : ∀ {a b}, f a = f b ↔ a = b) (s : Finset ℕ) :
    (s.image f).card = s.card :=
  Finset.card_image_of_injective _ fun _ _ h => hf.1 h

theorem disjoint_images (f g : ℕ → ℚ) (h : ∀ a b, f a ≠ g b) (s t : Finset ℕ) :
    Disjoint (s.image f) (t.image g) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
  exact h a b hb.symm

theorem card_Xset (φ : CNF ℕ) : (Xset φ).card = 3 * (Vset φ).card := by
  rw [Xset_eq, Finset.card_union_of_disjoint (disjoint_L1_Le φ), L1, Le,
    Finset.card_union_of_disjoint (disjoint_images pv nv (fun _ _ => pv_ne_nv) _ _),
    card_image_eq pv_inj, card_image_eq nv_inj, card_image_eq ev_inj]
  ring

theorem ybOf_toFinset (φ : CNF ℕ) : (ybOf φ).toFinset =
    (Vset φ).image zv ∪ (Vset φ).image av ∪ (Vset φ).image bv ∪ (range φ.length).image cv := by
  ext w
  simp only [ybOf, Vset, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, Finset.mem_union, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (⟨v, hv, h | h | h⟩ | ⟨cj, hcj, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨v, hv, h.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨v, hv, h.symm⟩))
    · exact Or.inl (Or.inr ⟨v, hv, h.symm⟩)
    · refine Or.inr ⟨cj.2, ?_, rfl⟩
      have := List.mk_mem_zipIdx_iff_getElem?.1 hcj
      by_contra hj
      rw [List.getElem?_eq_none (not_lt.1 hj)] at this
      exact absurd this (by simp)
  · rintro (((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨v, hv, Or.inl rfl⟩
    · exact Or.inl ⟨v, hv, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨v, hv, Or.inr (Or.inr rfl)⟩
    · refine Or.inr ⟨(φ[j], j), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj),
        rfl⟩

theorem card_ybOf (φ : CNF ℕ) : (ybOf φ).toFinset.card = 3 * (Vset φ).card + φ.length := by
  rw [ybOf_toFinset]
  have d1 := disjoint_images zv av (fun _ _ => zv_ne_av) (Vset φ) (Vset φ)
  have d2 : Disjoint ((Vset φ).image zv ∪ (Vset φ).image av) ((Vset φ).image bv) :=
    Finset.disjoint_union_left.2 ⟨disjoint_images zv bv (fun _ _ => zv_ne_bv) _ _,
      disjoint_images av bv (fun _ _ => av_ne_bv) _ _⟩
  have d3 : Disjoint ((Vset φ).image zv ∪ (Vset φ).image av ∪ (Vset φ).image bv)
      ((range φ.length).image cv) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨disjoint_images zv cv (fun _ _ => zv_ne_cv) _ _, disjoint_images av cv (fun _ _ => av_ne_cv) _ _⟩,
      disjoint_images bv cv (fun _ _ => bv_ne_cv) _ _⟩
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, card_image_eq zv_inj, card_image_eq av_inj,
    card_image_eq bv_inj, card_image_eq cv_inj, Finset.card_range]
  ring

theorem card_baseSet {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) :
    (baseSet pt φ).card = 6 * φ.vars.toFinset.card + φ.length := by
  rw [baseSet_eq, Finset.card_union_of_disjoint (disjoint_RT pt _ _),
    Finset.card_image_of_injective _ pt.Rf_injective,
    Finset.card_image_of_injective _ pt.Tf_injective, card_Xset, card_ybOf, Vset]
  ring

end Problem
