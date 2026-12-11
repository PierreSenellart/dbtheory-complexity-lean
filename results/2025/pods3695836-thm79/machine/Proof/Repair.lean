import Problem

/-!
# Generic facts about repairs
-/

namespace ProofRepair

open Problem

theorem DB.ext' : ∀ {a b : DB}, a.s₁ = b.s₁ → a.s₂ = b.s₂ → a.t = b.t → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

variable {db r : DB}

/-- In a repair, every key of `S₁` in the database is represented. -/
theorem cover_s₁ (h : IsRepair db r) {f : ℕ × ℕ} (hf : f ∈ db.s₁) : ∃ g ∈ r.s₁, g.1 = f.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨hsub, hcons, hmax⟩ := h
  have heq := hmax ⟨insert f r.s₁, r.s₂, r.t⟩
    (show r.s₁ ⊆ insert f r.s₁ ∧ r.s₂ ⊆ r.s₂ ∧ r.t ⊆ r.t from
      ⟨Finset.subset_insert _ _, subset_rfl, subset_rfl⟩)
    (show insert f r.s₁ ⊆ db.s₁ ∧ r.s₂ ⊆ db.s₂ ∧ r.t ⊆ db.t from
      ⟨Finset.insert_subset hf hsub.1, hsub.2.1, hsub.2.2⟩)
    ⟨?_, hcons.2.1, hcons.2.2⟩
  · have := congrArg DB.s₁ heq
    simp only [Finset.insert_eq_self] at this
    exact hno f this rfl
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hno b hb)
    · exact absurd hab (hno a ha)
    · exact hcons.1 a ha b hb hab

/-- In a repair, every key of `S₂` in the database is represented. -/
theorem cover_s₂ (h : IsRepair db r) {f : ℕ × ℕ} (hf : f ∈ db.s₂) : ∃ g ∈ r.s₂, g.1 = f.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨hsub, hcons, hmax⟩ := h
  have heq := hmax ⟨r.s₁, insert f r.s₂, r.t⟩
    (show r.s₁ ⊆ r.s₁ ∧ r.s₂ ⊆ insert f r.s₂ ∧ r.t ⊆ r.t from
      ⟨subset_rfl, Finset.subset_insert _ _, subset_rfl⟩)
    (show r.s₁ ⊆ db.s₁ ∧ insert f r.s₂ ⊆ db.s₂ ∧ r.t ⊆ db.t from
      ⟨hsub.1, Finset.insert_subset hf hsub.2.1, hsub.2.2⟩)
    ⟨hcons.1, ?_, hcons.2.2⟩
  · have := congrArg DB.s₂ heq
    simp only [Finset.insert_eq_self] at this
    exact hno f this rfl
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hno b hb)
    · exact absurd hab (hno a ha)
    · exact hcons.2.1 a ha b hb hab

/-- In a repair, every key of `T` in the database is represented. -/
theorem cover_t (h : IsRepair db r) {f : ℕ × ℕ × ℤ} (hf : f ∈ db.t) :
    ∃ g ∈ r.t, g.1 = f.1 ∧ g.2.1 = f.2.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨hsub, hcons, hmax⟩ := h
  have heq := hmax ⟨r.s₁, r.s₂, insert f r.t⟩
    (show r.s₁ ⊆ r.s₁ ∧ r.s₂ ⊆ r.s₂ ∧ r.t ⊆ insert f r.t from
      ⟨subset_rfl, subset_rfl, Finset.subset_insert _ _⟩)
    (show r.s₁ ⊆ db.s₁ ∧ r.s₂ ⊆ db.s₂ ∧ insert f r.t ⊆ db.t from
      ⟨hsub.1, hsub.2.1, Finset.insert_subset hf hsub.2.2⟩)
    ⟨hcons.1, hcons.2.1, ?_⟩
  · have := congrArg DB.t heq
    simp only [Finset.insert_eq_self] at this
    exact hno f this rfl rfl
  · intro a ha b hb hab1 hab2
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab2.symm (hno b hb hab1.symm)
    · exact absurd hab2 (hno a ha hab1)
    · exact hcons.2.2 a ha b hb hab1 hab2

/-- A consistent sub-instance representing every key is a repair. -/
theorem isRepair_of_cover (hsub : r.Sub db) (hcons : r.Consistent)
    (h1 : ∀ f ∈ db.s₁, ∃ g ∈ r.s₁, g.1 = f.1) (h2 : ∀ f ∈ db.s₂, ∃ g ∈ r.s₂, g.1 = f.1)
    (h3 : ∀ f ∈ db.t, ∃ g ∈ r.t, g.1 = f.1 ∧ g.2.1 = f.2.1) : IsRepair db r := by
  refine ⟨hsub, hcons, fun r' hrr' hr'db hr'c => DB.ext' ?_ ?_ ?_⟩
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.1
    obtain ⟨g, hg, hgf⟩ := h1 f (hr'db.1 hf)
    rwa [← hr'c.1 g (hrr'.1 hg) f hf hgf]
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.2.1
    obtain ⟨g, hg, hgf⟩ := h2 f (hr'db.2.1 hf)
    rwa [← hr'c.2.1 g (hrr'.2.1 hg) f hf hgf]
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.2.2
    obtain ⟨g, hg, hgf1, hgf2⟩ := h3 f (hr'db.2.2 hf)
    rwa [← hr'c.2.2 g (hrr'.2.2 hg) f hf hgf1 hgf2]

/-- If the `T`-relation of the database is consistent, every repair keeps all of it. -/
theorem t_eq (h : IsRepair db r)
    (hc : ∀ f ∈ db.t, ∀ f' ∈ db.t, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f') : r.t = db.t := by
  refine Finset.Subset.antisymm h.1.2.2 (fun f hf => ?_)
  obtain ⟨g, hg, h1, h2⟩ := cover_t h hf
  rwa [← hc g (h.1.2.2 hg) f hf h1 h2]

end ProofRepair
