import Problem

/-!
# Uniform one-boundedness of a ded with a ground goal: the two abstract directions

The dependency `t` has, in its right-hand side, a ground atom `goal` (always instantiated
to `g`) and otherwise only atoms equal to `head`. Its left-hand side contains a set of ground
facts `F` (every database satisfying the left-hand side contains `F`).

* If `g` belongs to every database containing `F` and closed under `head`, then `t` is
  uniformly one-bounded (`uob_of_forced`) – the paper's first direction.
* If some `M₀ ⊇ F` closed under `head`, not containing `g` and contained in all such
  databases, contains an atom not obtained in one step from `F`, then `t` is not
  uniformly one-bounded (`not_uob_of_least`) – the paper's second direction, with the
  universal model set `{M₀, F ∪ {g}}`.
-/

namespace Proof

open Problem

variable (t : Instance) (F : Database) (g : GAtom) (goal head : Atom)

/-- Closure of a database under the head of the rule. -/
def Closed (D : Database) : Prop := ∀ σ, LhsHolds t D σ → head.subst σ ∈ D

section

variable {t F g goal head}

/-- A model contained in every model is the only member of a universal model set. -/
theorem eq_of_least {D : Database} {U : Finset Database} (hU : IsUniversalModelSet t D U)
    {M₀ : Database} (h₀ : IsModel t D M₀) (hle : ∀ M, IsModel t D M → M₀ ⊆ M) :
    ∀ M ∈ U, M = M₀ := by
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨M₁, hM₁, hsub⟩ := h2 M₀ h₀
  have e₁ : M₁ = M₀ := Finset.Subset.antisymm hsub (hle M₁ (h1 M₁ hM₁))
  intro M hM
  have : M₁ = M := h3 M₁ hM₁ M hM (e₁ ▸ hle M (h1 M hM))
  rw [← this, e₁]

theorem uob_of_forced
    (hF : ∀ D σ, LhsHolds t D σ → F ⊆ D)
    (hgoal : goal ∈ t.rhs) (hg : ∀ σ, goal.subst σ = g)
    (hrhs : ∀ r ∈ t.rhs, r = goal ∨ r = head)
    (hforce : ∀ D : Database, F ⊆ D → Closed t head D → g ∈ D) :
    UniformlyOneBounded t := by
  classical
  intro D U hU M hM a ha
  by_cases hFD : F ⊆ D
  · -- every model contains `g`
    have hall : ∀ M', IsModel t D M' → g ∈ M' := by
      intro M' ⟨hDM, hsat⟩
      by_contra hn
      refine hn (hforce M' (hFD.trans hDM) fun σ hσ => ?_)
      obtain ⟨r, hr, hrM⟩ := hsat σ hσ
      rcases hrhs r hr with rfl | rfl
      · exact absurd (hg σ ▸ hrM) hn
      · exact hrM
    have hmod : IsModel t D (insert g D) :=
      ⟨Finset.subset_insert _ _, fun σ _ => ⟨goal, hgoal, by rw [hg]; exact Finset.mem_insert_self _ _⟩⟩
    have hle : ∀ M', IsModel t D M' → insert g D ⊆ M' := fun M' hM' =>
      Finset.insert_subset (hall M' hM') hM'.1
    have e := eq_of_least hU hmod hle M hM
    rw [e] at ha
    rcases Finset.mem_insert.mp ha with rfl | haD
    · by_cases hex : ∃ σ, LhsHolds t D σ
      · obtain ⟨σ, hσ⟩ := hex
        exact Or.inr ⟨σ, hσ, goal, hgoal, hg σ⟩
      · have hDmod : IsModel t D D := ⟨subset_refl _, fun σ hσ => absurd ⟨σ, hσ⟩ hex⟩
        exact Or.inl (hall D hDmod)
    · exact Or.inl haD
  · have hDmod : IsModel t D D := ⟨subset_refl _, fun σ hσ => absurd (hF D σ hσ) hFD⟩
    have e := eq_of_least hU hDmod (fun M' hM' => hM'.1) M hM
    rw [e] at ha
    exact Or.inl ha

theorem not_uob_of_least
    (hgoal : goal ∈ t.rhs) (hg : ∀ σ, goal.subst σ = g) (hhead : head ∈ t.rhs)
    (hrhs : ∀ r ∈ t.rhs, r = goal ∨ r = head)
    (M₀ : Database) (hFM : F ⊆ M₀) (hgM : g ∉ M₀) (hcl : Closed t head M₀)
    (hleast : ∀ D : Database, F ⊆ D → Closed t head D → g ∉ D → M₀ ⊆ D)
    (b : GAtom) (hb : b ∈ M₀) (hbF : b ∉ F) (hbg : b ≠ g)
    (hbstep : ∀ σ, LhsHolds t F σ → head.subst σ ≠ b) :
    ¬UniformlyOneBounded t := by
  classical
  intro huob
  have hM₀ : IsModel t F M₀ := ⟨hFM, fun σ hσ => ⟨head, hhead, hcl σ hσ⟩⟩
  have hG : IsModel t F (insert g F) :=
    ⟨Finset.subset_insert _ _, fun σ _ => ⟨goal, hgoal, by rw [hg]; exact Finset.mem_insert_self _ _⟩⟩
  have hU : IsUniversalModelSet t F {M₀, insert g F} := by
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM
      · exact hM₀
      · rw [Finset.mem_singleton.mp hM]; exact hG
    · intro M' ⟨hFM', hsat⟩
      by_cases hgM' : g ∈ M'
      · exact ⟨insert g F, by simp, Finset.insert_subset hgM' hFM'⟩
      · refine ⟨M₀, by simp, hleast M' hFM' (fun σ hσ => ?_) hgM'⟩
        obtain ⟨r, hr, hrM⟩ := hsat σ hσ
        rcases hrhs r hr with rfl | rfl
        · exact absurd (hg σ ▸ hrM) hgM'
        · exact hrM
    · have h1 : ¬M₀ ⊆ insert g F := fun h => by
        rcases Finset.mem_insert.mp (h hb) with h' | h'
        · exact hbg h'
        · exact hbF h'
      have h2 : ¬insert g F ⊆ M₀ := fun h => hgM (h (Finset.mem_insert_self _ _))
      intro M₁ hM₁ M₂ hM₂ hsub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM₁ hM₂
      rcases hM₁ with rfl | rfl <;> rcases hM₂ with rfl | rfl
      · rfl
      · exact absurd hsub h1
      · exact absurd hsub h2
      · rfl
  rcases huob F _ hU M₀ (by simp) b hb with h | ⟨σ, hσ, r, hr, hrb⟩
  · exact hbF h
  · rcases hrhs r hr with rfl | rfl
    · exact hbg (hrb ▸ (hg σ).symm ▸ rfl)
    · exact hbstep σ hσ hrb

end

end Proof
