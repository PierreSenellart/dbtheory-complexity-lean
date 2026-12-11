import Problem

/-!
# From full-tgd entailment to uniform one-boundedness of a full-ded

The construction of the proof of Theorem 25 (Oriol, ICDT 2026): for a full tgd `L → h`,
a database `D` (given as a list `Dl`) and a ground atom `a`, the full-ded
`t₂ = D ∧ L → h ∨ a`.

* If every model of `⟨L → h, D⟩` contains `a`, then `t₂` is uniformly one-bounded
  (`isYes_ded_of_entails`).
* If the tgd has a least model `C` over `D` that does not contain `a` and contains an atom `b`
  that is not obtained from `D` in at most one step, then `t₂` is not uniformly one-bounded
  (`not_isYes_ded`).
-/

namespace Proof

open Problem

/-- A ground atom as an atom of a dependency, with constant arguments. -/
def GAtom.toAtom (g : GAtom) : Atom := ⟨g.pred, g.args.map Term.const⟩

theorem GAtom.toAtom_subst (σ : Subst) (g : GAtom) : (GAtom.toAtom g).subst σ = g := by
  cases g with
  | mk p args =>
    simp only [GAtom.toAtom, Atom.subst, List.map_map, GAtom.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id args]
    apply List.map_congr_left
    intro c _
    rfl

theorem GAtom.vars_toAtom (g : GAtom) : (GAtom.toAtom g).vars = [] := by
  simp only [GAtom.toAtom, Atom.vars, List.filterMap_map]
  rw [List.filterMap_eq_nil_iff]
  intro c _
  rfl

/-- The full-ded `D ∧ L → h ∨ a`. -/
def ded (L : List Atom) (h : Atom) (Dl : List GAtom) (a : GAtom) : Instance :=
  ⟨Dl.map GAtom.toAtom ++ L, [h, GAtom.toAtom a]⟩

/-- `M` satisfies the tgd `L → h`. -/
def TSat (L : List Atom) (h : Atom) (M : Database) : Prop :=
  ∀ σ : Subst, (∀ l ∈ L, l.subst σ ∈ M) → h.subst σ ∈ M

section

variable {L : List Atom} {h : Atom} {Dl : List GAtom} {a : GAtom}

theorem lhsHolds_ded_iff {M : Database} {σ : Subst} :
    LhsHolds (ded L h Dl a) M σ ↔ Dl.toFinset ⊆ M ∧ ∀ l ∈ L, l.subst σ ∈ M := by
  simp only [LhsHolds, ded, List.mem_append, List.mem_map]
  constructor
  · intro H
    refine ⟨fun g hg => ?_, fun l hl => H l (Or.inr hl)⟩
    have := H (GAtom.toAtom g) (Or.inl ⟨g, List.mem_toFinset.mp hg, rfl⟩)
    rwa [GAtom.toAtom_subst] at this
  · rintro ⟨H1, H2⟩ l (⟨g, hg, rfl⟩ | hl)
    · rw [GAtom.toAtom_subst]
      exact H1 (List.mem_toFinset.mpr hg)
    · exact H2 l hl

theorem rhs_ded_subst {M : Database} {σ : Subst} :
    (∃ b ∈ (ded L h Dl a).rhs, b.subst σ ∈ M) ↔ h.subst σ ∈ M ∨ a ∈ M := by
  simp [ded, GAtom.toAtom_subst]

/-- A model of `t₂` over a database containing `D` and not containing `a` satisfies the tgd. -/
theorem tsat_of_satisfies {M : Database} (hD : Dl.toFinset ⊆ M) (ha : a ∉ M)
    (hM : Satisfies (ded L h Dl a) M) : TSat L h M := by
  intro σ hσ
  have := hM σ (lhsHolds_ded_iff.mpr ⟨hD, hσ⟩)
  rw [rhs_ded_subst] at this
  exact this.resolve_right ha

theorem satisfies_of_mem {M : Database} (ha : a ∈ M) : Satisfies (ded L h Dl a) M := by
  intro σ _
  rw [rhs_ded_subst]
  exact Or.inr ha

theorem satisfies_of_tsat {M : Database} (hM : TSat L h M) : Satisfies (ded L h Dl a) M := by
  intro σ hσ
  rw [rhs_ded_subst]
  exact Or.inl (hM σ (lhsHolds_ded_iff.mp hσ).2)

theorem satisfies_of_not_subset {M : Database} (hD : ¬ Dl.toFinset ⊆ M) :
    Satisfies (ded L h Dl a) M := by
  intro σ hσ
  exact absurd (lhsHolds_ded_iff.mp hσ).1 hD

theorem isFull_ded (hfull : ∀ v ∈ h.vars, ∃ l ∈ L, v ∈ l.vars) : IsFull (ded L h Dl a) := by
  intro b hb v hv
  simp only [ded, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨l, hl, hvl⟩ := hfull v hv
    exact ⟨l, List.mem_append_right _ hl, hvl⟩
  · simp [GAtom.vars_toAtom] at hv

theorem isDed_ded (hne : h ≠ GAtom.toAtom a) : IsDed (ded L h Dl a) :=
  ⟨h, by simp [ded], GAtom.toAtom a, by simp [ded], hne⟩

/-- **The entailed case**: `t₂` is uniformly one-bounded. -/
theorem isYes_ded_of_entails
    (hfull : ∀ v ∈ h.vars, ∃ l ∈ L, v ∈ l.vars)
    (hne : h ≠ GAtom.toAtom a)
    (hmatch : ∃ σ : Subst, ∀ l ∈ L, l.subst σ ∈ Dl.toFinset)
    (hent : ∀ M : Database, Dl.toFinset ⊆ M → TSat L h M → a ∈ M) :
    IsYes (ded L h Dl a) := by
  refine ⟨isFull_ded hfull, isDed_ded hne, ?_⟩
  intro D' U hU M hMU b hbM
  obtain ⟨hmod, huniv, hanti⟩ := hU
  by_cases hD : Dl.toFinset ⊆ D'
  · -- every model contains `a`
    have hall : ∀ M', IsModel (ded L h Dl a) D' M' → a ∈ M' := by
      intro M' ⟨hsub, hsat⟩
      by_contra ha
      exact ha (hent M' (hD.trans hsub) (tsat_of_satisfies (hD.trans hsub) ha hsat))
    have hM0 : IsModel (ded L h Dl a) D' (insert a D') :=
      ⟨Finset.subset_insert _ _, satisfies_of_mem (Finset.mem_insert_self _ _)⟩
    obtain ⟨M1, hM1U, hM1⟩ := huniv _ hM0
    have hM1eq : M1 = insert a D' := by
      apply le_antisymm hM1
      exact Finset.insert_subset (hall M1 (hmod M1 hM1U)) (hmod M1 hM1U).1
    have hM : insert a D' ⊆ M :=
      Finset.insert_subset (hall M (hmod M hMU)) (hmod M hMU).1
    rw [← hM1eq] at hM
    have hMeq := hanti M1 hM1U M hMU hM
    rw [← hMeq, hM1eq] at hbM
    rcases Finset.mem_insert.mp hbM with rfl | hb
    · obtain ⟨σ, hσ⟩ := hmatch
      refine Or.inr ⟨σ, lhsHolds_ded_iff.mpr ⟨hD, fun l hl => hD (hσ l hl)⟩, GAtom.toAtom b,
        by simp [ded], GAtom.toAtom_subst _ _⟩
    · exact Or.inl hb
  · have hM0 : IsModel (ded L h Dl a) D' D' := ⟨le_rfl, satisfies_of_not_subset hD⟩
    obtain ⟨M1, hM1U, hM1⟩ := huniv _ hM0
    have hM1eq : M1 = D' := le_antisymm hM1 (hmod M1 hM1U).1
    have hM : M1 ⊆ M := hM1eq ▸ (hmod M hMU).1
    have hMeq := hanti M1 hM1U M hMU hM
    rw [← hMeq, hM1eq] at hbM
    exact Or.inl hbM

/-- **The non-entailed case**: `t₂` is not uniformly one-bounded. -/
theorem not_isYes_ded (C : Database) (hDC : Dl.toFinset ⊆ C) (hC : TSat L h C) (haC : a ∉ C)
    (hleast : ∀ M : Database, Dl.toFinset ⊆ M → TSat L h M → C ⊆ M)
    (b : GAtom) (hb : b ∈ C) (hbD : b ∉ Dl.toFinset)
    (hbstep : ∀ σ : Subst, (∀ l ∈ L, l.subst σ ∈ Dl.toFinset) → h.subst σ ≠ b) :
    ¬ IsYes (ded L h Dl a) := by
  rintro ⟨-, -, hone⟩
  have hU : IsUniversalModelSet (ded L h Dl a) Dl.toFinset {insert a Dl.toFinset, C} := by
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl
      · exact ⟨Finset.subset_insert _ _, satisfies_of_mem (Finset.mem_insert_self _ _)⟩
      · exact ⟨hDC, satisfies_of_tsat hC⟩
    · intro M' ⟨hsub, hsat⟩
      by_cases ha : a ∈ M'
      · exact ⟨insert a Dl.toFinset, by simp, Finset.insert_subset ha hsub⟩
      · exact ⟨C, by simp, hleast M' hsub (tsat_of_satisfies hsub ha hsat)⟩
    · intro M₁ hM₁ M₂ hM₂ h12
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM₁ hM₂
      rcases hM₁ with rfl | rfl <;> rcases hM₂ with rfl | rfl
      · rfl
      · exact absurd (h12 (Finset.mem_insert_self _ _)) haC
      · exfalso
        rcases Finset.mem_insert.mp (h12 hb) with rfl | h
        · exact haC hb
        · exact hbD h
      · rfl
  rcases hone _ _ hU C (by simp) b hb with h1 | ⟨σ, hσ, c, hc, hcb⟩
  · exact hbD h1
  · have hL := (lhsHolds_ded_iff.mp hσ).2
    simp only [ded, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hbstep σ hL hcb
    · rw [GAtom.toAtom_subst] at hcb
      subst hcb
      exact haC hb

end

end Proof
