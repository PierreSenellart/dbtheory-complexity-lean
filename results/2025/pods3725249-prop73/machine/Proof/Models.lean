import Problem

/-! # General facts about `Models` and `xiR` -/

namespace Proof

open Problem

theorem atom_apply_congr {g g' : ℕ → ℕ} {a : Atom}
    (h : ∀ x, Term.var x ∈ a.args → g x = g' x) : Atom.apply g a = Atom.apply g' a := by
  unfold Atom.apply
  congr 1
  refine List.map_congr_left fun t ht => ?_
  cases t with
  | var x => exact h x ht
  | const c => rfl

theorem mem_vars {q : CQ} {a : Atom} (ha : a ∈ q.atoms) {x : ℕ} (hx : Term.var x ∈ a.args) :
    x ∈ q.vars := by
  unfold CQ.vars
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨.var x, List.mem_flatMap.mpr ⟨a, ha, hx⟩, rfl⟩

theorem models_iff (D : Finset Fact) (q : CQ) :
    Models D q ↔ ∃ g : ℕ → ℕ, ∀ a ∈ q.atoms, Atom.apply g a ∈ D := by
  constructor
  · rintro ⟨h, -, hh⟩
    exact ⟨extend q h, hh⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun x _ => g x, ?_, fun a ha => ?_⟩
    · rw [Finset.mem_pi]
      intro x hx
      unfold CQ.vars at hx
      rw [List.mem_toFinset, List.mem_filterMap] at hx
      obtain ⟨t, ht, htx⟩ := hx
      obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp ht
      cases t with
      | const c => simp [Term.varName] at htx
      | var y =>
        simp only [Term.varName, Option.some.injEq] at htx
        subst htx
        unfold consts
        rw [Finset.mem_biUnion]
        refine ⟨_, hg a ha, ?_⟩
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨.var y, hta, rfl⟩
    · have : Atom.apply (extend q fun x _ => g x) a = Atom.apply g a :=
        atom_apply_congr fun x hx => by simp [extend, mem_vars ha hx]
      rw [this]
      exact hg a ha

theorem xiR_eq_zero {q : CQ} {Dx S : Finset Fact} (h : ¬ Models (S ∪ Dx) q) :
    xiR q Dx S = 0 := by
  unfold xiR
  have hmem : (0 : ℕ) ∈ (S.powerset.filter fun Γ => ¬ Models ((S \ Γ) ∪ Dx) q).image
      Finset.card :=
    Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S,
      by simpa using h⟩, Finset.card_empty⟩
  have hle := Finset.min_le hmem
  have : ((S.powerset.filter fun Γ => ¬ Models ((S \ Γ) ∪ Dx) q).image Finset.card).min =
      (0 : ℕ) := le_antisymm hle (by
        rw [Finset.le_min_iff]; intro b _; exact WithTop.coe_le_coe.mpr (Nat.zero_le b))
  rw [this]; rfl

theorem xiR_eq_one {q : CQ} {Dx S : Finset Fact} (h1 : Models (S ∪ Dx) q) {f : Fact}
    (hf : f ∈ S) (h2 : ¬ Models ((S.erase f) ∪ Dx) q) : xiR q Dx S = 1 := by
  unfold xiR
  have hmem : (1 : ℕ) ∈ (S.powerset.filter fun Γ => ¬ Models ((S \ Γ) ∪ Dx) q).image
      Finset.card :=
    Finset.mem_image.mpr ⟨{f}, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mpr hf
      |> Finset.mem_powerset.mpr, by rwa [Finset.sdiff_singleton_eq_erase]⟩,
      Finset.card_singleton f⟩
  have : ((S.powerset.filter fun Γ => ¬ Models ((S \ Γ) ∪ Dx) q).image Finset.card).min =
      (1 : ℕ) := by
    refine le_antisymm (Finset.min_le hmem) ?_
    rw [Finset.le_min_iff]
    intro b hb
    obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hb
    have hne : Γ.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact (Finset.mem_filter.mp hΓ).2 (by simpa using h1)
    exact WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hne)
  rw [this]; rfl

end Proof
