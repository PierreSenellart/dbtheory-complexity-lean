import Proof.Basic

/-!
# Locality and renaming invariance of the image test

`Pgood q q' k h` only depends on the values of `h` on the variables of `q`
(`pgood_congr`), and is invariant under composing `h` with an injective renaming of values
(`pgood_rename`). Hence every assignment can be replaced by one whose values on the variables
of `q` are below the number of variable occurrences (`exists_small`).
-/

namespace Proof

open Problem

/-- The variable occurrences of `q`: the answer variables, then the arguments of the atoms. -/
def vars (q : CQ) : List ℕ := q.head ++ q.body.flatMap (·.args)

theorem mem_vars_of_head {q : CQ} {v : ℕ} (hv : v ∈ q.head) : v ∈ vars q :=
  List.mem_append_left _ hv

theorem mem_vars_of_atom {q : CQ} {α : Atom} (hα : α ∈ q.body) {v : ℕ} (hv : v ∈ α.args) :
    v ∈ vars q :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨α, hα, hv⟩)

theorem factsOf_congr {q : CQ} {h₁ h₂ : ℕ → ℕ} (H : ∀ v ∈ vars q, h₁ v = h₂ v) :
    factsOf q h₁ = factsOf q h₂ := by
  unfold factsOf
  refine List.map_congr_left fun α hα => ?_
  rw [List.map_congr_left fun v hv => H v (mem_vars_of_atom hα hv)]

theorem img_congr {q : CQ} {h₁ h₂ : ℕ → ℕ} (H : ∀ v ∈ vars q, h₁ v = h₂ v) :
    img q h₁ = img q h₂ := by
  unfold img
  rw [factsOf_congr H]

theorem head_congr {q : CQ} {h₁ h₂ : ℕ → ℕ} (H : ∀ v ∈ vars q, h₁ v = h₂ v) :
    q.head.map h₁ = q.head.map h₂ :=
  List.map_congr_left fun v hv => H v (mem_vars_of_head hv)

theorem pgood_congr {q q' : CQ} {k : ℕ} {h₁ h₂ : ℕ → ℕ} (H : ∀ v ∈ vars q, h₁ v = h₂ v) :
    Pgood q q' k h₁ ↔ Pgood q q' k h₂ := by
  unfold Pgood
  rw [img_congr H, head_congr H]

/-- Renaming the values of a fact. -/
def renF (σ : ℕ → ℕ) (f : Fact) : Fact := (f.1, f.2.map σ)

theorem renF_injective {σ : ℕ → ℕ} (hσ : σ.Injective) : (renF σ).Injective := by
  rintro ⟨a, l⟩ ⟨b, m⟩ h
  simp only [renF, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [(List.map_injective_iff.2 hσ) h]

theorem img_comp (q : CQ) (σ h : ℕ → ℕ) :
    img q (σ ∘ h) = (img q h).image (renF σ) := by
  ext f
  simp only [mem_img, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨_, ⟨α, hα, rfl⟩, by simp [renF, List.map_map]⟩
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, by simp [renF, List.map_map]⟩

theorem eval_rename {q : CQ} {σ : ℕ → ℕ} (hσ : σ.Injective) (I : DB) (a : List ℕ) :
    a.map σ ∈ q.eval (I.image (renF σ)) ↔ a ∈ q.eval I := by
  constructor
  · rintro ⟨g, hg, hhead⟩
    have hinv : Function.LeftInverse (Function.invFun σ) σ := Function.leftInverse_invFun hσ
    refine ⟨Function.invFun σ ∘ g, fun α hα => ?_, ?_⟩
    · obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 (hg α hα)
      simp only [renF, Prod.mk.injEq] at hfe
      obtain ⟨h1, h2⟩ := hfe
      have : α.args.map (Function.invFun σ ∘ g) = f.2 := by
        rw [← List.map_map, ← h2, List.map_map, hinv.comp_eq_id, List.map_id]
      rw [this, ← h1]
      exact hf
    · rw [← List.map_map, hhead, List.map_map, hinv.comp_eq_id, List.map_id]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨σ ∘ g, fun α hα => ?_, by rw [List.map_map]⟩
    exact Finset.mem_image.2 ⟨_, hg α hα, by simp [renF, List.map_map]⟩

theorem pgood_rename {q q' : CQ} {k : ℕ} {σ : ℕ → ℕ} (hσ : σ.Injective) (h : ℕ → ℕ) :
    Pgood q q' k (σ ∘ h) ↔ Pgood q q' k h := by
  unfold Pgood
  rw [img_comp, Finset.card_image_of_injective _ (renF_injective hσ), ← List.map_map,
    eval_rename hσ]

/-- An injective renaming sending the values of `h` on a list `vs` below `vs.length`. -/
theorem exists_small (vs : List ℕ) (h : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, σ.Injective ∧ ∀ v ∈ vs, σ (h v) < vs.length := by
  classical
  refine ⟨fun x => if x ∈ vs.map h then (vs.map h).idxOf x else x + vs.length, ?_, ?_⟩
  · intro x y hxy
    simp only at hxy
    by_cases hx : x ∈ vs.map h <;> by_cases hy : y ∈ vs.map h <;>
      simp only [hx, hy, ite_true, ite_false] at hxy
    · have hx' := List.idxOf_lt_length_iff.2 hx
      have hy' := List.idxOf_lt_length_iff.2 hy
      rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']
      simp only [hxy]
    · have := List.idxOf_lt_length_iff.2 hx
      simp only [List.length_map] at this
      omega
    · have := List.idxOf_lt_length_iff.2 hy
      simp only [List.length_map] at this
      omega
    · omega
  · intro v hv
    have hm : h v ∈ vs.map h := List.mem_map_of_mem hv
    simp only [hm, ite_true]
    have := List.idxOf_lt_length_iff.2 hm
    simpa using this

end Proof
