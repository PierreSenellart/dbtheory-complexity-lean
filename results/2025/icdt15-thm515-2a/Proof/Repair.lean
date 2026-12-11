import Spec

/-!
# Repairs exist exactly when a fitting candidate exists

The first step of the proof of Theorem 5.17(1) of the full version: "a
⪯^edit-dist-repair for (q, E) exists if and only if there is a CQ q' that fits E".
-/

namespace Proof
open Problem

/-- Every finite example has a core. -/
theorem exists_isCoreOf (I : Finset Atom) (a : List ℕ) : ∃ C, IsCoreOf C I a := by
  classical
  -- choose a subinstance of minimal size receiving a homomorphism
  let S : Finset (Finset Atom) := I.powerset.filter (fun C => HomTo I a C a)
  have hI : I ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨subset_rfl, id, fun f hf => ?_, by simp⟩
    simpa [Atom.map] using hf
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image Finset.card ⟨I, hI⟩
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hCS
  obtain ⟨hCI, g, hg1, hg2⟩ := hCS
  refine ⟨C, hCI, ?_, ⟨g, hg1, hg2⟩, ⟨id, fun f hf => ?_, by simp⟩⟩
  · intro h hh v hv
    by_contra hno
    push Not at hno
    let C' := C.image (Atom.map h)
    have hC'C : C' ⊆ C := by
      intro f hf
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
      exact hh.1 f' hf'
    have hvC' : v ∉ adom (C' : Finset Atom) := by
      rintro ⟨f, hf, hvf⟩
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
      simp only [Atom.map, List.mem_map] at hvf
      obtain ⟨u, hu, rfl⟩ := hvf
      exact hno u ⟨f', hf', hu⟩ rfl
    have hne : C' ≠ C := by
      intro heq
      apply hvC'
      rw [heq]; exact hv
    have hlt : C'.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC'C, hne⟩)
    have hmem : C' ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hC'C.trans hCI, fun x => h (g x), fun f hf => ?_, ?_⟩
      · have := Finset.mem_image_of_mem (Atom.map h) (hg1 f hf)
        have e : Atom.map h (Atom.map g f) = Atom.map (fun x => h (g x)) f := by
          simp [Atom.map, List.map_map, Function.comp_def]
        rw [e] at this; exact this
      · have : List.map (fun x => h (g x)) a = List.map h (List.map g a) := by
          simp [List.map_map, Function.comp_def]
        rw [this, hg2, hh.2]
    exact absurd (hmin C' hmem) (not_le.mpr hlt)
  · simpa [Atom.map] using hCI hf

/-- A permutation sending one repetition-free list onto another of the same length. -/
theorem exists_perm_map {xs ys : List ℕ} (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : xs.length = ys.length) : ∃ ρ : Equiv.Perm ℕ, xs.map ρ = ys := by
  classical
  let f : ℕ → ℕ := fun n => ys.getD (xs.idxOf n) 0
  have hf : ∀ i (h : i < xs.length), f xs[i] = ys[i]'(hl ▸ h) := by
    intro i h
    simp only [f, hx.idxOf_getElem]
    rw [List.getD_eq_getElem]
  have hinj : Set.InjOn f (xs.toFinset : Set ℕ) := by
    intro n hn m hm hnm
    simp only [Finset.mem_coe, List.mem_toFinset] at hn hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [hf i hi, hf j hj] at hnm
    have := (hy.getElem_inj_iff).mp hnm
    subst this; rfl
  obtain ⟨π, hπ⟩ := Spec.exists_perm_extend f _ hinj
  refine ⟨π, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [hπ _ (List.mem_toFinset.mpr (List.getElem_mem _)), hf]

/-- Edit distances between candidates are finite. -/
theorem exists_editDistLE {q q' : CQ} (hx : q.head.Nodup) (hy : q'.head.Nodup)
    (hl : q'.head.length = q.head.length) : ∃ n, EditDistLE q q' n := by
  obtain ⟨C₁, h₁⟩ := exists_isCoreOf q.canon q.head
  obtain ⟨C₂, h₂⟩ := exists_isCoreOf q'.canon q'.head
  obtain ⟨ρ, hρ⟩ := exists_perm_map hy hx hl
  exact ⟨_, C₁, C₂, ρ, h₁, h₂, hρ, le_rfl⟩

theorem EditDistLE.mono {q q' : CQ} {n m : ℕ} (h : EditDistLE q q' n) (hnm : n ≤ m) :
    EditDistLE q q' m := by
  obtain ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩ := h
  exact ⟨C₁, C₂, ρ, h1, h2, h3, h4.trans hnm⟩

/-- **Repair existence is fitting existence** (Theorem 5.17, proof of points 1–3). -/
theorem isYes_iff (inst : Instance) :
    IsYes inst ↔ inst.WellFormed ∧ ∃ q', inst.IsCandidate q' ∧ q'.Fits inst := by
  classical
  constructor
  · rintro ⟨hwf, q', hc, hf, -⟩
    exact ⟨hwf, q', hc, hf⟩
  · rintro ⟨hwf, q₀, hc₀, hf₀⟩
    have hq := hwf.2.1
    have hex : ∃ n, ∃ q', inst.IsCandidate q' ∧ q'.Fits inst ∧ EditDistLE inst.query q' n := by
      obtain ⟨n, hn⟩ := exists_editDistLE hq.2.1 hc₀.2.1 hc₀.1
      exact ⟨n, q₀, hc₀, hf₀, hn⟩
    obtain ⟨q', hc', hf', hd'⟩ := Nat.find_spec hex
    refine ⟨hwf, q', hc', hf', ?_⟩
    rintro ⟨q'', hc'', hf'', -, hnot⟩
    apply hnot
    intro m hm
    exact EditDistLE.mono hd' (Nat.find_min' hex ⟨q'', hc'', hf'', hm⟩)

end Proof
