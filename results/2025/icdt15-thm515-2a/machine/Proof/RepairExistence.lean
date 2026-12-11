import Problem

/-!
# Repair existence coincides with fitting existence

The first step of the paper's proof of Theorem 5.17(1) (full version; Theorem 5.15(2) of the
conference version): a ⪯^edit-dist-repair for `(q, E)` exists iff some CQ of the query language
fits `E` (Theorem 5.9(1)). Here this is proved for the formalization of `Problem.lean`.
-/

namespace Problem

open Classical

/-- Every finite example has a core (a minimal-size retract). -/
theorem exists_isCoreOf (I : Finset Atom) (a : List ℕ) : ∃ C, IsCoreOf C I a := by
  let S := I.powerset.filter (fun C => HomTo I a C a)
  have hS : S.Nonempty := ⟨I, by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, subset_refl, true_and]
    exact ⟨id, fun f hf => by simpa [Atom.map] using hf, by simp⟩⟩
  obtain ⟨C, hC, hmin⟩ := S.exists_min_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCI, g, hg1, hg2⟩ := hC
  refine ⟨C, hCI, ?_, ⟨g, hg1, hg2⟩, ⟨id, fun f hf => by simpa [Atom.map] using hCI hf, by simp⟩⟩
  intro h ⟨hh1, hh2⟩ v hv
  set C' := C.image (Atom.map h)
  have hC'C : C' ⊆ C := by
    intro f hf
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact hh1 f' hf'
  have hC'S : C' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hC'C.trans hCI, h ∘ g, fun f hf => ?_, ?_⟩
    · have : (f.map g).map h = f.map (h ∘ g) := by simp [Atom.map, List.map_map]
      rw [← this]
      exact Finset.mem_image.mpr ⟨_, hg1 f hf, rfl⟩
    · rw [← List.map_map, hg2, hh2]
  have hcard := hmin C' hC'S
  have hEq : C' = C := Finset.eq_of_subset_of_card_le hC'C hcard
  obtain ⟨f, hf, hvf⟩ := hv
  rw [← hEq] at hf
  obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
  simp only [Atom.map, List.mem_map] at hvf
  obtain ⟨u, hu, rfl⟩ := hvf
  exact ⟨u, ⟨f', hf', hu⟩, rfl⟩

/-- Two repetition-free lists of the same length are related by a permutation of `ℕ`. -/
theorem exists_perm_map_eq : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
    l₁.length = l₂.length → ∃ ρ : Equiv.Perm ℕ, l₁.map ρ = l₂
  | [], [], _, _, _ => ⟨1, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, h₁, h₂, h => by
    rw [List.nodup_cons] at h₁ h₂
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq xs ys h₁.2 h₂.2 (by simpa using h)
    refine ⟨Equiv.swap (σ x) y * σ, ?_⟩
    simp only [List.map_cons, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      List.cons.injEq, true_and]
    rw [← hσ]
    refine List.map_congr_left fun z hz => ?_
    have hzx : z ≠ x := fun e => h₁.1 (e ▸ hz)
    have h1 : σ z ≠ σ x := fun e => hzx (σ.injective e)
    have h2 : σ z ≠ y := fun e => h₂.1 (e ▸ hσ ▸ List.mem_map_of_mem hz)
    simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The edit distance between two CQs with repetition-free answer variables of the same arity
is finite. -/
theorem exists_editDistLE (q₁ q₂ : CQ) (h₁ : q₁.head.Nodup) (h₂ : q₂.head.Nodup)
    (hl : q₁.head.length = q₂.head.length) : ∃ n, EditDistLE q₁ q₂ n := by
  obtain ⟨C₁, hC₁⟩ := exists_isCoreOf q₁.canon q₁.head
  obtain ⟨C₂, hC₂⟩ := exists_isCoreOf q₂.canon q₂.head
  obtain ⟨ρ, hρ⟩ := exists_perm_map_eq q₂.head q₁.head h₂ h₁ hl.symm
  exact ⟨_, C₁, C₂, ρ, hC₁, hC₂, hρ, le_rfl⟩

theorem EditDistLE.mono {q₁ q₂ : CQ} {m n : ℕ} (h : EditDistLE q₁ q₂ m) (hmn : m ≤ n) :
    EditDistLE q₁ q₂ n := by
  obtain ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩ := h
  exact ⟨C₁, C₂, ρ, h1, h2, h3, h4.trans hmn⟩

/-- **Repair existence is fitting existence** (Theorem 5.9(1) and the proof of Theorem 5.17(1)
of the full version): a well-formed annotated CQ has a ⪯^edit-dist-repair iff some query of the
query language fits its examples. -/
theorem isYes_iff (inst : Instance) :
    IsYes inst ↔ inst.WellFormed ∧ ∃ q', inst.IsCandidate q' ∧ q'.Fits inst := by
  constructor
  · rintro ⟨hw, q', hc, hf, -⟩
    exact ⟨hw, q', hc, hf⟩
  · rintro ⟨hw, hex⟩
    refine ⟨hw, ?_⟩
    have hq := hw.2.1
    have hS : ∃ n, ∃ q', inst.IsCandidate q' ∧ q'.Fits inst ∧ EditDistLE inst.query q' n := by
      obtain ⟨q', hc, hf⟩ := hex
      obtain ⟨n, hn⟩ := exists_editDistLE inst.query q' hq.2.1 hc.2.1 hc.1.symm
      exact ⟨n, q', hc, hf, hn⟩
    obtain ⟨q', hc, hf, hd⟩ := Nat.find_spec hS
    refine ⟨q', hc, hf, ?_⟩
    rintro ⟨q'', hc'', hf'', -, hnot⟩
    apply hnot
    intro n hn
    exact hd.mono (Nat.find_min' hS ⟨q'', hc'', hf'', hn⟩)

end Problem
