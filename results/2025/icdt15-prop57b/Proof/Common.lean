import Spec

/-!
# Generic facts about cores and the edit distance

* `Proof.isCoreOf_eq`: the only core of a data example that is itself a core is the
  example itself;
* `Proof.editDistCandidates_of_core`: when both queries are cores, the candidate values
  of the edit distance are the sizes `|I_{q₁} ⊕ ρ(I_{q₂})|`;
* `Proof.card_symmDiff_le_iff`: the counting step of the paper's reduction.
-/

namespace Proof

open Problem

theorem rename_args (h : ℕ → ℕ) (α : Atom) : (α.rename h).args = α.args.map h := rfl
theorem rename_rel (h : ℕ → ℕ) (α : Atom) : (α.rename h).rel = α.rel := rfl

theorem list_map_injOn {f : ℕ → ℕ} {s : Set ℕ} (hf : Set.InjOn f s) :
    ∀ (l l' : List ℕ), (∀ x ∈ l, x ∈ s) → (∀ x ∈ l', x ∈ s) → l.map f = l'.map f → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l, y :: l', h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf (h1 x (by simp)) (h2 y (by simp)) h.1,
      list_map_injOn hf l l' (fun z hz => h1 z (by simp [hz]))
        (fun z hz => h2 z (by simp [hz])) h.2]

theorem adom_finite (I : Finset Atom) : (adom I).Finite := by
  have : adom I = ⋃ α ∈ I, {v | v ∈ α.args} := by
    ext v; simp [adom]
  rw [this]
  exact Set.Finite.biUnion I.finite_toSet fun α _ => (List.finite_toSet α.args)

/-- A core of an example that is itself a core is the whole example. -/
theorem isCoreOf_eq {C I : Finset Atom} {a : List ℕ} (hI : IsCoreExample I a)
    (hC : IsCoreOf C I a) : C = I := by
  obtain ⟨hsub, -, h, hh1, hh2⟩ := hC
  have hhI : IsHom h I a I a := ⟨fun α hα => hsub (hh1 α hα), hh2⟩
  have hsurj : Set.SurjOn h (adom I) (adom I) := fun v hv => by
    obtain ⟨u, hu, e⟩ := hI h hhI v hv
    exact ⟨u, hu, e⟩
  have hmaps : Set.MapsTo h (adom I) (adom I) := by
    rintro v ⟨α, hα, hv⟩
    exact ⟨α.rename h, hsub (hh1 α hα), by rw [rename_args]; exact List.mem_map_of_mem hv⟩
  have hinj : Set.InjOn h (adom I) :=
    ((adom_finite I).surjOn_iff_bijOn_of_mapsTo hmaps).mp hsurj |>.injOn
  have hrinj : Set.InjOn (Atom.rename h) (I : Set Atom) := by
    intro α hα β hβ e
    have e1 := congrArg Atom.rel e
    have e2 := congrArg Atom.args e
    simp only [rename_rel, rename_args] at e1 e2
    have := list_map_injOn hinj α.args β.args (fun x hx => ⟨α, hα, hx⟩)
      (fun x hx => ⟨β, hβ, hx⟩) e2
    cases α; cases β; simp_all
  have hcard : I.card ≤ C.card := by
    rw [← Finset.card_image_of_injOn hrinj]
    exact Finset.card_le_card fun β hβ => by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
      exact hh1 α hα
  exact Finset.eq_of_subset_of_card_le hsub hcard

theorem isCoreOf_self {I : Finset Atom} {a : List ℕ} (hI : IsCoreExample I a) :
    IsCoreOf I I a :=
  ⟨subset_rfl, hI, id, fun α hα => by
    have : α.rename id = α := by cases α; simp [Atom.rename]
    rwa [this], by simp⟩

/-- When both queries are cores, the candidates for the edit distance are the sizes of
the symmetric differences of their canonical instances, up to admissible renamings. -/
theorem editDistCandidates_of_core {q1 q2 : CQ} (h1 : q1.IsCore) (h2 : q2.IsCore) :
    editDistCandidates q1 q2 = {d | ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧
      d = (symmDiffFacts q1.canonicalInstance
        (q2.canonicalInstance.image (Atom.rename ρ))).card} := by
  ext d
  constructor
  · rintro ⟨C1, C2, hC1, hC2, ρ, hρ, rfl⟩
    rw [isCoreOf_eq h1 hC1, isCoreOf_eq h2 hC2]
    exact ⟨ρ, hρ, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨_, _, isCoreOf_self h1, isCoreOf_self h2, ρ, hρ, rfl⟩

/-- Under the core promise, `edit-dist ≤ n` iff some admissible renaming gives a
symmetric difference of size at most `n`. -/
theorem editDist_le_iff_of_core {q1 q2 : CQ} (h1 : q1.IsCore) (h2 : q2.IsCore)
    (hne : ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head) (n : ℕ) :
    editDist q1 q2 ≤ n ↔ ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧
      (symmDiffFacts q1.canonicalInstance
        (q2.canonicalInstance.image (Atom.rename ρ))).card ≤ n := by
  unfold editDist
  rw [editDistCandidates_of_core h1 h2]
  constructor
  · intro h
    obtain ⟨ρ0, hρ0⟩ := hne
    have hnon : ({d | ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧
        d = (symmDiffFacts q1.canonicalInstance
          (q2.canonicalInstance.image (Atom.rename ρ))).card} : Set ℕ).Nonempty :=
      ⟨_, ρ0, hρ0, rfl⟩
    obtain ⟨ρ, hρ, hd⟩ := Nat.sInf_mem hnon
    exact ⟨ρ, hρ, by rw [← hd]; exact h⟩
  · rintro ⟨ρ, hρ, hle⟩
    refine (Nat.sInf_le ?_).trans hle
    exact ⟨ρ, hρ, rfl⟩

theorem rename_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (Atom.rename f) := by
  intro α β e
  have e1 := congrArg Atom.rel e
  have e2 := congrArg Atom.args e
  simp only [rename_rel, rename_args] at e1 e2
  have := List.map_injective_iff.mpr hf e2
  cases α; cases β; simp_all

theorem card_symmDiff (X Y : Finset Atom) :
    (symmDiffFacts X Y).card = (X \ Y).card + (Y \ X).card :=
  Finset.card_union_of_disjoint disjoint_sdiff_sdiff

/-- The counting step: if `n + |I₁| = |I₂|`, the symmetric difference has size at most
`n` exactly when `I₁ ⊆ ρ(I₂)`. -/
theorem card_symmDiff_le_iff (I1 I2 : Finset Atom) (ρ : Equiv.Perm ℕ) (n : ℕ)
    (hn : n + I1.card = I2.card) :
    (symmDiffFacts I1 (I2.image (Atom.rename ρ))).card ≤ n ↔
      I1 ⊆ I2.image (Atom.rename ρ) := by
  set J := I2.image (Atom.rename ρ)
  have hJ : J.card = I2.card := Finset.card_image_of_injective _ (rename_injective ρ.injective)
  rw [card_symmDiff]
  have a1 := Finset.card_sdiff_add_card_inter I1 J
  have a2 := Finset.card_sdiff_add_card_inter J I1
  rw [Finset.inter_comm] at a2
  rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
  omega

end Proof
