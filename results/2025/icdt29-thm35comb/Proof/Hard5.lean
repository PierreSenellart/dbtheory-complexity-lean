import Proof.Hard4

/-!
# Hardness, part 5: reachable target states give derivations; the instance's answer
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

/-- The substitution holding the bits of the current state, next state and valuation. -/
noncomputable def thetaOf (S T V : A → Prop) (n : ℕ) : List ℕ :=
  if n = 0 then [0] else
  if h : ∃ e, sV e = n then bw S h.choose else
  if h : ∃ e, tV e = n then bw T h.choose else
  if h : ∃ e, vV e = n then bw V h.choose else []

section Theta

variable (S T V : A → Prop)

theorem sV_ne0 (e : A) : sV e ≠ 0 := by have := nm_ge 1 e; unfold sV; omega
theorem tV_ne0 (e : A) : tV e ≠ 0 := by have := nm_ge 2 e; unfold tV; omega
theorem vV_ne0 (e : A) : vV e ≠ 0 := by have := nm_ge 3 e; unfold vV; omega

theorem thetaOf_zero : thetaOf S T V 0 = [0] := by simp [thetaOf]

theorem thetaOf_sV (e : A) : thetaOf S T V (sV e) = bw S e := by
  have hex : ∃ e', sV e' = sV e := ⟨e, rfl⟩
  unfold thetaOf
  rw [if_neg (sV_ne0 e), dif_pos hex]
  have := (nm_inj (by omega) (by omega) hex.choose_spec).2
  rw [this]

theorem thetaOf_tV (e : A) : thetaOf S T V (tV e) = bw T e := by
  have hex : ∃ e', tV e' = tV e := ⟨e, rfl⟩
  have hns : ¬ ∃ e', sV e' = tV e := fun ⟨e', h⟩ =>
    absurd (nm_inj (by omega) (by omega) h).1 (by omega)
  unfold thetaOf
  rw [if_neg (tV_ne0 e), dif_neg hns, dif_pos hex]
  have := (nm_inj (by omega) (by omega) hex.choose_spec).2
  rw [this]

theorem thetaOf_vV (e : A) : thetaOf S T V (vV e) = bw V e := by
  have hex : ∃ e', vV e' = vV e := ⟨e, rfl⟩
  have hns : ¬ ∃ e', sV e' = vV e := fun ⟨e', h⟩ =>
    absurd (nm_inj (by omega) (by omega) h).1 (by omega)
  have hnt : ¬ ∃ e', tV e' = vV e := fun ⟨e', h⟩ =>
    absurd (nm_inj (by omega) (by omega) h).1 (by omega)
  unfold thetaOf
  rw [if_neg (vV_ne0 e), dif_neg hns, dif_neg hnt, dif_pos hex]
  have := (nm_inj (by omega) (by omega) hex.choose_spec).2
  rw [this]

theorem bw_factor (ν : A → Prop) (e : A) : bw ν e <:+: [0] := by
  unfold bw; split
  · exact List.infix_refl _
  · exact List.nil_infix

theorem thetaOf_factor (n : ℕ) : thetaOf S T V n <:+: [0] := by
  unfold thetaOf
  split
  · exact List.infix_refl _
  · split
    · exact bw_factor _ _
    · split
      · exact bw_factor _ _
      · split
        · exact bw_factor _ _
        · exact List.nil_infix

end Theta

theorem eq_readAtoms {x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ readAtoms A) :
    ∃ y : A, StateP y ∧ x = vV y ∧ α = [.var (sV y)] := by
  simp only [readAtoms, List.mem_map, List.mem_filter, decide_eq_true_eq, Atom.eq.injEq] at h
  obtain ⟨y, ⟨-, hy⟩, h1, h2⟩ := h
  exact ⟨y, hy, h1.symm, h2.symm⟩

theorem eq_writeAtoms {x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ writeAtoms A) :
    ∃ y z : A, StateP y ∧ NextP y z ∧ x = vV z ∧ α = [.var (tV y)] := by
  simp only [writeAtoms, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Atom.eq.injEq] at h
  obtain ⟨y, -, z, ⟨-, hy, hz⟩, h1, h2⟩ := h
  exact ⟨y, z, hy, hz, h1.symm, h2.symm⟩

theorem eq_selfAtoms {f : A → ℕ} {x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ selfAtoms A f) :
    ∃ e : A, x = f e ∧ α = [.var (f e)] := by
  simp only [selfAtoms, List.mem_map, Atom.eq.injEq] at h
  obtain ⟨e, -, h1, h2⟩ := h
  exact ⟨e, h1.symm, h2.symm⟩

theorem eq_clAtoms {P : A → Prop} {x : ℕ} {α : Pattern} : Atom.eq x α ∉ clAtoms A P := by
  simp [clAtoms]

theorem map_vV (S T V : A → Prop) : (els A).map (thetaOf S T V ∘ vV) = tup V := by
  unfold tup; exact List.map_congr_left fun e _ => thetaOf_vV S T V e

theorem map_sV (S T V : A → Prop) : (els A).map (thetaOf S T V ∘ sV) = tup S := by
  unfold tup; exact List.map_congr_left fun e _ => thetaOf_sV S T V e

theorem map_tV (S T V : A → Prop) : (els A).map (thetaOf S T V ∘ tV) = tup T := by
  unfold tup; exact List.map_congr_left fun e _ => thetaOf_tV S T V e

theorem self_ok (S T V : A → Prop) {f : A → ℕ} {x : ℕ} {α : Pattern}
    (h : Atom.eq x α ∈ selfAtoms A f) :
    thetaOf S T V x = applySubst (thetaOf S T V) α ∧ thetaOf S T V x <:+: [0] ∧
      applySubst (thetaOf S T V) α <:+: [0] := by
  obtain ⟨e, rfl, rfl⟩ := eq_selfAtoms h
  rw [applySubst_var1]
  exact ⟨rfl, thetaOf_factor _ _ _ _, thetaOf_factor _ _ _ _⟩

theorem clause_derives {c : A} {ν : A → Prop} (h : ClauseOK c ν) :
    Derives (prog A) [0] (cR c) (tup ν) := by
  obtain ⟨x, hx⟩ := h
  rcases hx with ⟨hp, hν⟩ | ⟨hn, hν⟩
  · have hmem : (⟨cR c, (els A).map vV, [.eq (vV x) [.term 0] ] ++ selfAtoms A vV⟩ : Rule) ∈
        (prog A).rules := mem_rules.mpr (Or.inr (Or.inr (Or.inr (Or.inl
          (mem_litRules.mpr ⟨c, x, hp, rfl⟩)))))
    have := Derives.rule _ (thetaOf ν ν ν) hmem (thetaOf_zero _ _ _)
      (fun y _ => thetaOf_factor _ _ _ _) (fun y α hy => ?_) (fun R ys hR => ?_) (fun R ys hR => ?_)
    · simpa [List.map_map, map_vV] using this
    · simp only [List.mem_append, List.mem_singleton, Atom.eq.injEq] at hy
      rcases hy with ⟨rfl, rfl⟩ | hy
      · rw [thetaOf_vV, bw_eq_one.mpr hν]
        exact ⟨by simp [applySubst], List.infix_refl _, by simp [applySubst]⟩
      · exact self_ok _ _ _ hy
    · simp only [List.mem_append, List.mem_singleton] at hR
      rcases hR with hR | hR
      · cases hR
      · exact absurd hR rel_selfAtoms
    · simp only [List.mem_append, List.mem_singleton] at hR
      rcases hR with hR | hR
      · cases hR
      · exact absurd hR rel_selfAtoms
  · have hmem : (⟨cR c, (els A).map vV, [.eq (vV x) [] ] ++ selfAtoms A vV⟩ : Rule) ∈
        (prog A).rules := mem_rules.mpr (Or.inr (Or.inr (Or.inr (Or.inr
          (mem_litRules.mpr ⟨c, x, hn, rfl⟩)))))
    have := Derives.rule _ (thetaOf ν ν ν) hmem (thetaOf_zero _ _ _)
      (fun y _ => thetaOf_factor _ _ _ _) (fun y α hy => ?_) (fun R ys hR => ?_) (fun R ys hR => ?_)
    · simpa [List.map_map, map_vV] using this
    · simp only [List.mem_append, List.mem_singleton, Atom.eq.injEq] at hy
      rcases hy with ⟨rfl, rfl⟩ | hy
      · rw [thetaOf_vV, bw_eq_nil.mpr hν]
        exact ⟨by simp [applySubst], List.nil_infix, by simp [applySubst]⟩
      · exact self_ok _ _ _ hy
    · simp only [List.mem_append, List.mem_singleton] at hR
      rcases hR with hR | hR
      · cases hR
      · exact absurd hR rel_selfAtoms
    · simp only [List.mem_append, List.mem_singleton] at hR
      rcases hR with hR | hR
      · cases hR
      · exact absurd hR rel_selfAtoms

theorem clAtoms_derive {P : A → Prop} {ν : A → Prop} (S T : A → Prop)
    (h : ∀ c, P c → ClauseOK c ν) {R : ℕ} {ys : List ℕ} (hR : Atom.rel R ys ∈ clAtoms A P) :
    Derives (prog A) [0] R (ys.map (thetaOf S T ν)) := by
  obtain ⟨c, hc, rfl, rfl⟩ := rel_clAtoms.mp hR
  rw [List.map_map, map_vV]
  exact clause_derives (h c hc)

theorem read_ok {S T V : A → Prop} (hr : ∀ x, StateP x → (V x ↔ S x)) {x : ℕ} {α : Pattern}
    (h : Atom.eq x α ∈ readAtoms A) :
    thetaOf S T V x = applySubst (thetaOf S T V) α ∧ thetaOf S T V x <:+: [0] ∧
      applySubst (thetaOf S T V) α <:+: [0] := by
  obtain ⟨y, hy, rfl, rfl⟩ := eq_readAtoms h
  rw [applySubst_var1, thetaOf_vV, thetaOf_sV]
  refine ⟨?_, bw_factor _ _, bw_factor _ _⟩
  unfold bw; simp [hr y hy]

end FCD
