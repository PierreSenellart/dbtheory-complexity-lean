import Proof.Ham

/-! # The query is acyclic: a path decomposition of width 1 -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem

/-! ## General facts on `ρ*` -/

theorem mem_vars {q : CQ} {x : ℕ} : x ∈ q.vars ↔ ∃ a ∈ q.body, x ∈ a.vars := by
  simp [CQ.vars]

theorem one_le_of_mem_coverWeights {q : CQ} {B : Finset ℕ} (hB : B.Nonempty) {r : ℝ}
    (hr : r ∈ coverWeights q B) : 1 ≤ r := by
  obtain ⟨γ, hγ0, hγ, rfl⟩ := hr
  obtain ⟨x, hx⟩ := hB
  calc (1 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i => x ∈ (q.body.get i).vars), γ i := hγ x hx
    _ ≤ ∑ i, γ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => hγ0 i)

theorem coverWeights_nonempty {q : CQ} {B : Finset ℕ} (hB : B ⊆ q.vars) :
    (coverWeights q B).Nonempty := by
  refine ⟨_, fun _ => 1, fun _ => zero_le_one, fun x hx => ?_, rfl⟩
  obtain ⟨a, ha, hxa⟩ := mem_vars.mp (hB hx)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  calc (1 : ℝ) = ∑ j ∈ ({i} : Finset _), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by simpa using hxa) (fun _ _ _ => zero_le_one)

theorem one_le_rhoStar {q : CQ} {B : Finset ℕ} (hB : B.Nonempty) (hBv : B ⊆ q.vars) :
    1 ≤ rhoStar q B :=
  le_csInf (coverWeights_nonempty hBv) fun _ hr => one_le_of_mem_coverWeights hB hr

theorem one_mem_coverWeights {q : CQ} {B : Finset ℕ} {a : Atom} (ha : a ∈ q.body)
    (hB : ∀ x ∈ B, x ∈ a.vars) : (1 : ℝ) ∈ coverWeights q B := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, fun x hx => ?_,
    by simp⟩
  rw [Finset.sum_ite_eq']
  have := hB x hx
  simp only [List.get_eq_getElem] at this
  simp [this]

theorem rhoStar_eq_one {q : CQ} {B : Finset ℕ} (hB : B.Nonempty) {a : Atom} (ha : a ∈ q.body)
    (hBa : ∀ x ∈ B, x ∈ a.vars) : rhoStar q B = 1 :=
  IsLeast.csInf_eq ⟨one_mem_coverWeights ha hBa, fun _ hr => one_le_of_mem_coverWeights hB hr⟩

theorem one_le_width {q : CQ} (td : TreeDecomp q) (a : Atom) (ha : a ∈ q.body)
    (hne : a.vars ≠ []) : 1 ≤ td.width := by
  obtain ⟨v, hv⟩ := td.covers a ha
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 : 1 ≤ rhoStar q (td.bag v) := one_le_rhoStar ⟨x, hv x hx⟩ (td.bag_sub v)
  exact h1.trans (le_ciSup (f := fun v => rhoStar q (td.bag v)) (Set.finite_range _).bddAbove v)

/-! ## The path decomposition -/

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A]

/-- The bags: `{x_v, x_{v+1}}`, the last one being `{x_max, y}`. -/
noncomputable def bagI (k : Fin (Fintype.card A)) : Finset ℕ :=
  {val (enum A k), valS (enum A k)}

theorem E_mem_body (v : A) : (⟨0, [val v, valS v]⟩ : Atom) ∈ bodyI A :=
  (mem_bodyI _).mpr (Or.inr (Or.inl ⟨v, rfl⟩))

theorem valS_enum_eq (k : Fin (Fintype.card A)) :
    (∃ j : Fin (Fintype.card A), (j : ℕ) = k + 1 ∧ valS (enum A k) = val (enum A j)) ∨
      ((k : ℕ) + 1 = Fintype.card A ∧ valS (enum A k) = 0) := by
  by_cases hk : (k : ℕ) + 1 < Fintype.card A
  · refine Or.inl ⟨⟨k + 1, hk⟩, rfl, valS_of_succ ?_⟩
    rw [isSucc_enum]
  · refine Or.inr ⟨by have := k.2; omega, valS_of_max ?_⟩
    rw [noSucc_iff]
    simp only [OrderIso.symm_apply_apply]
    have := k.2
    omega

theorem mem_bagI (x : ℕ) (k : Fin (Fintype.card A)) :
    x ∈ bagI k ↔ x = val (enum A k) ∨ x = valS (enum A k) := by
  simp [bagI]

theorem connected_induce {N : ℕ} (S : Set (Fin N)) (i : Fin N) (hi : i ∈ S)
    (hS : ∀ k ∈ S, k = i ∨ (k : ℕ) + 1 = i) :
    ((SimpleGraph.pathGraph N).induce S).Connected := by
  have : Nonempty S := ⟨⟨i, hi⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu := hS u u.2
  have hv := hS v v.2
  by_cases huv : u = v
  · rw [huv]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    have : (u : Fin N) ≠ v := fun h => huv (Subtype.ext h)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) this
    · right; rw [hu]; exact hv
    · left; rw [hv]; exact hu
    · exact absurd (Fin.ext (by omega)) this

theorem card_pos' : 0 < Fintype.card A := Fintype.card_pos

/-- The last index. -/
noncomputable def lastI (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] :
    Fin (Fintype.card A) := ⟨Fintype.card A - 1, by have := card_pos' (A := A); omega⟩

theorem valS_last : valS (enum A (lastI A)) = 0 := by
  rcases valS_enum_eq (lastI A) with ⟨j, hj, -⟩ | ⟨-, h⟩
  · have := j.2
    simp only [lastI] at hj
    have := card_pos' (A := A)
    omega
  · exact h

theorem enum_zero : enum A ⟨0, card_pos'⟩ = bot A := by
  apply (enum A).symm.injective
  apply Fin.ext
  rw [OrderIso.symm_apply_apply, enum_symm_bot]

theorem vars_cases {x : ℕ} (hx : x ∈ (queryI A).vars) : (∃ a : A, x = val a) ∨ x = 0 := by
  obtain ⟨a, ha, hxa⟩ := mem_vars.mp hx
  have hvS : ∀ v : A, (∃ a : A, valS v = val a) ∨ valS v = 0 := by
    intro v
    rcases valS_enum_eq ((enum A).symm v) with ⟨j, -, h⟩ | ⟨-, h⟩
    · rw [OrderIso.apply_symm_apply] at h
      exact Or.inl ⟨_, h⟩
    · rw [OrderIso.apply_symm_apply] at h
      exact Or.inr h
  rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa
  · exact Or.inl ⟨_, hxa⟩
  · rcases hxa with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact hvS v
  · exact Or.inr hxa
  · exact Or.inl ⟨_, hxa⟩

theorem connected_val (a : A) :
    ((SimpleGraph.pathGraph (Fintype.card A)).induce {k | val a ∈ bagI k}).Connected := by
  apply connected_induce _ ((enum A).symm a)
  · show val a ∈ bagI _
    rw [mem_bagI]
    simp
  · intro k hk
    have hk' : val a ∈ bagI k := hk
    rw [mem_bagI] at hk'
    rcases hk' with h | h
    · left
      rw [val_injective h]
      simp
    · right
      rcases valS_enum_eq k with ⟨j, hj, hj'⟩ | ⟨-, h'⟩
      · rw [hj', ] at h
        rw [val_injective h]
        simp [hj]
      · exact absurd (h.trans h') (val_ne_zero a)

theorem connected_zero :
    ((SimpleGraph.pathGraph (Fintype.card A)).induce {k | (0 : ℕ) ∈ bagI k}).Connected := by
  apply connected_induce _ (lastI A)
  · show 0 ∈ bagI _
    rw [mem_bagI, valS_last]
    simp
  · intro k hk
    have hk' : 0 ∈ bagI k := hk
    rw [mem_bagI] at hk'
    rcases hk' with h | h
    · exact absurd h.symm (val_ne_zero _)
    · left
      rcases valS_enum_eq k with ⟨j, -, hj'⟩ | ⟨hk, -⟩
      · exact absurd (h.trans hj').symm (val_ne_zero _)
      · apply Fin.ext
        simp only [lastI]
        omega

/-- The path decomposition of the query. -/
noncomputable def tdI : TreeDecomp (queryI A) where
  n := Fintype.card A
  T := SimpleGraph.pathGraph (Fintype.card A)
  isTree := SimpleGraph.isTree_pathGraph.mpr Fintype.card_ne_zero
  bag := bagI
  bag_sub k := by
    intro x hx
    rw [mem_vars]
    refine ⟨_, E_mem_body (enum A k), ?_⟩
    rw [mem_bagI] at hx
    rcases hx with rfl | rfl <;> simp
  connected x hx := by
    rcases vars_cases hx with ⟨a, rfl⟩ | rfl
    · exact connected_val a
    · exact connected_zero
  covers a ha := by
    rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
    · refine ⟨⟨0, card_pos'⟩, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx, mem_bagI, enum_zero]
      simp
    · refine ⟨(enum A).symm v, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [mem_bagI, OrderIso.apply_symm_apply]
      exact hx
    · refine ⟨lastI A, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx, mem_bagI, valS_last]
      simp
    · refine ⟨(enum A).symm v, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [mem_bagI, OrderIso.apply_symm_apply]
      exact Or.inl hx

theorem width_tdI : (tdI (A := A)).width = 1 := by
  have h : ∀ k, rhoStar (queryI A) (bagI k) = 1 := fun k =>
    rhoStar_eq_one ⟨val (enum A k), by simp [bagI]⟩ (E_mem_body (enum A k))
      (fun x hx => by rw [mem_bagI] at hx; rcases hx with rfl | rfl <;> simp)
  have : Nonempty (Fin (Fintype.card A)) := ⟨⟨0, card_pos'⟩⟩
  unfold TreeDecomp.width
  simp only [tdI, h, ciSup_const]

theorem isACQ_queryI : IsACQ (queryI A) := by
  unfold IsACQ fhw
  refine IsLeast.csInf_eq ⟨⟨tdI, width_tdI⟩, ?_⟩
  rintro w ⟨td, rfl⟩
  exact one_le_width td _ ((mem_bodyI _).mpr (Or.inl rfl)) (by simp)

end Proof
