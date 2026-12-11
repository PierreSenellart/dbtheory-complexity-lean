import Problem

/-!
# Answers of a CQ through homomorphisms, and the embedding of two-variable patterns
-/

namespace Problem
namespace CQ

variable (Q : CQ)

theorem varList_nodup : Q.varList.Nodup := Finset.sort_nodup _ _

theorem mem_varList {v : ℕ} : v ∈ Q.varList ↔ v ∈ Q.vars := Finset.mem_sort _

theorem lookup_zip_ofFn {l : List ℕ} (hl : l.Nodup) (g : Fin l.length → ℤ) (i : Fin l.length) :
    (l.zip (List.ofFn g)).lookup (l.get i) = some (g i) := by
  induction l with
  | nil => exact i.elim0
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => simp [List.ofFn_succ]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hne : l.get ⟨i, hi'⟩ ≠ a := by
        intro h; apply hl.1; rw [← h]; exact List.get_mem _ _
      have := ih hl.2 (fun j => g j.succ) ⟨i, hi'⟩
      have hne' : (l.get ⟨i, hi'⟩ == a) = false := by simpa using hne
      simp only [List.get_eq_getElem] at this hne' ⊢
      simp only [List.length_cons, List.getElem_cons_succ, List.ofFn_succ, List.zip_cons_cons,
        List.lookup, hne']
      exact this

theorem assignment_get (g : Fin Q.varList.length → ℤ) (i : Fin Q.varList.length) :
    Q.assignment g (Q.varList.get i) = g i := by
  unfold assignment
  have := lookup_zip_ofFn (varList_nodup Q) g i
  rw [this]
  rfl

theorem assignment_of (h : ℕ → ℤ) {v : ℕ} (hv : v ∈ Q.vars) :
    Q.assignment (fun i => h (Q.varList.get i)) v = h v := by
  obtain ⟨i, hi⟩ := List.get_of_mem ((mem_varList Q).2 hv)
  rw [← hi, assignment_get]

theorem Atom.ground_congr {a : Atom} {h₁ h₂ : ℕ → ℤ} (h : ∀ v ∈ a.vars, h₁ v = h₂ v) :
    a.ground h₁ = a.ground h₂ := by
  unfold Atom.ground
  congr 1
  apply List.map_congr_left
  intro t ht
  cases t with
  | var v =>
    apply h
    unfold Atom.vars
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, ht, rfl⟩
  | const c => rfl

theorem atom_vars_subset {a : Atom} (ha : a ∈ Q.body) : a.vars ⊆ Q.vars := by
  intro v hv
  unfold vars
  rw [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨a, ha, hv⟩

theorem mem_adom_of_ground {D : Finset Fact} {a : Atom} {h : ℕ → ℤ} (hD : a.ground h ∈ D)
    {v : ℕ} (hv : v ∈ a.vars) : h v ∈ adom D := by
  unfold adom
  rw [Finset.mem_biUnion]
  refine ⟨_, hD, ?_⟩
  unfold Atom.ground Atom.vars at *
  rw [List.mem_toFinset, List.mem_filterMap] at hv
  obtain ⟨t, ht, htv⟩ := hv
  cases t with
  | var w =>
    simp only [Term.var?, Option.some.injEq] at htv
    subst htv
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨_, ht, rfl⟩
  | const c => simp [Term.var?] at htv

theorem exists_atom_of_mem_vars (hQ : Q.Safe) {v : ℕ} (hv : v ∈ Q.vars) :
    ∃ a ∈ Q.body, v ∈ a.vars := by
  unfold vars at hv
  rw [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion] at hv
  rcases hv with hv | hv
  · exact hQ v hv
  · exact hv

theorem headImage_congr {h₁ h₂ : ℕ → ℤ} (h : ∀ v ∈ Q.vars, h₁ v = h₂ v) :
    Q.headImage h₁ = Q.headImage h₂ := by
  funext i
  unfold headImage
  apply h
  unfold vars
  rw [Finset.mem_union, List.mem_toFinset]
  exact Or.inl (List.get_mem _ _)

/-- The answers are the images of the head under the homomorphisms. -/
theorem mem_answers_iff (hQ : Q.Safe) (D : Finset Fact) (t : Fin Q.head.length → ℤ) :
    t ∈ Q.answers D ↔ ∃ h : ℕ → ℤ, Q.IsHom D h ∧ Q.headImage h = t := by
  unfold answers
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [Finset.mem_filter] at hg
    exact ⟨_, hg.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨fun i => h (Q.varList.get i), ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · intro i
        have hv : Q.varList.get i ∈ Q.vars := (mem_varList Q).1 (List.get_mem _ _)
        obtain ⟨a, ha, hva⟩ := exists_atom_of_mem_vars Q hQ hv
        exact mem_adom_of_ground (hh a ha) hva
      · intro a ha
        rw [Atom.ground_congr (h₂ := h)]
        · exact hh a ha
        · intro v hv
          exact assignment_of Q h (atom_vars_subset Q ha hv)
    · exact headImage_congr Q fun v hv => assignment_of Q h hv

end CQ
end Problem
