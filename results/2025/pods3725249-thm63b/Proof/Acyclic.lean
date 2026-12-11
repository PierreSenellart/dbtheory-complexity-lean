import Proof.Count

set_option linter.unusedSectionVars false

namespace ProofHam
open Problem

/-- The index of an atom of the path query, read off its first variable. -/
def atmIdx (a : Atom) : ℕ :=
  match a.args with
  | .var x :: _ => Nat.log 2 x
  | _ => 0

theorem atmIdx_atm (i : ℕ) : atmIdx (atm i) = i := by
  simp [atmIdx, atm, Nat.log_pow]

/-- The index of an atom vertex. -/
def phiV (n : ℕ) (a : AtomVertex (qry n)) : Fin n :=
  ⟨atmIdx a.1, by
    obtain ⟨i, hi, h⟩ := mem_atoms_qry.1 a.2
    rw [h, atmIdx_atm]; exact hi⟩

theorem phiV_val {n : ℕ} (a : AtomVertex (qry n)) {i : ℕ} (h : a.1 = atm i) :
    (phiV n a).1 = i := by
  simp [phiV, h, atmIdx_atm]

theorem phiV_bij (n : ℕ) : Function.Bijective (phiV n) := by
  constructor
  · intro a b hab
    obtain ⟨i, -, hi⟩ := mem_atoms_qry.1 a.2
    obtain ⟨j, -, hj⟩ := mem_atoms_qry.1 b.2
    have := congrArg Fin.val hab
    rw [phiV_val a hi, phiV_val b hj] at this
    exact Subtype.ext (hi.trans (this ▸ hj.symm))
  · intro i
    exact ⟨⟨atm i, mem_atoms_qry.2 ⟨i, i.2, rfl⟩⟩, Fin.ext (phiV_val _ rfl)⟩

/-- Atom vertices are indexed by `Fin n`. -/
noncomputable def eV (n : ℕ) : AtomVertex (qry n) ≃ Fin n := Equiv.ofBijective _ (phiV_bij n)

theorem pow_two_cases {i j : ℕ} (h : 2 ^ i = 2 ^ j) : i = j :=
  Nat.pow_right_injective (le_refl 2) h

/-- **The path query is acyclic.** -/
theorem isAcyclic_qry {n : ℕ} (hn : 0 < n) : IsAcyclic (qry n) := by
  let G := (SimpleGraph.pathGraph n).comap (eV n)
  have hT : G.IsTree :=
    (SimpleGraph.Iso.comap (eV n) (SimpleGraph.pathGraph n)).isTree_iff.2
      (SimpleGraph.isTree_pathGraph.2 (by omega))
  refine ⟨G, hT, fun α α' β p hp hβ x hx => ?_⟩
  obtain ⟨i, -, hα⟩ := mem_atoms_qry.1 α.2
  obtain ⟨j, -, hα'⟩ := mem_atoms_qry.1 α'.2
  have hx' := hx
  rw [Finset.mem_inter, hα, hα', atm_vars, atm_vars] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  have hcase : i = j ∨ i + 1 = j ∨ j + 1 = i := by
    rcases hx' with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> have := pow_two_cases h2 <;> omega
  rcases hcase with rfl | h | h
  · have : α = α' := Subtype.ext (hα.trans hα'.symm)
    subst this
    rw [(SimpleGraph.Walk.isPath_iff_nil.1 hp).eq_nil] at hβ
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hβ
    subst hβ
    exact (Finset.mem_inter.1 hx).1
  all_goals
    have hadj : G.Adj α α' := by
      simp only [G, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj, eV,
        Equiv.ofBijective_apply, phiV_val α hα, phiV_val α' hα']
      omega
    have hpq : (⟨p, hp⟩ : G.Path α α') = SimpleGraph.Path.singleton hadj :=
      (hT.isAcyclic.subsingleton_path α α').elim _ _
    have hs := congrArg (fun q : G.Path α α' => q.1.support) hpq
    simp only [SimpleGraph.Path.singleton, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil] at hs
    rw [hs] at hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl
    · exact (Finset.mem_inter.1 hx).1
    · exact (Finset.mem_inter.1 hx).2

theorem overCommonSchema_qry {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (c : A → ℕ)
    (R : A → A → Prop) [DecidableRel R] : OverCommonSchema (qry n) (dbOf c R) := by
  have h : ∀ s ∈ usedSignatures (qry n) (dbOf c R), s = (0, 2) := by
    intro s hs
    simp only [usedSignatures, Finset.mem_union, Finset.mem_image, mem_atoms_qry, dbOf,
      Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, ⟨i, -, rfl⟩, rfl⟩ | ⟨f, ⟨p, -, rfl⟩, rfl⟩ <;> rfl
  exact ⟨fun s hs => by rw [h s hs]; norm_num, fun s hs s' hs' _ => by rw [h s hs, h s' hs']⟩

end ProofHam
