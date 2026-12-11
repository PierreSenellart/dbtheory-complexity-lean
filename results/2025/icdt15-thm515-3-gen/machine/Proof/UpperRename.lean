import Proof.UpperDefs

/-!
# Renaming variables to small numbers
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

/-- A permutation fixing `A` and sending the other elements of `B` below `M + |B|`. -/
theorem exists_perm_small (A B : List ℕ) (M : ℕ) (hM : ∀ a ∈ A, a < M) :
    ∃ σ : Equiv.Perm ℕ, (∀ a ∈ A, σ a = a) ∧ ∀ b ∈ B, σ b ∈ A ∨ σ b < M + B.length := by
  classical
  let L : List ℕ := (B.filter (fun b => b ∉ A)).dedup
  let f : ℕ → ℕ := fun w => if w ∈ A then w else M + L.idxOf w
  have hL : ∀ b ∈ B, b ∉ A → b ∈ L := fun b hb hbA => by
    simp [L, List.mem_dedup, hb, hbA]
  have hLlen : L.length ≤ B.length :=
    (List.dedup_sublist _).length_le.trans List.filter_sublist.length_le
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn (A ++ B).toFinset f (by
    intro a ha b hb he
    have ha' : a ∈ A ++ B := List.mem_toFinset.mp (Finset.mem_coe.mp ha)
    have hb' : b ∈ A ++ B := List.mem_toFinset.mp (Finset.mem_coe.mp hb)
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp only [f, haA, hbA, if_true, if_false] at he
    · exact he
    · have := hM a haA; omega
    · have := hM b hbA; omega
    · have haL : a ∈ L := hL a ((List.mem_append.mp ha').resolve_left haA) haA
      have hbL : b ∈ L := hL b ((List.mem_append.mp hb').resolve_left hbA) hbA
      have hidx : L.idxOf a = L.idxOf b := by omega
      rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr haL),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hbL)]
      simp only [hidx])
  refine ⟨σ, fun a ha => ?_, fun b hb => ?_⟩
  · rw [hσ a (List.mem_toFinset.mpr (List.mem_append_left _ ha))]
    simp [f, ha]
  · rw [hσ b (List.mem_toFinset.mpr (List.mem_append_right _ hb))]
    by_cases hbA : b ∈ A
    · simp [f, hbA]
    · right
      simp only [f, hbA, if_false]
      have := List.idxOf_lt_length_iff.mpr (hL b hb hbA)
      omega

theorem lt_two_pow_sum (A : List ℕ) : ∀ a ∈ A, a < 2 ^ (A.map Nat.size).sum := by
  intro a ha
  have h1 := Nat.lt_size_self a
  have h2 : a.size ≤ (A.map Nat.size).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

theorem size_lt_two_pow_add {S K v : ℕ} (h : v < 2 ^ S + K) : Nat.size v ≤ S + 1 + K := by
  apply Nat.size_le.mpr
  have h2 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  rw [pow_add, pow_add]
  have h3 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  nlinarith

theorem image_renameAtom_fix {C : Finset Atom} {σ : ℕ → ℕ} (h : ∀ α ∈ C, ∀ v ∈ α.2, σ v = v) :
    C.image (renameAtom σ) = C := by
  conv_rhs => rw [← Finset.image_id (s := C)]
  refine Finset.image_congr fun α hα => ?_
  rw [renameAtom_congr (h α hα)]
  exact renameAtom_id α

theorem card_symmDiff_perm_fix {C X : Finset Atom} (σ : Equiv.Perm ℕ)
    (h : ∀ α ∈ C, ∀ v ∈ α.2, σ v = v) :
    (symmDiff C (X.image (renameAtom σ))).card = (symmDiff C X).card := by
  conv_lhs => rw [← image_renameAtom_fix h]
  rw [← image_renameAtom_symmDiff, card_image_renameAtom_perm]

/-- Atoms of the query have their variables in `qvars`. -/
theorem vars_query_mem {x : Instance} {α : Atom} (hα : α ∈ x.query.body) {v : ℕ} (hv : v ∈ α.2) :
    v ∈ qvars x :=
  List.mem_append_left _ (mem_vars.mpr ⟨α, hα, hv⟩)

theorem answer_mem_qvars {x : Instance} {v : ℕ} (hv : v ∈ x.query.answer) : v ∈ qvars x :=
  List.mem_append_right _ hv

/-- A permutation fixing the variables of `q` fixes the cores of `q`. -/
theorem fix_core {x : Instance} {C : Finset Atom} (hC : C ⊆ canonicalFacts x.query)
    {σ : Equiv.Perm ℕ} (hσ : ∀ a ∈ qvars x, σ a = a) : ∀ α ∈ C, ∀ v ∈ α.2, σ v = v :=
  fun α hα v hv => hσ v (vars_query_mem (List.mem_toFinset.mp (hC hα)) hv)

/-- A nodup list of atoms inside a list is not longer. -/
theorem length_le_of_nodup_subset {L L' : List Atom} (hnd : L.Nodup) (hsub : ∀ α ∈ L, α ∈ L') :
    L.length ≤ L'.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card fun α hα => List.mem_toFinset.mpr
    (hsub α (List.mem_toFinset.mp hα))).trans (List.toFinset_card_le L')

/-- The encoding of a nodup sublist of atoms of a CQ of the instance. -/
theorem encList_sub_le {L L' : List Atom} (hnd : L.Nodup) (hsub : ∀ α ∈ L, α ∈ L') (n : ℕ)
    (hn : (encList Spec.encAtom L').length ≤ n) :
    (encList Spec.encAtom L).length ≤ n * (2 * n + 1) := by
  have h1 := encList_le_of_forall Spec.encAtom L n fun α hα =>
    (elem_le_encList _ (hsub α hα)).trans hn
  have h2 := (length_le_of_nodup_subset hnd hsub).trans ((length_le_encList _ _).trans hn)
  exact h1.trans (Nat.mul_le_mul_right _ h2)

end Upper
