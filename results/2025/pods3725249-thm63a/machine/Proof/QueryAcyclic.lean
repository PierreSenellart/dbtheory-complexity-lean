import Proof.Acyclic
import Proof.Count

/-!
# `q_G` is acyclic and the reduced instance is well formed
-/

namespace Proof

open Problem

/-- The parent of an atom of `q_G` in its join tree: `E_i(x, y_i)` hangs below
`E_{i-1}(x, y_{i-1})`, and `E_k(y_i, y_i)` below `E_i(x, y_i)`. -/
def parAtom (a : Atom) : Atom :=
  if a.2.headD 0 = 0 then (a.1 - 1, [0, a.1]) else (a.2.headD 0 - 1, [0, a.2.headD 0])

/-- The rank of an atom of `q_G` in its join tree. -/
def rkAtom (n : ℕ) (a : Atom) : ℕ := if a.2.headD 0 = 0 then a.1 else n + 1

theorem mem_atoms_queryOf {n : ℕ} {a : Atom} : a ∈ atoms (queryOf n) ↔ a ∈ queryOf n := by
  simp [atoms]

theorem isAcyclic_queryOf {n : ℕ} (hn : 0 < n) : IsAcyclic (queryOf n) := by
  classical
  have hroot_mem : ((0, [0, 1]) : Atom) ∈ atoms (queryOf n) :=
    mem_atoms_queryOf.2 (mem_queryOf.2 (Or.inl ⟨0, hn, rfl⟩))
  let root : atoms (queryOf n) := ⟨(0, [0, 1]), hroot_mem⟩
  let par : atoms (queryOf n) → atoms (queryOf n) := fun v =>
    if h : parAtom v.1 ∈ atoms (queryOf n) then ⟨parAtom v.1, h⟩ else root
  let rk : atoms (queryOf n) → ℕ := fun v => rkAtom n v.1
  have hmain : ∀ i < n, ((i, [0, i + 1]) : Atom) ∈ atoms (queryOf n) := fun i hi =>
    mem_atoms_queryOf.2 (mem_queryOf.2 (Or.inl ⟨i, hi, rfl⟩))
  -- the parent of a non-root atom is in the query
  have hpar_val : ∀ v : atoms (queryOf n), v ≠ root → (par v).1 = parAtom v.1 := by
    intro v hv
    have hmem : parAtom v.1 ∈ atoms (queryOf n) := by
      rcases mem_queryOf.1 (mem_atoms_queryOf.1 v.2) with ⟨i, hi, he⟩ | ⟨i, hi, k, hk, _, he⟩
      · have hi0 : i ≠ 0 := by
          rintro rfl
          exact hv (Subtype.ext he)
        rw [he]
        simp only [parAtom, List.headD_cons, ite_true]
        have := hmain (i - 1) (by omega)
        rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi0)] at this
      · rw [he]
        simp only [parAtom, List.headD_cons, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact hmain i hi
    simp only [par, hmem, ↓reduceDIte]
  have hpar : ∀ v, v ≠ root → rk (par v) < rk v := by
    intro v hv
    simp only [rk]
    rw [hpar_val v hv]
    rcases mem_queryOf.1 (mem_atoms_queryOf.1 v.2) with ⟨i, hi, he⟩ | ⟨i, hi, k, hk, _, he⟩
    · have hi0 : i ≠ 0 := by
        rintro rfl
        exact hv (Subtype.ext he)
      rw [he]
      simp only [parAtom, rkAtom, List.headD_cons, ite_true]
      omega
    · rw [he]
      simp only [parAtom, rkAtom, List.headD_cons, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel, ite_true]
      omega
  refine ⟨parentGraph root par, isJoinTree_of_parent _ root par rk hpar ?_⟩
  intro x
  rcases x with _ | m
  · -- the variable `x`: the chain of main atoms, topped by the root
    refine ⟨root, fun v hx hv => ⟨hv, ?_⟩⟩
    rw [hpar_val v hv]
    rcases mem_queryOf.1 (mem_atoms_queryOf.1 v.2) with ⟨i, hi, he⟩ | ⟨i, hi, k, hk, _, he⟩
    · rw [he]
      simp [parAtom, atomVars]
    · rw [he] at hx
      simp [atomVars] at hx
  · by_cases hm : m < n
    · -- the variable `y_m`: the main atom `E_m(x, y_m)` and its loops
      refine ⟨⟨_, hmain m hm⟩, fun v hx hv => ?_⟩
      rcases mem_queryOf.1 (mem_atoms_queryOf.1 v.2) with ⟨i, hi, he⟩ | ⟨i, hi, k, hk, _, he⟩
      · exfalso
        rw [he] at hx
        simp only [atomVars, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_insert, Finset.mem_singleton, Nat.add_one_ne_zero, false_or,
          Nat.add_right_cancel_iff] at hx
        subst hx
        exact hv (Subtype.ext he)
      · rw [he] at hx
        simp only [atomVars, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_insert, Finset.mem_singleton, or_self, Nat.add_right_cancel_iff] at hx
        subst hx
        have hvr : v ≠ root := by
          intro h
          have := congrArg Subtype.val h
          rw [he] at this
          simp [root] at this
        refine ⟨hvr, ?_⟩
        rw [hpar_val v hvr, he]
        simp [parAtom, atomVars]
    · -- a number that is not a variable of `q_G`
      refine ⟨root, fun v hx _ => ?_⟩
      exfalso
      rcases mem_queryOf.1 (mem_atoms_queryOf.1 v.2) with ⟨i, hi, he⟩ | ⟨i, hi, k, hk, _, he⟩
      · rw [he] at hx
        simp [atomVars] at hx
        omega
      · rw [he] at hx
        simp [atomVars] at hx
        omega

theorem wellFormed_reduce (A : List (List Bool)) : WellFormed (reduce A) := by
  refine ⟨fun n hn => ?_, fun a ha => ?_, fun f hf => ?_⟩
  · simp only [reduce, schemaOf, List.mem_replicate] at hn
    omega
  · simp only [reduce] at ha
    rcases mem_queryOf.1 ha with ⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, _, rfl⟩
    · simp [AtomOver, reduce, schemaOf, hi]
    · simp [AtomOver, reduce, schemaOf, hk]
  · simp only [reduce] at hf
    rcases mem_db.1 hf with ⟨i, hi, j, _, _, rfl⟩ | ⟨j, _, k, hk, rfl⟩
    · simp [AtomOver, reduce, schemaOf, hi]
    · simp [AtomOver, reduce, schemaOf, hk]

/-- **Correctness of the reduction**: for `n ≥ 1`, `#ms_{q_G}(D_G) = n + perm(A)`. -/
theorem count_reduce {A : List (List Bool)} (hn : 0 < A.length) :
    count (reduce A) = A.length + Cslib.Complexity.ZeroOnePermanent A := by
  have hc : WellFormed (reduce A) ∧ IsAcyclic (reduce A).query :=
    ⟨wellFormed_reduce A, isAcyclic_queryOf hn⟩
  simp only [count, hc, and_self, ↓reduceIte]
  exact card_minimalSupports hn

end Proof
