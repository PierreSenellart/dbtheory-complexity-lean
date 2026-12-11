import Proof.Defs

/-!
# Correctness of the reduction: minimal supports of size `n` are perfect matchings
-/

namespace Reduction

open Problem

theorem edge_inj {i j i' j' : ℕ} (h : edge i j = edge i' j') : i = i' ∧ j = j' := by
  simp only [edge, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h
  omega

theorem mem_factList {A : List (List Bool)} {f : Fact} :
    f ∈ factList A ↔ ∃ i j, i < A.length ∧ j < A.length ∧ entry A i j = true ∧ f = edge i j := by
  simp only [factList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, he⟩, rfl⟩
    exact ⟨i, j, hi, hj, he, rfl⟩
  · rintro ⟨i, j, hi, hj, he, rfl⟩
    exact ⟨i, hi, j, ⟨hj, he⟩, rfl⟩

theorem mem_db {A : List (List Bool)} {f : Fact} :
    f ∈ db A ↔ ∃ i j, i < A.length ∧ j < A.length ∧ entry A i j = true ∧ f = edge i j := by
  rw [db, List.mem_toFinset, mem_factList]

theorem mem_atoms_query {n : ℕ} {a : Atom} :
    a ∈ (query n).atoms ↔ (∃ i < n, a = rowAtom i) ∨ (∃ j < n, a = colAtom j) := by
  simp only [CQ.atoms, query, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr ⟨j, hj, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr ⟨j, hj, rfl⟩

@[simp] theorem vars_rowAtom (i : ℕ) : (rowAtom i).vars = {2 * i} := by
  simp [rowAtom, Atom.vars, Term.vars]

@[simp] theorem vars_colAtom (j : ℕ) : (colAtom j).vars = {2 * j + 1} := by
  simp [colAtom, Atom.vars, Term.vars]

theorem mem_vars_query {n x : ℕ} :
    x ∈ (query n).vars ↔ (∃ i < n, x = 2 * i) ∨ (∃ j < n, x = 2 * j + 1) := by
  simp only [CQ.vars, Finset.mem_biUnion, mem_atoms_query]
  constructor
  · rintro ⟨a, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), hx⟩
    · simp only [vars_rowAtom, Finset.mem_singleton] at hx
      exact .inl ⟨i, hi, hx⟩
    · simp only [vars_colAtom, Finset.mem_singleton] at hx
      exact .inr ⟨j, hj, hx⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨_, .inl ⟨i, hi, rfl⟩, by simp⟩
    · exact ⟨_, .inr ⟨j, hj, rfl⟩, by simp⟩

theorem mem_consts {S : Database} {f : Fact} {c : ℕ} (hf : f ∈ S) (hc : c ∈ f.args) :
    c ∈ S.consts := by
  simp only [Database.consts, Finset.mem_biUnion, List.mem_toFinset]
  exact ⟨f, hf, hc⟩

/-- **The supports of `q_n`**: a set of facts satisfies `q_n` iff every constant `2i` occurs
as a first argument of an `R`-fact and every constant `2j+1` as a second argument. -/
theorem satisfies_query_iff {n : ℕ} {S : Database} :
    Satisfies S (query n) ↔
      (∀ i < n, ∃ t, (⟨0, [2 * i, t]⟩ : Fact) ∈ S) ∧
        (∀ j < n, ∃ t, (⟨0, [t, 2 * j + 1]⟩ : Fact) ∈ S) := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · exact ⟨_, hh _ (mem_atoms_query.2 (.inl ⟨i, hi, rfl⟩))⟩
    · exact ⟨_, hh _ (mem_atoms_query.2 (.inr ⟨j, hj, rfl⟩))⟩
  · rintro ⟨hrow, hcol⟩
    have hex : ∀ x : {x // x ∈ (query n).vars}, ∃ c : {c // c ∈ S.consts},
        (∀ i, x.1 = 2 * i → (⟨0, [2 * i, c.1]⟩ : Fact) ∈ S) ∧
          (∀ j, x.1 = 2 * j + 1 → (⟨0, [c.1, 2 * j + 1]⟩ : Fact) ∈ S) := by
      rintro ⟨x, hx⟩
      rcases mem_vars_query.1 hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨t, ht⟩ := hrow i hi
        refine ⟨⟨t, mem_consts ht (by simp)⟩, fun i' hi' => ?_,
          fun j' hj' => by dsimp only at hj'; omega⟩
        obtain rfl : i' = i := by dsimp only at hi'; omega
        exact ht
      · obtain ⟨t, ht⟩ := hcol j hj
        refine ⟨⟨t, mem_consts ht (by simp)⟩, fun i' hi' => by dsimp only at hi'; omega,
          fun j' hj' => ?_⟩
        obtain rfl : j' = j := by dsimp only at hj'; omega
        exact ht
    choose h hh using hex
    refine ⟨h, fun a ha => ?_⟩
    rcases mem_atoms_query.1 ha with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · have hx : 2 * i ∈ (query n).vars := mem_vars_query.2 (.inl ⟨i, hi, rfl⟩)
      simp only [Atom.image, rowAtom, List.map_cons, List.map_nil, Term.image, hx, dite_true]
      exact (hh ⟨2 * i, hx⟩).1 i rfl
    · have hx : 2 * j + 1 ∈ (query n).vars := mem_vars_query.2 (.inr ⟨j, hj, rfl⟩)
      simp only [Atom.image, colAtom, List.map_cons, List.map_nil, Term.image, hx, dite_true]
      exact (hh ⟨2 * j + 1, hx⟩).2 j rfl

/-! ## Perfect matchings and their supports -/

/-- A permutation is *supported* on `A` if all its entries are `true`. -/
def Good (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) : Prop :=
  ∀ i : Fin A.length, A[i].getD (σ i) false = true

instance (A : List (List Bool)) : DecidablePred (Good A) := fun σ => by
  unfold Good; infer_instance

/-- The set of facts of a perfect matching. -/
def matchingDb {n : ℕ} (σ : Equiv.Perm (Fin n)) : Database :=
  Finset.univ.image fun i : Fin n => edge i (σ i)

theorem entry_fin (A : List (List Bool)) (i j : Fin A.length) :
    entry A i j = A[i].getD j false := by
  simp [entry]

theorem matchingDb_subset {A : List (List Bool)} {σ : Equiv.Perm (Fin A.length)}
    (hσ : Good A σ) : matchingDb σ ⊆ db A := by
  intro f hf
  simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and] at hf
  obtain ⟨i, rfl⟩ := hf
  exact mem_db.2 ⟨i, σ i, i.2, (σ i).2, by rw [entry_fin]; exact hσ i, rfl⟩

theorem card_matchingDb {n : ℕ} (σ : Equiv.Perm (Fin n)) : (matchingDb σ).card = n := by
  rw [matchingDb, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i i' h
  exact Fin.ext (edge_inj h).1

theorem satisfies_matchingDb {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Satisfies (matchingDb σ) (query n) := by
  rw [satisfies_query_iff]
  refine ⟨fun i hi => ⟨2 * (σ ⟨i, hi⟩ : ℕ) + 1, ?_⟩, fun j hj => ⟨2 * (σ.symm ⟨j, hj⟩ : ℕ), ?_⟩⟩
  · simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨i, hi⟩, rfl⟩
  · simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨σ.symm ⟨j, hj⟩, ?_⟩
    simp [edge]

theorem isMinimalSupport_matchingDb {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMinimalSupport (query n) (matchingDb σ) := by
  refine ⟨satisfies_matchingDb σ, fun S' hS' hsat => ?_⟩
  obtain ⟨f, hf, hfS'⟩ := Finset.exists_of_ssubset hS'
  simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and] at hf
  obtain ⟨i, rfl⟩ := hf
  obtain ⟨t, ht⟩ := (satisfies_query_iff.1 hsat).1 i i.2
  have ht' := hS'.subset ht
  simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and] at ht'
  obtain ⟨i', hi'⟩ := ht'
  simp only [edge, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi'
  obtain rfl : i' = i := Fin.ext (by omega)
  apply hfS'
  rw [edge, hi'.2]
  exact ht

theorem matchingDb_injective {n : ℕ} : Function.Injective (matchingDb (n := n)) := by
  intro σ τ h
  ext i
  have hi : edge i (σ i) ∈ matchingDb τ := by
    rw [← h]
    simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, rfl⟩
  simp only [matchingDb, Finset.mem_image, Finset.mem_univ, true_and] at hi
  obtain ⟨i', hi'⟩ := hi
  obtain ⟨h1, h2⟩ := edge_inj hi'
  obtain rfl : i' = i := Fin.ext h1
  exact h2.symm

/-- Every support of `q_n` in `D_A` with `n` facts is the set of facts of a perfect matching. -/
theorem exists_matchingDb {A : List (List Bool)} {S : Database} (hS : S ⊆ db A)
    (hsat : Satisfies S (query A.length)) (hcard : S.card = A.length) :
    ∃ σ, Good A σ ∧ matchingDb σ = S := by
  set n := A.length
  obtain ⟨hrow, hcol⟩ := satisfies_query_iff.1 hsat
  have hex : ∀ i : Fin n, ∃ j : Fin n, edge i j ∈ S := by
    intro i
    obtain ⟨t, ht⟩ := hrow i i.2
    obtain ⟨i', j, -, hj, -, he⟩ := mem_db.1 (hS ht)
    simp only [edge, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [edge, show 2 * j + 1 = t by omega]
    exact ht
  choose g hg using hex
  have himg : (Finset.univ.image fun i : Fin n => edge i (g i)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      exact hg i
    · rw [hcard, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i i' h
      exact Fin.ext (edge_inj h).1
  have hsurj : Function.Surjective g := by
    intro j
    obtain ⟨t, ht⟩ := hcol j j.2
    rw [← himg] at ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨i, hi⟩ := ht
    simp only [edge, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
    exact ⟨i, Fin.ext (by omega)⟩
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_, himg⟩
  obtain ⟨i', j, hi', hj, he, hf⟩ := mem_db.1 (hS (hg i))
  obtain ⟨h1, h2⟩ := edge_inj hf
  rw [← entry_fin]
  simp only [Equiv.ofBijective_apply]
  rw [h1, h2]
  exact he

/-- **Correctness of the reduction**: the minimal supports of `q_n` in `D_A` with `n` facts are
counted by the perfect matchings of `A`. -/
theorem countFixedSizeMS_eq (A : List (List Bool)) :
    countFixedSizeMS (query A.length) A.length (db A) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin A.length) => Good A σ).card := by
  classical
  symm
  unfold countFixedSizeMS minimalSupports
  refine Finset.card_bij (fun σ _ => matchingDb σ) (fun σ hσ => ?_) (fun σ _ τ _ h =>
    matchingDb_injective h) (fun S hS => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨matchingDb_subset hσ, isMinimalSupport_matchingDb σ⟩, card_matchingDb σ⟩
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨⟨hsub, hmin⟩, hcard⟩ := hS
    obtain ⟨σ, hσ, rfl⟩ := exists_matchingDb hsub hmin.1 hcard
    exact ⟨σ, by simpa using hσ, rfl⟩

end Reduction
