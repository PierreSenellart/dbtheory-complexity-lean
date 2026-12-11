import Proof.Defs
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Counting the minimal supports of `q_G` in `D_G`

For `n ≥ 1`, the minimal supports of `q_G` in `D_G` are the `n` sets `S_j = E_I(b_j, b_j)` and,
for every perfect matching `σ` of `G`, the image `T_σ` of `q_G` under `x ↦ a`, `y_i ↦ b_{σ i}`
(proof of Theorem 6.3 of the paper). Hence `#ms = n + perm(A)` (`card_minimalSupports`).
-/

namespace Proof

open Problem

/-! ### Minimal supports as images of homomorphisms -/

/-- The image `h(q)` of the query under a mapping of the variables. -/
def img (q : Query) (h : ℕ → ℕ) : Database := (q.map fun a => (a.1, a.2.map h)).toFinset

theorem mem_img {q : Query} {h : ℕ → ℕ} {f : Atom} :
    f ∈ img q h ↔ ∃ a ∈ q, (a.1, a.2.map h) = f := by
  simp [img]

theorem satisfies_iff_img (q : Query) (S : Database) :
    Satisfies q S ↔ ∃ h, img q h ⊆ S := by
  unfold Satisfies
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun f hf => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_img.1 hf
    exact hh a ha
  · rintro ⟨h, hh⟩
    exact ⟨h, fun a ha => hh (mem_img.2 ⟨a, ha, rfl⟩)⟩

theorem isMinimalSupport_iff (q : Query) (S : Database) :
    IsMinimalSupport q S ↔ (∃ h, img q h = S) ∧ ∀ h, img q h ⊆ S → img q h = S := by
  unfold IsMinimalSupport
  constructor
  · rintro ⟨hs, hmin⟩
    have key : ∀ h, img q h ⊆ S → img q h = S := by
      intro h hh
      by_contra hne
      exact hmin _ (Finset.ssubset_iff_subset_ne.2 ⟨hh, hne⟩)
        ((satisfies_iff_img q _).2 ⟨h, le_rfl⟩)
    obtain ⟨h, hh⟩ := (satisfies_iff_img q S).1 hs
    exact ⟨⟨h, key h hh⟩, key⟩
  · rintro ⟨⟨h, rfl⟩, hmin⟩
    refine ⟨(satisfies_iff_img q _).2 ⟨h, le_rfl⟩, fun S' hS' hsat => ?_⟩
    obtain ⟨h', hh'⟩ := (satisfies_iff_img q S').1 hsat
    have heq := hmin h' (hh'.trans hS'.subset)
    rw [heq] at hh'
    exact (Finset.ssubset_iff_subset_ne.1 hS').2 (Finset.Subset.antisymm hS'.subset hh')

/-! ### The query and the database -/

/-- Adjacency in `G`: entry `j` of row `i`. -/
def adj (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false

theorem mem_queryOf {n : ℕ} {a : Atom} :
    a ∈ queryOf n ↔ (∃ i < n, a = (i, [0, i + 1])) ∨
      ∃ i < n, ∃ k < n, k ≠ i ∧ a = (k, [i + 1, i + 1]) := by
  simp only [queryOf, mainAtoms, loopAtoms, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, k, ⟨hk, hki⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, k, hk, hki, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, k, ⟨hk, hki⟩, rfl⟩

theorem mem_img_queryOf {n : ℕ} {h : ℕ → ℕ} {f : Atom} :
    f ∈ img (queryOf n) h ↔ (∃ i < n, f = (i, [h 0, h (i + 1)])) ∨
      ∃ i < n, ∃ k < n, k ≠ i ∧ f = (k, [h (i + 1), h (i + 1)]) := by
  rw [mem_img]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases mem_queryOf.1 ha with ⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, k, hk, hki, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩)
    · exact ⟨_, mem_queryOf.2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, mem_queryOf.2 (Or.inr ⟨i, hi, k, hk, hki, rfl⟩), rfl⟩

theorem img_congr {n : ℕ} {h h' : ℕ → ℕ} (hh : ∀ v ≤ n, h v = h' v) :
    img (queryOf n) h = img (queryOf n) h' := by
  unfold img
  congr 1
  apply List.map_congr_left
  intro a ha
  rcases mem_queryOf.1 ha with ⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩
  · simp [hh 0 (Nat.zero_le _), hh (i + 1) hi]
  · simp [hh (i + 1) hi]

theorem mem_db {A : List (List Bool)} {f : Atom} :
    f ∈ (dbList A).toFinset ↔
      (∃ i < A.length, ∃ j < A.length, adj A i j = true ∧ f = (i, [0, j + 1])) ∨
      ∃ j < A.length, ∃ k < A.length, f = (k, [j + 1, j + 1]) := by
  simp only [dbList, edgeFacts, loopFacts, adj, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter]
  constructor
  · rintro (⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ | ⟨j, hj, k, hk, rfl⟩)
    · exact Or.inl ⟨i, hi, j, hj, hij, rfl⟩
    · exact Or.inr ⟨j, hj, k, hk, rfl⟩
  · rintro (⟨i, hi, j, hj, hij, rfl⟩ | ⟨j, hj, k, hk, rfl⟩)
    · exact Or.inl ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    · exact Or.inr ⟨j, hj, k, hk, rfl⟩

/-! ### Classification of the homomorphisms -/

/-- A homomorphism from `q_G` to `D_G` either maps `x` to `a` (and each `y_i` to a neighbour of
`a_i`) or collapses everything onto some `b_j`. -/
theorem hom_cases {A : List (List Bool)} (hn : 0 < A.length) {h : ℕ → ℕ}
    (hD : img (queryOf A.length) h ⊆ (dbList A).toFinset) :
    (h 0 = 0 ∧ ∀ i < A.length, ∃ j < A.length, adj A i j = true ∧ h (i + 1) = j + 1) ∨
      ∃ j < A.length, h 0 = j + 1 ∧ ∀ i < A.length, h (i + 1) = j + 1 := by
  have hmain : ∀ i < A.length, (i, [h 0, h (i + 1)]) ∈ (dbList A).toFinset :=
    fun i hi => hD (mem_img_queryOf.2 (Or.inl ⟨i, hi, rfl⟩))
  rcases mem_db.1 (hmain 0 hn) with ⟨i, _, j, _, _, he⟩ | ⟨j, hj, k, _, he⟩
  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    have h0 : h 0 = 0 := he.2.1
    refine Or.inl ⟨h0, fun i hi => ?_⟩
    rcases mem_db.1 (hmain i hi) with ⟨i', _, j', hj', hij', he'⟩ | ⟨j', _, k', _, he'⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he'
      obtain ⟨rfl, -, h1⟩ := he'
      exact ⟨j', hj', hij', h1⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he'
      omega
  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    have h0 : h 0 = j + 1 := he.2.1
    refine Or.inr ⟨j, hj, h0, fun i hi => ?_⟩
    rcases mem_db.1 (hmain i hi) with ⟨i', _, j', _, _, he'⟩ | ⟨j', _, k', _, he'⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he'
      omega
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he'
      omega

/-! ### The two kinds of minimal supports -/

/-- `S_j = E_I(b_j, b_j)`, the image of the collapse onto `b_j`. -/
def collapse (n j : ℕ) : Database := img (queryOf n) fun _ => j + 1

theorem mem_collapse {n j : ℕ} {f : Atom} :
    f ∈ collapse n j ↔ ∃ k < n, f = (k, [j + 1, j + 1]) := by
  rw [collapse, mem_img_queryOf]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩)
    · exact ⟨i, hi, rfl⟩
    · exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact Or.inl ⟨k, hk, rfl⟩

/-- The mapping `x ↦ a`, `y_i ↦ b_{σ i}`. -/
def permHom {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : ℕ) : ℕ :=
  if hv : 0 < v ∧ v - 1 < n then (σ ⟨v - 1, hv.2⟩ : ℕ) + 1 else 0

theorem permHom_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permHom σ 0 = 0 := by
  simp [permHom]

theorem permHom_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    permHom σ (i + 1) = (σ ⟨i, hi⟩ : ℕ) + 1 := by
  simp [permHom, hi]

/-- `T_σ`, the support of the perfect matching `σ`. -/
def matchSupport {n : ℕ} (σ : Equiv.Perm (Fin n)) : Database := img (queryOf n) (permHom σ)

/-- The perfect matchings of `G`, as permutations. -/
def validPerms (A : List (List Bool)) : Finset (Equiv.Perm (Fin A.length)) :=
  Finset.univ.filter fun σ => ∀ i : Fin A.length, A[i].getD (σ i) false = true

theorem adj_fin (A : List (List Bool)) (i : Fin A.length) (j : ℕ) :
    adj A i j = A[i].getD j false := by
  simp [adj, List.getD_eq_getElem?_getD]

theorem collapse_subset_db {A : List (List Bool)} {j : ℕ} (hj : j < A.length) :
    collapse A.length j ⊆ (dbList A).toFinset := by
  intro f hf
  obtain ⟨k, hk, rfl⟩ := mem_collapse.1 hf
  exact mem_db.2 (Or.inr ⟨j, hj, k, hk, rfl⟩)

theorem matchSupport_subset_db {A : List (List Bool)} {σ : Equiv.Perm (Fin A.length)}
    (hσ : σ ∈ validPerms A) : matchSupport σ ⊆ (dbList A).toFinset := by
  intro f hf
  simp only [validPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rcases mem_img_queryOf.1 hf with ⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, _, rfl⟩
  · rw [permHom_zero, permHom_succ σ hi]
    refine mem_db.2 (Or.inl ⟨i, hi, σ ⟨i, hi⟩, (σ ⟨i, hi⟩).2, ?_, rfl⟩)
    have := adj_fin A ⟨i, hi⟩ (σ ⟨i, hi⟩)
    simp only at this
    rw [this]
    exact hσ ⟨i, hi⟩
  · rw [permHom_succ σ hi]
    exact mem_db.2 (Or.inr ⟨σ ⟨i, hi⟩, (σ ⟨i, hi⟩).2, k, hk, rfl⟩)

theorem collapse_minimal {A : List (List Bool)} (hn : 0 < A.length) {j : ℕ}
    (hj : j < A.length) :
    IsMinimalSupport (queryOf A.length) (collapse A.length j) := by
  rw [isMinimalSupport_iff]
  refine ⟨⟨_, rfl⟩, fun h hh => ?_⟩
  have hmain : (0, [h 0, h 1]) ∈ collapse A.length j :=
    hh (mem_img_queryOf.2 (Or.inl ⟨0, hn, rfl⟩))
  rcases hom_cases hn (hh.trans (collapse_subset_db hj)) with ⟨h0, _⟩ | ⟨j', _, h0, hy⟩
  · obtain ⟨k, _, hk⟩ := mem_collapse.1 hmain
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk
    omega
  · obtain ⟨k, _, hk⟩ := mem_collapse.1 hmain
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk
    have hjj : j' = j := by omega
    subst hjj
    unfold collapse
    apply img_congr
    intro v hv
    rcases v with _ | v
    · exact h0
    · exact hy v (by omega)

theorem matchSupport_minimal {A : List (List Bool)} (hn : 0 < A.length)
    {σ : Equiv.Perm (Fin A.length)} (hσ : σ ∈ validPerms A) :
    IsMinimalSupport (queryOf A.length) (matchSupport σ) := by
  rw [isMinimalSupport_iff]
  refine ⟨⟨_, rfl⟩, fun h hh => ?_⟩
  rcases hom_cases hn (hh.trans (matchSupport_subset_db hσ)) with ⟨h0, hy⟩ | ⟨j, hj, h0, hy⟩
  · unfold matchSupport
    apply img_congr
    intro v hv
    rcases v with _ | i
    · rw [h0, permHom_zero]
    · have hi : i < A.length := by omega
      have hmem : (i, [h 0, h (i + 1)]) ∈ matchSupport σ :=
        hh (mem_img_queryOf.2 (Or.inl ⟨i, hi, rfl⟩))
      rcases mem_img_queryOf.1 hmem with ⟨i', hi', he⟩ | ⟨i', hi', k, _, _, he⟩
      · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
        obtain ⟨rfl, _, he⟩ := he
        exact he
      · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
        rw [permHom_succ σ hi'] at he
        omega
  · exfalso
    -- the collapse onto `b_j` is inside `T_σ`; but the loop `E_i(b_j, b_j)` with `σ i = j`
    -- is missing from `T_σ`
    set i := σ.symm ⟨j, hj⟩ with hi_def
    have hmem : ((i : ℕ), [h ((i : ℕ) + 1), h ((i : ℕ) + 1)]) ∈ matchSupport σ :=
      hh (mem_img_queryOf.2 (Or.inl ⟨i, i.2, by rw [h0, hy i i.2]⟩))
    rcases mem_img_queryOf.1 hmem with ⟨i', hi', he⟩ | ⟨i', hi', k, _, hki, he⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
      rw [permHom_zero, hy i i.2] at he
      omega
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
      obtain ⟨hk, he, -⟩ := he
      rw [permHom_succ σ hi', hy i i.2] at he
      have hσi : σ ⟨i', hi'⟩ = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
      have : (⟨i', hi'⟩ : Fin A.length) = i := by
        rw [hi_def, ← hσi, Equiv.symm_apply_apply]
      rw [← this] at hk
      exact hki hk.symm

/-- Every minimal support is a collapse support or the support of a perfect matching. -/
theorem minimal_cases {A : List (List Bool)} (hn : 0 < A.length) {S : Database}
    (hS : S ⊆ (dbList A).toFinset) (hmin : IsMinimalSupport (queryOf A.length) S) :
    (∃ j < A.length, S = collapse A.length j) ∨ ∃ σ ∈ validPerms A, S = matchSupport σ := by
  rw [isMinimalSupport_iff] at hmin
  obtain ⟨⟨h, rfl⟩, hmin⟩ := hmin
  rcases hom_cases hn hS with ⟨h0, hy⟩ | ⟨j, hj, h0, hy⟩
  · choose! g hg hadj hgy using hy
    by_cases hinj : ∀ i < A.length, ∀ i' < A.length, g i = g i' → i = i'
    · -- `g` is a perfect matching
      let f : Fin A.length → Fin A.length := fun i => ⟨g i, hg i i.2⟩
      have hf : Function.Injective f := fun i i' he =>
        Fin.ext (hinj i i.2 i' i'.2 (congrArg Fin.val he))
      let σ : Equiv.Perm (Fin A.length) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
      have hσ : ∀ i : Fin A.length, (σ i : ℕ) = g i := fun i => rfl
      refine Or.inr ⟨σ, ?_, ?_⟩
      · simp only [validPerms, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [← adj_fin, hσ]
        exact hadj i i.2
      · unfold matchSupport
        apply img_congr
        intro v hv
        rcases v with _ | i
        · rw [h0, permHom_zero]
        · have hi : i < A.length := by omega
          rw [permHom_succ σ hi, hσ, hgy i hi]
    · -- two branches go to the same `b_j`: the collapse onto `b_j` is a smaller support
      exfalso
      push Not at hinj
      obtain ⟨i, hi, i', hi', he, hne⟩ := hinj
      have hsub : collapse A.length (g i) ⊆ img (queryOf A.length) h := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := mem_collapse.1 hf
        rw [mem_img_queryOf]
        by_cases hki : k = i
        · subst hki
          refine Or.inr ⟨i', hi', k, hk, hne, ?_⟩
          rw [hgy i' hi', he]
        · exact Or.inr ⟨i, hi, k, hk, hki, by rw [hgy i hi]⟩
      have heq := hmin _ hsub
      have hmem : (0, [h 0, h 1]) ∈ collapse A.length (g i) := by
        rw [collapse, heq]
        exact mem_img_queryOf.2 (Or.inl ⟨0, hn, rfl⟩)
      obtain ⟨k, _, hk⟩ := mem_collapse.1 hmem
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk
      omega
  · refine Or.inl ⟨j, hj, ?_⟩
    unfold collapse
    apply img_congr
    intro v hv
    rcases v with _ | v
    · exact h0
    · exact hy v (by omega)

/-! ### Counting -/

theorem collapse_injective {n : ℕ} (hn : 0 < n) {j j' : ℕ}
    (h : collapse n j = collapse n j') : j = j' := by
  have : (0, [j + 1, j + 1]) ∈ collapse n j' := h ▸ mem_collapse.2 ⟨0, hn, rfl⟩
  obtain ⟨k, _, hk⟩ := mem_collapse.1 this
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk
  omega

theorem mem_matchSupport_main {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((i : ℕ), [0, (σ i : ℕ) + 1]) ∈ matchSupport σ := by
  refine mem_img_queryOf.2 (Or.inl ⟨i, i.2, ?_⟩)
  rw [permHom_zero, permHom_succ σ i.2]

theorem matchSupport_injective {n : ℕ} : Function.Injective (@matchSupport n) := by
  intro σ τ h
  ext i
  have hmem := h ▸ mem_matchSupport_main σ i
  rcases mem_img_queryOf.1 hmem with ⟨i', hi', he⟩ | ⟨i', hi', k, _, _, he⟩
  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, -, he⟩ := he
    rw [permHom_succ τ hi'] at he
    have : ((σ i : ℕ)) = τ ⟨i, hi'⟩ := by omega
    exact this
  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    rw [permHom_succ τ hi'] at he
    omega

theorem collapse_ne_matchSupport {n : ℕ} (hn : 0 < n) (j : ℕ) (σ : Equiv.Perm (Fin n)) :
    collapse n j ≠ matchSupport σ := by
  intro h
  have hmem := h ▸ mem_matchSupport_main σ ⟨0, hn⟩
  obtain ⟨k, _, hk⟩ := mem_collapse.1 hmem
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk
  omega

theorem minimalSupports_eq {A : List (List Bool)} (hn : 0 < A.length) :
    minimalSupports (queryOf A.length) (dbList A).toFinset =
      (Finset.univ.image fun j : Fin A.length => collapse A.length j) ∪
        (validPerms A).image matchSupport := by
  ext S
  simp only [minimalSupports, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hmin⟩
    rcases minimal_cases hn hS hmin with ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · exact Or.inr ⟨σ, hσ, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact ⟨collapse_subset_db j.2, collapse_minimal hn j.2⟩
    · exact ⟨matchSupport_subset_db hσ, matchSupport_minimal hn hσ⟩

/-- **The number of minimal supports** of `q_G` in `D_G` is `n + perm(A)`. -/
theorem card_minimalSupports {A : List (List Bool)} (hn : 0 < A.length) :
    (minimalSupports (queryOf A.length) (dbList A).toFinset).card =
      A.length + Cslib.Complexity.ZeroOnePermanent A := by
  rw [minimalSupports_eq hn, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective _ matchSupport_injective, Finset.card_univ, Fintype.card_fin,
    Cslib.Complexity.zeroOnePermanent_eq_card]
  · rfl
  · intro j j' h
    exact Fin.ext (collapse_injective hn h)
  · rw [Finset.disjoint_left]
    rintro S hS hS'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS hS'
    obtain ⟨j, rfl⟩ := hS
    obtain ⟨σ, _, he⟩ := hS'
    exact collapse_ne_matchSupport hn j σ he.symm

end Proof
