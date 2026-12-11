import Proof.Reduction
import Proof.Tree

namespace Proof
open Problem Cslib.Complexity
set_option autoImplicit false

variable (n : ℕ)

theorem mem_redQuery (a : Atom) : a ∈ redQuery n ↔
    (∃ k < n + 1, a = ⟨2*k, [.var 0, .var 0]⟩) ∨
    (∃ i < n, a = ⟨2*i+1, [.var 0, .var (i+1)]⟩) ∨
    (∃ i < n, ∃ m < n, a = ⟨2*m+1, [.var (i+1), .var (i+1)]⟩) ∨
    (∃ i < n, ∃ k < n + 1, k ≠ i ∧ a = ⟨2*k, [.var (i+1), .var (i+1)]⟩) := by
  simp only [redQuery, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, ⟨m, hm, rfl⟩ | ⟨k, ⟨hk, hki⟩, rfl⟩⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, m, hm, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, hki, rfl⟩))
  · rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩)
    · exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨i, hi, Or.inl ⟨m, hm, rfl⟩⟩
    · exact Or.inr ⟨i, hi, Or.inr ⟨k, ⟨hk, hki⟩, rfl⟩⟩

/-- Edge predicate of the table. -/
def adj (A : List (List Bool)) (i j : ℕ) : Prop := (A.getD i []).getD j false = true

theorem mem_redDB (A : List (List Bool)) (F : Fact) : F ∈ redDB A ↔
    (∃ k < A.length + 1, F = ⟨2*k, [0, 0]⟩) ∨
    (∃ j < A.length, ∃ k < A.length + 1, F = ⟨2*k, [j+1, j+1]⟩) ∨
    (∃ j < A.length, ∃ m < A.length, F = ⟨2*m+1, [j+1, j+1]⟩) ∨
    (∃ i < A.length, ∃ j < A.length, adj A i j ∧ F = ⟨2*i+1, [0, j+1]⟩) := by
  simp only [redDB, adj, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filter]
  constructor
  · rintro ((⟨k, hk, rfl⟩ | ⟨j, hj, ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩⟩) | ⟨i, hi, j, ⟨hj, ha⟩, rfl⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, k, hk, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, m, hm, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ha, rfl⟩))
  · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨j, hj, m, hm, rfl⟩ | ⟨i, hi, j, hj, ha, rfl⟩)
    · exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inl ⟨k, hk, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr ⟨m, hm, rfl⟩⟩)
    · exact Or.inr ⟨i, hi, j, ⟨hj, ha⟩, rfl⟩

/-- The image of the query under an assignment. -/
def img (h : ℕ → ℕ) : Finset Fact := (redQuery n).toFinset.image (Atom.ground h)

theorem mem_img (h : ℕ → ℕ) (F : Fact) : F ∈ img n h ↔
    (∃ k < n + 1, F = ⟨2*k, [h 0, h 0]⟩) ∨
    (∃ i < n, F = ⟨2*i+1, [h 0, h (i+1)]⟩) ∨
    (∃ i < n, ∃ m < n, F = ⟨2*m+1, [h (i+1), h (i+1)]⟩) ∨
    (∃ i < n, ∃ k < n + 1, k ≠ i ∧ F = ⟨2*k, [h (i+1), h (i+1)]⟩) := by
  simp only [img, Finset.mem_image, List.mem_toFinset, mem_redQuery]
  constructor
  · rintro ⟨a, (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩), rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, m, hm, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, hki, rfl⟩))
  · rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩)
    · exact ⟨_, Or.inl ⟨k, hk, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨i, hi, m, hm, rfl⟩)), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, hki, rfl⟩)), rfl⟩


theorem img_congr {h h' : ℕ → ℕ} (h0 : h 0 = h' 0) (hi : ∀ i < n, h (i+1) = h' (i+1)) :
    img n h = img n h' := by
  ext F
  rw [mem_img, mem_img, h0]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨i, hi', rfl⟩ | ⟨i, hi', m, hm, rfl⟩ | ⟨i, hi', k, hk, hki, rfl⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi', by rw [hi i hi']⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi', m, hm, by rw [hi i hi']⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi', k, hk, hki, by rw [hi i hi']⟩))
  · rintro (⟨k, hk, rfl⟩ | ⟨i, hi', rfl⟩ | ⟨i, hi', m, hm, rfl⟩ | ⟨i, hi', k, hk, hki, rfl⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi', by rw [hi i hi']⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi', m, hm, by rw [hi i hi']⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi', k, hk, hki, by rw [hi i hi']⟩))

/-- The collapsing assignment onto the constant `j + 1`. -/
def hS (j : ℕ) : ℕ → ℕ := fun _ => j + 1

/-- The assignment `x ↦ 0`, `y_i ↦ f i + 1`. -/
def hI (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => f v + 1

@[simp] theorem hS_apply (j v : ℕ) : hS j v = j + 1 := rfl
@[simp] theorem hI_zero (f : ℕ → ℕ) : hI f 0 = 0 := rfl
@[simp] theorem hI_succ (f : ℕ → ℕ) (v : ℕ) : hI f (v + 1) = f v + 1 := rfl

section Classify

variable (A : List (List Bool))

/-- The database as a finite set. -/
abbrev DB : Finset Fact := (redDB A).toFinset

theorem classify (h : ℕ → ℕ) (hv : img A.length h ⊆ DB A) :
    (∃ j < A.length, img A.length h = img A.length (hS j)) ∨
    (∃ f : ℕ → ℕ, (∀ i < A.length, f i < A.length ∧ adj A i (f i)) ∧
      img A.length h = img A.length (hI f)) := by
  set n := A.length with hn
  have mem : ∀ F, F ∈ img n h → F ∈ redDB A := fun F hF => List.mem_toFinset.mp (hv hF)
  have h0 := mem ⟨0, [h 0, h 0]⟩ ((mem_img n h _).mpr (Or.inl ⟨0, by omega, rfl⟩))
  rw [mem_redDB] at h0
  simp only [Fact.mk.injEq, List.cons.injEq, and_true] at h0
  rcases h0 with ⟨k, -, -, h00, -⟩ | ⟨j, hj, k, -, -, hj0, -⟩ | ⟨j, -, m, -, hm, -⟩ |
      ⟨i, -, j, -, -, hi, -⟩
  · -- `x ↦ 0`
    right
    have hub : ∀ i < n, ∃ j < n, adj A i j ∧ h (i+1) = j + 1 := by
      intro i hi
      have := mem ⟨2*i+1, [h 0, h (i+1)]⟩ ((mem_img n h _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      rw [mem_redDB] at this
      simp only [Fact.mk.injEq, List.cons.injEq, and_true] at this
      rcases this with ⟨k, -, hk, -⟩ | ⟨j, -, k, -, hk, -⟩ | ⟨j, -, m, -, -, hj', -⟩ |
          ⟨i', -, j, hj, ha, hi', -, hj'⟩
      · omega
      · omega
      · omega
      · have : i' = i := by omega
        subst this
        exact ⟨j, hj, ha, hj'⟩
    refine ⟨fun i => h (i+1) - 1, fun i hi => ?_, img_congr n (by simp [h00]) fun i hi => ?_⟩
    · obtain ⟨j, hj, ha, he⟩ := hub i hi
      simp only [he, Nat.add_sub_cancel]
      exact ⟨hj, ha⟩
    · obtain ⟨j, hj, ha, he⟩ := hub i hi
      simp [he]
  · -- `x ↦ j + 1`
    left
    refine ⟨j, hj, img_congr n (by simp [hj0]) fun i hi => ?_⟩
    have := mem ⟨2*i+1, [h 0, h (i+1)]⟩ ((mem_img n h _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    rw [mem_redDB] at this
    simp only [Fact.mk.injEq, List.cons.injEq, and_true] at this
    rcases this with ⟨k, -, hk, -⟩ | ⟨j', -, k, -, hk, -⟩ | ⟨j', -, m, -, -, h1, h2⟩ |
        ⟨i', -, j', -, -, -, h1, -⟩
    · omega
    · omega
    · simp only [hS_apply]; omega
    · omega
  · omega
  · omega


theorem img_hS_subset {j : ℕ} (hj : j < A.length) : img A.length (hS j) ⊆ DB A := by
  intro F hF
  rw [List.mem_toFinset, mem_redDB]
  rw [mem_img] at hF
  simp only [hS_apply] at hF
  rcases hF with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, -, rfl⟩
  · exact Or.inr (Or.inl ⟨j, hj, k, hk, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, i, hi, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, m, hm, rfl⟩))
  · exact Or.inr (Or.inl ⟨j, hj, k, hk, rfl⟩)

theorem img_hI_subset {f : ℕ → ℕ} (hf : ∀ i < A.length, f i < A.length ∧ adj A i (f i)) :
    img A.length (hI f) ⊆ DB A := by
  intro F hF
  rw [List.mem_toFinset, mem_redDB]
  rw [mem_img] at hF
  simp only [hI_zero, hI_succ] at hF
  rcases hF with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, -, rfl⟩
  · exact Or.inl ⟨k, hk, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, f i, (hf i hi).1, (hf i hi).2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨f i, (hf i hi).1, m, hm, rfl⟩))
  · exact Or.inr (Or.inl ⟨f i, (hf i hi).1, k, hk, rfl⟩)

end Classify

/-! ### Containments between the images -/

theorem zero_mem_hI (f : ℕ → ℕ) : (⟨0, [0, 0]⟩ : Fact) ∈ img n (hI f) :=
  (mem_img n _ _).mpr (Or.inl ⟨0, by omega, rfl⟩)

theorem zero_not_mem_hS (j : ℕ) : (⟨0, [0, 0]⟩ : Fact) ∉ img n (hS j) := by
  rw [mem_img]
  simp only [hS_apply, Fact.mk.injEq, List.cons.injEq, and_true]
  rintro (⟨k, -, -, h⟩ | ⟨i, -, -, h, -⟩ | ⟨i, -, m, -, -, h⟩ | ⟨i, -, k, -, -, -, h⟩) <;> omega

theorem hI_not_subset_hS (f : ℕ → ℕ) (j : ℕ) : ¬ img n (hI f) ⊆ img n (hS j) :=
  fun h => zero_not_mem_hS n j (h (zero_mem_hI n f))

theorem hS_ne_hI (f : ℕ → ℕ) (j : ℕ) : img n (hS j) ≠ img n (hI f) :=
  fun h => hI_not_subset_hS n f j h.symm.subset

theorem hS_subset_hS {j j' : ℕ} (h : img n (hS j') ⊆ img n (hS j)) : j' = j := by
  have := h ((mem_img n _ _).mpr (Or.inl ⟨0, by omega, rfl⟩))
  rw [mem_img] at this
  rcases this with ⟨k, -, h⟩ | ⟨i, -, h⟩ | ⟨i, -, m, -, h⟩ | ⟨i, -, k, -, -, h⟩ <;>
    simp only [hS_apply, Fact.mk.injEq, List.cons.injEq, and_true] at h <;> omega

theorem hI_subset_hI {f g : ℕ → ℕ} (h : img n (hI g) ⊆ img n (hI f)) :
    ∀ i < n, g i = f i := by
  intro i hi
  have := h ((mem_img n _ _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  rw [mem_img] at this
  rcases this with ⟨k, -, h⟩ | ⟨i', -, h⟩ | ⟨i', -, m, -, h⟩ | ⟨i', -, k, -, -, h⟩ <;>
    simp only [hI_zero, hI_succ, Fact.mk.injEq, List.cons.injEq, and_true] at h
  · omega
  · have : i' = i := by omega
    subst this
    omega
  · omega
  · omega

theorem hS_not_subset_hI_of_injective {f : ℕ → ℕ} {j : ℕ} {i₀ : ℕ} (hi₀ : i₀ < n)
    (hfi₀ : f i₀ = j) (hinj : ∀ i < n, f i = j → i = i₀) :
    ¬ img n (hS j) ⊆ img n (hI f) := by
  intro h
  have := h ((mem_img n _ _).mpr (Or.inl ⟨i₀, by omega, rfl⟩))
  rw [mem_img] at this
  simp only [hS_apply, hI_zero, hI_succ, Fact.mk.injEq, List.cons.injEq, and_true] at this
  rcases this with ⟨k, -, -, h1⟩ | ⟨i, -, h1, -⟩ | ⟨i, -, m, -, h1, -⟩ | ⟨i, hi, k, -, hki, h1, h2⟩
  · omega
  · omega
  · omega
  · have := hinj i hi (by omega)
    omega

theorem hS_subset_hI_of_collision {f : ℕ → ℕ} {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (hne : i ≠ i') (hff : f i = f i') : img n (hS (f i)) ⊆ img n (hI f) := by
  intro F hF
  rw [mem_img] at hF ⊢
  simp only [hS_apply, hI_zero, hI_succ] at hF ⊢
  rcases hF with ⟨k, hk, rfl⟩ | ⟨i₁, hi₁, rfl⟩ | ⟨i₁, -, m, hm, rfl⟩ | ⟨i₁, -, k, hk, -, rfl⟩
  · by_cases hki : k = i
    · exact Or.inr (Or.inr (Or.inr ⟨i', hi', k, hk, by omega, by rw [hff]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, hki, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, i₁, hi₁, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, m, hm, rfl⟩))
  · by_cases hki : k = i
    · exact Or.inr (Or.inr (Or.inr ⟨i', hi', k, hk, by omega, by rw [hff]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, hki, rfl⟩))

/-! ### Minimal supports are images that contain no other image -/

theorem sat_iff (M : Finset Fact) : Sat M (redQuery n) ↔ ∃ h, img n h ⊆ M := by
  simp only [Sat, CQ.atoms, img, Finset.image_subset_iff]

theorem isMinimalSupport_iff (M : Finset Fact) : IsMinimalSupport (redQuery n) M ↔
    (∃ h, img n h = M) ∧ ∀ h, img n h ⊆ M → img n h = M := by
  unfold IsMinimalSupport
  simp only [sat_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, hmin⟩
    have key : ∀ h', img n h' ⊆ M → img n h' = M := by
      intro h' hh'
      by_contra hne
      exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hh', hne⟩) ⟨h', le_rfl⟩
    exact ⟨⟨h, key h hh⟩, key⟩
  · rintro ⟨⟨h, rfl⟩, hmin⟩
    refine ⟨⟨h, le_rfl⟩, fun M' hM' ⟨h', hh'⟩ => ?_⟩
    have := hmin h' (hh'.trans hM'.subset)
    rw [this] at hh'
    exact (Finset.ssubset_iff_subset_ne.mp hM').2 (le_antisymm hM'.subset hh')


/-! ### The minimal supports -/

/-- A permutation of `Fin n` as a function on `ℕ`. -/
def permFun {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ → ℕ :=
  fun i => if h : i < m then (σ ⟨i, h⟩ : ℕ) else 0

theorem permFun_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) {i : ℕ} (hi : i < m) : permFun σ i < m := by
  simp [permFun, hi]

section Main

variable (A : List (List Bool))

/-- The predicate of the permanent. -/
def Good (σ : Equiv.Perm (Fin A.length)) : Prop := ∀ i : Fin A.length, adj A i (σ i)

instance (σ : Equiv.Perm (Fin A.length)) : Decidable (Good A σ) := by
  unfold Good adj; infer_instance

theorem good_permFun {σ : Equiv.Perm (Fin A.length)} (hσ : Good A σ) :
    ∀ i < A.length, permFun σ i < A.length ∧ adj A i (permFun σ i) := by
  intro i hi
  refine ⟨permFun_lt σ hi, ?_⟩
  have := hσ ⟨i, hi⟩
  simpa [permFun, hi] using this

theorem mem_minimalSupports_iff (M : Finset Fact) :
    M ∈ minimalSupports (redQuery A.length) (DB A) ↔
      (∃ j < A.length, M = img A.length (hS j)) ∨
      (∃ σ : Equiv.Perm (Fin A.length), Good A σ ∧ M = img A.length (hI (permFun σ))) := by
  rw [minimalSupports, Finset.mem_filter, Finset.mem_powerset, isMinimalSupport_iff]
  constructor
  · rintro ⟨hMD, ⟨h, rfl⟩, hmin⟩
    rcases classify A h hMD with ⟨j, hj, he⟩ | ⟨f, hf, he⟩
    · exact Or.inl ⟨j, hj, he⟩
    · right
      rw [he] at hmin ⊢
      -- `f` is injective on `[0, A.length)`
      have hinj : ∀ i < A.length, ∀ i' < A.length, f i = f i' → i = i' := by
        intro i hi i' hi' hff
        by_contra hne
        have := hmin (hS (f i)) (hS_subset_hI_of_collision A.length hi hi' hne hff)
        exact hS_ne_hI A.length f (f i) this
      let g : Fin A.length → Fin A.length := fun i => ⟨f i, (hf i i.2).1⟩
      have hg : Function.Injective g := fun i i' h =>
        Fin.ext (hinj i i.2 i' i'.2 (congrArg Fin.val h))
      let σ : Equiv.Perm (Fin A.length) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
      have hσf : ∀ i < A.length, permFun σ i = f i := by
        intro i hi
        simp [permFun, hi, σ, g]
      refine ⟨σ, fun i => ?_, img_congr A.length rfl fun i hi => by simp [hσf i hi]⟩
      have := (hf i i.2).2
      rw [← hσf i i.2] at this
      simpa [permFun] using this
  · rintro (⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · refine ⟨img_hS_subset A hj, ⟨_, rfl⟩, fun h hh => ?_⟩
      rcases classify A h (hh.trans (img_hS_subset A hj)) with ⟨j', -, he⟩ | ⟨f, -, he⟩
      · rw [he] at hh ⊢
        rw [hS_subset_hS A.length hh]
      · rw [he] at hh
        exact absurd hh (hI_not_subset_hS A.length f j)
    · have hgood := good_permFun A hσ
      refine ⟨img_hI_subset A hgood, ⟨_, rfl⟩, fun h hh => ?_⟩
      rcases classify A h (hh.trans (img_hI_subset A hgood)) with ⟨j, hj, he⟩ | ⟨f, -, he⟩
      · rw [he] at hh
        exfalso
        let i₀ : Fin A.length := σ.symm ⟨j, hj⟩
        refine hS_not_subset_hI_of_injective A.length (f := permFun σ) (j := j) (i₀ := i₀) i₀.2
          ?_ ?_ hh
        · simp [permFun, i₀]
        · intro i hi hfi
          have : σ ⟨i, hi⟩ = ⟨j, hj⟩ := Fin.ext (by simpa [permFun, hi] using hfi)
          have := congrArg Fin.val (σ.eq_symm_apply.mpr this)
          simpa [i₀] using this
      · rw [he] at hh ⊢
        exact img_congr A.length rfl fun i hi => by simp [hI_subset_hI A.length hh i hi]

theorem minimalSupports_eq :
    minimalSupports (redQuery A.length) (DB A) =
      (Finset.range A.length).image (fun j => img A.length (hS j)) ∪
      (Finset.univ.filter (Good A)).image (fun σ => img A.length (hI (permFun σ))) := by
  ext M
  rw [mem_minimalSupports_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨σ, hσ, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨σ, hσ, rfl⟩

theorem card_minimalSupports :
    (minimalSupports (redQuery A.length) (DB A)).card = A.length + ZeroOnePermanent A := by
  rw [minimalSupports_eq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injective, Finset.card_range,
      zeroOnePermanent_eq_card]
    · congr 1
      congr 1
      ext σ
      simp only [Good, adj, Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall_congr' fun i => ?_
      rw [List.getD_eq_getElem _ _ i.2]
      rfl
    · intro σ τ h
      have := hI_subset_hI A.length h.symm.subset
      ext i
      have := this i i.2
      simpa [permFun] using this.symm
    · intro j _ j' _ h
      exact (hS_subset_hS A.length h.subset)
  · rw [Finset.disjoint_left]
    intro M hM hM'
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hM hM'
    obtain ⟨j, -, rfl⟩ := hM
    obtain ⟨σ, -, h⟩ := hM'
    exact hS_ne_hI A.length _ j h.symm

end Main


/-! ### Well-formedness -/

theorem mem_vars2 (r a b v : ℕ) :
    v ∈ Atom.vars ⟨r, [.var a, .var b]⟩ ↔ v = a ∨ v = b := by
  simp [Atom.vars]

/-- The root of the join tree: `R₀(x, x)`. -/
def root : Atom := ⟨0, [.var 0, .var 0]⟩

/-- The hub atom `E_i(x, y_i)`. -/
def hub (i : ℕ) : Atom := ⟨2*i+1, [.var 0, .var (i+1)]⟩

/-- Parent in the join tree. -/
def par (a : Atom) : Atom :=
  match a.args with
  | Term.var (i+1) :: _ => hub i
  | _ => root

/-- Depth in the join tree. -/
def rank (a : Atom) : ℕ :=
  if a = root then 0 else
  match a.args with
  | Term.var (_+1) :: _ => 2
  | _ => 1

/-- The atom whose children are the other atoms containing a variable. -/
def center : ℕ → Atom
  | 0 => root
  | i+1 => hub i

theorem isAcyclic_redQuery : IsAcyclic (redQuery n) := by
  have hmem : ∀ a, a ∈ (redQuery n).atoms ↔ a ∈ redQuery n := fun a => List.mem_toFinset
  have hroot : root ∈ (redQuery n).atoms := (hmem _).mpr ((mem_redQuery n _).mpr
    (Or.inl ⟨0, by omega, rfl⟩))
  have hhub : ∀ i < n, hub i ∈ (redQuery n).atoms := fun i hi => (hmem _).mpr
    ((mem_redQuery n _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  refine isAcyclic_of_parent (redQuery n) root hroot par rank center ?_ ?_ ?_ ?_
  · intro a ha
    rw [hmem, mem_redQuery] at ha
    rcases ha with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩
    · exact hroot
    · exact hroot
    · exact hhub i hi
    · exact hhub i hi
  · intro a ha hne
    rw [hmem, mem_redQuery] at ha
    rcases ha with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩
    · simp [rank, par, hne]
    · simp [rank, par, root]
    · simp [rank, par, hub, root]
    · simp [rank, par, hub, root]
  · intro a ha v hv
    rw [hmem, mem_redQuery] at ha
    rcases ha with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩
    · rw [mem_vars2] at hv
      have : v = 0 := by omega
      subst this
      by_cases hk0 : k = 0
      · subst hk0; left; rfl
      · right; refine ⟨?_, rfl⟩
        simp [root]; omega
    · rw [mem_vars2] at hv
      rcases hv with rfl | rfl
      · right; refine ⟨?_, rfl⟩
        simp [root]
      · left; rfl
    · rw [mem_vars2] at hv
      have : v = i + 1 := by omega
      subst this
      right; refine ⟨?_, rfl⟩
      simp [root]
    · rw [mem_vars2] at hv
      have : v = i + 1 := by omega
      subst this
      right; refine ⟨?_, rfl⟩
      simp [root]
  · intro a _ v _
    cases v with
    | zero => simp [center, root, mem_vars2]
    | succ i => simp [center, hub, mem_vars2]

theorem wellFormed_red (A : List (List Bool)) : (red A).WellFormed := by
  have h2 : ∀ p ∈ (red A).signature, p.2 = 2 := by
    intro p hp
    simp only [MSInstance.signature, red, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨a, ha, rfl⟩ | ⟨F, hF, rfl⟩
    · rw [mem_redQuery] at ha
      rcases ha with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, m, hm, rfl⟩ | ⟨i, hi, k, hk, hki, rfl⟩ <;>
        rfl
    · rw [mem_redDB] at hF
      rcases hF with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨j, hj, m, hm, rfl⟩ |
          ⟨i, hi, j, hj, ha, rfl⟩ <;> rfl
  refine ⟨fun p hp p' hp' _ => by rw [h2 p hp, h2 p' hp'], fun p hp => by rw [h2 p hp]; omega,
    isAcyclic_redQuery A.length⟩

theorem msCount_red (w : Param) (A : List (List Bool)) :
    msCount w (red A) = A.length + ZeroOnePermanent A := by
  unfold msCount
  split
  · exact card_minimalSupports A
  · exact absurd (wellFormed_red A) ‹_›

end Proof
