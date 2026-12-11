import Mathlib

/-!
# The diamond graph of a 0/1 matrix, and its rows

For a list `R` of entries `(i, j)` (the `1`-entries of a matrix) and the size `n`, the graph has

* top nodes `top r` for `r ≤ |R|` and a final node `fin`, with `top |R| → fin`;
* for each row `r < |R|` (entry `R[r] = (i, j)`), nine row nodes `row r 0, …, row r 8` joined
  both ways in a line, with `top r → row r 0`, `top r → row r 8`,
  `row r 0 → top (r+1)`, `row r 8 → top (r+1)`;
* clause nodes `cu i`, `cv j` (`i, j < n`), with detours `row r 2 → cu i → row r 3` and
  `row r 5 → cv j → row r 6`.

This is the construction of [Sipser, Theorem 7.46] with one variable per entry and one clause per
row and per column of the matrix; all clauses are positive.

In a Hamiltonian path from `top 0` to `fin`, every row is traversed from `row r 0` to `row r 8`
(possibly with detours) or backwards from `row r 8` to `row r 0` (without detours)
(`row_cases`).
-/

namespace Proof

/-- The nodes of the diamond graph. -/
inductive Node
  | top (r : ℕ)
  | row (r a : ℕ)
  | cu (i : ℕ)
  | cv (j : ℕ)
  | fin
  deriving DecidableEq

namespace Diam

variable (R : List (ℕ × ℕ)) (n : ℕ)

/-- The row index of entry `r`. -/
def rU (r : ℕ) : ℕ := (R.getD r (0, 0)).1

/-- The column index of entry `r`. -/
def rV (r : ℕ) : ℕ := (R.getD r (0, 0)).2

/-- The arcs of the diamond graph. -/
def IsEdge : Node → Node → Prop
  | .top r, .row r' a => r' = r ∧ r < R.length ∧ (a = 0 ∨ a = 8)
  | .top r, .fin => r = R.length
  | .row r a, .top r' => r' = r + 1 ∧ r < R.length ∧ (a = 0 ∨ a = 8)
  | .row r a, .row r' a' =>
      r' = r ∧ r < R.length ∧ ((a < 8 ∧ a' = a + 1) ∨ (a' < 8 ∧ a = a' + 1))
  | .row r a, .cu i => r < R.length ∧ a = 2 ∧ rU R r = i
  | .row r a, .cv j => r < R.length ∧ a = 5 ∧ rV R r = j
  | .cu i, .row r a => r < R.length ∧ a = 3 ∧ rU R r = i
  | .cv j, .row r a => r < R.length ∧ a = 6 ∧ rV R r = j
  | _, _ => False

/-- The nodes of the diamond graph. -/
def Vset : Finset Node :=
  (Finset.range (R.length + 1)).image Node.top ∪
    ((Finset.range R.length ×ˢ Finset.range 9).image fun p => Node.row p.1 p.2) ∪
    (Finset.range n).image Node.cu ∪ (Finset.range n).image Node.cv ∪ {Node.fin}

variable {R n}

lemma top_mem {r : ℕ} (hr : r ≤ R.length) : Node.top r ∈ Vset R n := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, Finset.mem_range]; left; left; left; left
  exact ⟨r, by omega, rfl⟩

lemma row_mem {r a : ℕ} (hr : r < R.length) (ha : a ≤ 8) : Node.row r a ∈ Vset R n := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product]
  left; left; left; right
  exact ⟨(r, a), ⟨hr, by omega⟩, rfl⟩

lemma cu_mem {i : ℕ} (hi : i < n) : Node.cu i ∈ Vset R n := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, Finset.mem_range]; left; left; right
  exact ⟨i, hi, rfl⟩

lemma cv_mem {j : ℕ} (hj : j < n) : Node.cv j ∈ Vset R n := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, Finset.mem_range]; left; right
  exact ⟨j, hj, rfl⟩

lemma fin_mem : Node.fin ∈ Vset R n := by simp [Vset]

lemma mem_Vset {v : Node} : v ∈ Vset R n ↔
    (∃ r ≤ R.length, v = .top r) ∨ (∃ r < R.length, ∃ a ≤ 8, v = .row r a) ∨
      (∃ i < n, v = .cu i) ∨ (∃ j < n, v = .cv j) ∨ v = .fin := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ((((⟨r, hr, rfl⟩ | ⟨r, a, ⟨hr, ha⟩, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | rfl)
    · exact Or.inl ⟨r, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨r, hr, a, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, a, ha, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, by omega, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, a, ⟨hr, by omega⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    · exact Or.inr rfl

/-- The entries of `R` are in range. -/
def InRange (R : List (ℕ × ℕ)) (n : ℕ) : Prop := ∀ r < R.length, rU R r < n ∧ rV R r < n

lemma IsEdge.mem_left (hR : InRange R n) {x y : Node} (h : IsEdge R x y) : x ∈ Vset R n := by
  cases x <;> cases y <;> simp only [IsEdge] at h
  all_goals first
    | exact top_mem (by omega)
    | exact row_mem (by omega) (by omega)
    | exact cu_mem (h.2.2 ▸ (hR _ h.1).1)
    | exact cv_mem (h.2.2 ▸ (hR _ h.1).2)

lemma IsEdge.mem_right (hR : InRange R n) {x y : Node} (h : IsEdge R x y) : y ∈ Vset R n := by
  cases x <;> cases y <;> simp only [IsEdge] at h
  all_goals first
    | exact fin_mem
    | exact top_mem (by omega)
    | exact row_mem (by omega) (by omega)
    | exact cu_mem (h.2.2 ▸ (hR _ h.1).1)
    | exact cv_mem (h.2.2 ▸ (hR _ h.1).2)

lemma IsEdge.ne {x y : Node} (h : IsEdge R x y) : x ≠ y := by
  rintro rfl
  cases x <;> simp only [IsEdge] at h <;> omega

/-! ### Neighbours -/

lemma out_top {r : ℕ} {y : Node} (h : IsEdge R (.top r) y) :
    y = .row r 0 ∨ y = .row r 8 ∨ (r = R.length ∧ y = .fin) := by
  cases y <;> simp only [IsEdge] at h
  · obtain ⟨rfl, -, rfl | rfl⟩ := h <;> simp
  · exact Or.inr (Or.inr ⟨h, rfl⟩)

lemma out_row {r a : ℕ} {y : Node} (h : IsEdge R (.row r a) y) :
    (a < 8 ∧ y = .row r (a + 1)) ∨ (0 < a ∧ y = .row r (a - 1)) ∨
      ((a = 0 ∨ a = 8) ∧ y = .top (r + 1)) ∨ (a = 2 ∧ y = .cu (rU R r)) ∨
      (a = 5 ∧ y = .cv (rV R r)) := by
  cases y <;> simp only [IsEdge] at h
  · obtain ⟨rfl, -, h⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  · obtain ⟨rfl, -, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, by simp⟩)
  · obtain ⟨-, rfl, rfl⟩ := h; simp
  · obtain ⟨-, rfl, rfl⟩ := h; simp

lemma in_row {r a : ℕ} {x : Node} (h : IsEdge R x (.row r a)) :
    (a < 8 ∧ x = .row r (a + 1)) ∨ (0 < a ∧ x = .row r (a - 1)) ∨
      ((a = 0 ∨ a = 8) ∧ x = .top r) ∨ (a = 3 ∧ x = .cu (rU R r)) ∨
      (a = 6 ∧ x = .cv (rV R r)) := by
  cases x <;> simp only [IsEdge] at h
  · obtain ⟨rfl, -, h⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  · rename_i r' a'
    obtain ⟨rfl, -, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := h
    · exact Or.inr (Or.inl ⟨by omega, by simp⟩)
    · exact Or.inl ⟨h1, rfl⟩
  · obtain ⟨-, rfl, rfl⟩ := h; simp
  · obtain ⟨-, rfl, rfl⟩ := h; simp

lemma out_cu {i : ℕ} {y : Node} (h : IsEdge R (.cu i) y) :
    ∃ r < R.length, rU R r = i ∧ y = .row r 3 := by
  cases y <;> simp only [IsEdge] at h
  obtain ⟨h1, rfl, h3⟩ := h
  exact ⟨_, h1, h3, rfl⟩

lemma in_cu {i : ℕ} {x : Node} (h : IsEdge R x (.cu i)) :
    ∃ r < R.length, rU R r = i ∧ x = .row r 2 := by
  cases x <;> simp only [IsEdge] at h
  obtain ⟨h1, rfl, h3⟩ := h
  exact ⟨_, h1, h3, rfl⟩

lemma out_cv {j : ℕ} {y : Node} (h : IsEdge R (.cv j) y) :
    ∃ r < R.length, rV R r = j ∧ y = .row r 6 := by
  cases y <;> simp only [IsEdge] at h
  obtain ⟨h1, rfl, h3⟩ := h
  exact ⟨_, h1, h3, rfl⟩

lemma in_cv {j : ℕ} {x : Node} (h : IsEdge R x (.cv j)) :
    ∃ r < R.length, rV R r = j ∧ x = .row r 5 := by
  cases x <;> simp only [IsEdge] at h
  obtain ⟨h1, rfl, h3⟩ := h
  exact ⟨_, h1, h3, rfl⟩

lemma not_out_fin {y : Node} (h : IsEdge R .fin y) : False := by
  cases y <;> simp only [IsEdge] at h

lemma not_in_top0 {x : Node} (h : IsEdge R x (.top 0)) : False := by
  cases x <;> simp only [IsEdge] at h; omega

/-! ### Hamiltonian paths through the rows -/

variable (R n) in
/-- The arcs `used x y` of a Hamiltonian path from `top 0` to `fin`, through their local
properties: they are arcs, every node has at most one successor and one predecessor, every node
but `fin` has a successor, every node but `top 0` has a predecessor, and no two arcs are
opposite. -/
structure Ham (used : Node → Node → Prop) : Prop where
  edge : ∀ {x y}, used x y → IsEdge R x y
  su : ∀ {x y y'}, used x y → used x y' → y = y'
  pu : ∀ {x x' y}, used x y → used x' y → x = x'
  se : ∀ v ∈ Vset R n, v ≠ .fin → ∃ y, used v y
  pe : ∀ v ∈ Vset R n, v ≠ .top 0 → ∃ x, used x v
  nb : ∀ {x y}, used x y → ¬ used y x

variable {used : Node → Node → Prop}

/-- The forward traversal of a row, with optional detours. -/
def Fwd (used : Node → Node → Prop) (R : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  used (.top r) (.row r 0) ∧ used (.row r 0) (.row r 1) ∧ used (.row r 1) (.row r 2) ∧
    (used (.row r 2) (.row r 3) ∨
      (used (.row r 2) (.cu (rU R r)) ∧ used (.cu (rU R r)) (.row r 3))) ∧
    used (.row r 3) (.row r 4) ∧ used (.row r 4) (.row r 5) ∧
    (used (.row r 5) (.row r 6) ∨
      (used (.row r 5) (.cv (rV R r)) ∧ used (.cv (rV R r)) (.row r 6))) ∧
    used (.row r 6) (.row r 7) ∧ used (.row r 7) (.row r 8) ∧ used (.row r 8) (.top (r + 1))

/-- The backward traversal of a row. -/
def Bwd (used : Node → Node → Prop) (r : ℕ) : Prop :=
  used (.top r) (.row r 8) ∧ used (.row r 8) (.row r 7) ∧ used (.row r 7) (.row r 6) ∧
    used (.row r 6) (.row r 5) ∧ used (.row r 5) (.row r 4) ∧ used (.row r 4) (.row r 3) ∧
    used (.row r 3) (.row r 2) ∧ used (.row r 2) (.row r 1) ∧ used (.row r 1) (.row r 0) ∧
    used (.row r 0) (.top (r + 1))

theorem row_cases (h : Ham R n used) {r : ℕ} (hr : r < R.length) :
    Fwd used R r ∨ Bwd used r := by
  -- successors and predecessors of the row nodes
  have out : ∀ a ≤ 8, ∃ y, used (.row r a) y ∧ IsEdge R (.row r a) y := fun a ha => by
    obtain ⟨y, hy⟩ := h.se _ (row_mem hr ha) (by simp)
    exact ⟨y, hy, h.edge hy⟩
  have inn : ∀ a ≤ 8, ∃ x, used x (.row r a) ∧ IsEdge R x (.row r a) := fun a ha => by
    obtain ⟨x, hx⟩ := h.pe _ (row_mem hr ha) (by simp)
    exact ⟨x, hx, h.edge hx⟩
  obtain ⟨yT, hyT⟩ := h.se _ (top_mem (n := n) hr.le) (by simp)
  rcases out_top (h.edge hyT) with rfl | rfl | ⟨hrl, -⟩
  · -- forward
    left
    have a1 : used (.row r 0) (.row r 1) := by
      obtain ⟨y, hy, he⟩ := out 0 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exfalso
        obtain ⟨x, hx, hex⟩ := inn 1 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
          try (exfalso; omega)
        · obtain ⟨z, hz, hez⟩ := out 1 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact h.nb hx hz
          · exact absurd (h.pu hz hyT) (by simp)
        · exact absurd (h.su hx hy) (by simp)
    have a2 : used (.row r 1) (.row r 2) := by
      obtain ⟨y, hy, he⟩ := out 1 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exact absurd hy (h.nb a1)
    have a3 : used (.row r 2) (.row r 3) ∨
        (used (.row r 2) (.cu (rU R r)) ∧ used (.cu (rU R r)) (.row r 3)) := by
      obtain ⟨y, hy, he⟩ := out 2 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact Or.inl hy
      · exact absurd hy (h.nb a2)
      · refine Or.inr ⟨hy, ?_⟩
        obtain ⟨x, hx, hex⟩ := inn 3 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ <;>
          try (exfalso; omega)
        · exfalso
          obtain ⟨z, hz, hez⟩ := out 3 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact h.nb hx hz
          · exact absurd (h.pu hz a2) (by simp)
        · exact absurd (h.su hx hy) (by simp)
        · exact hx
    have a4 : used (.row r 3) (.row r 4) := by
      obtain ⟨y, hy, he⟩ := out 3 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exact absurd (h.pu hy a2) (by simp)
    have a5 : used (.row r 4) (.row r 5) := by
      obtain ⟨y, hy, he⟩ := out 4 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exact absurd hy (h.nb a4)
    have a6 : used (.row r 5) (.row r 6) ∨
        (used (.row r 5) (.cv (rV R r)) ∧ used (.cv (rV R r)) (.row r 6)) := by
      obtain ⟨y, hy, he⟩ := out 5 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ <;>
        try (exfalso; omega)
      · exact Or.inl hy
      · exact absurd hy (h.nb a5)
      · refine Or.inr ⟨hy, ?_⟩
        obtain ⟨x, hx, hex⟩ := inn 6 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ <;>
          try (exfalso; omega)
        · exfalso
          obtain ⟨z, hz, hez⟩ := out 6 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact h.nb hx hz
          · exact absurd (h.pu hz a5) (by simp)
        · exact absurd (h.su hx hy) (by simp)
        · exact hx
    have a7 : used (.row r 6) (.row r 7) := by
      obtain ⟨y, hy, he⟩ := out 6 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exact absurd (h.pu hy a5) (by simp)
    have a8 : used (.row r 7) (.row r 8) := by
      obtain ⟨y, hy, he⟩ := out 7 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exact absurd hy (h.nb a7)
    have a9 : used (.row r 8) (.top (r + 1)) := by
      obtain ⟨y, hy, he⟩ := out 8 (by omega)
      rcases out_row he with ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb a8)
      · exact hy
    exact ⟨hyT, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · -- backward
    right
    have b1 : used (.row r 8) (.row r 7) := by
      obtain ⟨y, hy, he⟩ := out 8 (by omega)
      rcases out_row he with ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact hy
      · exfalso
        obtain ⟨x, hx, hex⟩ := inn 7 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
          try (exfalso; omega)
        · exact absurd (h.su hx hy) (by simp)
        · obtain ⟨z, hz, hez⟩ := out 7 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact absurd (h.pu hz hyT) (by simp)
          · exact h.nb hx hz
    have b2 : used (.row r 7) (.row r 6) := by
      obtain ⟨y, hy, he⟩ := out 7 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b1)
      · exact hy
    have b3 : used (.row r 6) (.row r 5) := by
      obtain ⟨y, hy, he⟩ := out 6 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b2)
      · exact hy
    have b4 : used (.row r 5) (.row r 4) := by
      obtain ⟨y, hy, he⟩ := out 5 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b3)
      · exact hy
      · exfalso
        obtain ⟨x, hx, hex⟩ := inn 4 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
          try (exfalso; omega)
        · exact absurd (h.su hx hy) (by simp)
        · obtain ⟨z, hz, hez⟩ := out 4 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact absurd (h.pu hz b3) (by simp)
          · exact h.nb hx hz
    have b5 : used (.row r 4) (.row r 3) := by
      obtain ⟨y, hy, he⟩ := out 4 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b4)
      · exact hy
    have b6 : used (.row r 3) (.row r 2) := by
      obtain ⟨y, hy, he⟩ := out 3 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b5)
      · exact hy
    have b7 : used (.row r 2) (.row r 1) := by
      obtain ⟨y, hy, he⟩ := out 2 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b6)
      · exact hy
      · exfalso
        obtain ⟨x, hx, hex⟩ := inn 1 (by omega)
        rcases in_row hex with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
          try (exfalso; omega)
        · exact absurd (h.su hx hy) (by simp)
        · obtain ⟨z, hz, hez⟩ := out 1 (by omega)
          rcases out_row hez with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            try (exfalso; omega)
          · exact absurd (h.pu hz b6) (by simp)
          · exact h.nb hx hz
    have b8 : used (.row r 1) (.row r 0) := by
      obtain ⟨y, hy, he⟩ := out 1 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b7)
      · exact hy
    have b9 : used (.row r 0) (.top (r + 1)) := by
      obtain ⟨y, hy, he⟩ := out 0 (by omega)
      rcases out_row he with ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        try (exfalso; omega)
      · exact absurd hy (h.nb b8)
      · exact hy
    exact ⟨hyT, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  · omega

end Diam

end Proof
