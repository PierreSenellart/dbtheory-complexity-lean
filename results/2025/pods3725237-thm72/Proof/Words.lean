import Mathlib

/-!
# Words encoding corridor tilings

A candidate tiling of a corridor is written as a word

  `▷ R₀ # R₁ # ⋯ # Rₕ ◁`

where each row `Rᵢ` is a nonempty sequence of cells, and each cell lists one bit letter
`(d, β)` for every digit `d` (in the order of the list `ds`), followed by a tile letter.

To reason about the runs of automata on factors of such words, every position of the
word gets a *role* (which row, which cell, which digit), and consecutive roles are related
by an explicit relation `Next`.
-/

namespace VM

/-- The letters. `ma`, `mb`, `mc` are the three marker letters of the query. -/
inductive Letter (A : Type) where
  | start
  | sep
  | fin
  | bit (d : A) (b : Bool)
  | tile (t : A)
  | ma
  | mb
  | mc

/-- A cell: its address (a bit for every digit) and its tile. -/
abbrev Cell (A : Type) := (A → Bool) × A

variable {A : Type} (ds : List A)

/-- The bit letters of an address. -/
def encBits (α : A → Bool) : List (Letter A) := ds.map fun d => .bit d (α d)

/-- The word of a cell. -/
def encCell (c : Cell A) : List (Letter A) := encBits ds c.1 ++ [.tile c.2]

/-- The word of a row. -/
def encRow : List (Cell A) → List (Letter A)
  | [] => []
  | c :: cs => encCell ds c ++ encRow cs

/-- The rows, separated by `#`. -/
def encRows : List (List (Cell A)) → List (Letter A)
  | [] => []
  | [r] => encRow ds r
  | r :: r' :: rs => encRow ds r ++ .sep :: encRows (r' :: rs)

/-- The word of a candidate tiling. -/
def enc (rows : List (List (Cell A))) : List (Letter A) :=
  .start :: (encRows ds rows ++ [.fin])

/-! ## Roles -/

/-- The role of a position of the word. -/
inductive Role (A : Type) where
  | st
  | en
  | sepR (r : ℕ)
  | bitR (r k j : ℕ) (d : A) (c : Cell A)
  | tileR (r k : ℕ) (c : Cell A)

/-- The letter at a position of a given role. -/
def Role.letter : Role A → Letter A
  | .st => .start
  | .en => .fin
  | .sepR _ => .sep
  | .bitR _ _ _ d c => .bit d (c.1 d)
  | .tileR _ _ c => .tile c.2

/-- The roles of the bits of cell `k` of row `r`, from digit index `j` on. -/
def roleBits (r k : ℕ) (c : Cell A) : ℕ → List A → List (Role A)
  | _, [] => []
  | j, d :: ds' => .bitR r k j d c :: roleBits r k c (j + 1) ds'

/-- The roles of cell `k` of row `r`. -/
def roleCell (r k : ℕ) (c : Cell A) : List (Role A) := roleBits r k c 0 ds ++ [.tileR r k c]

/-- The roles of the cells of row `r`, numbered from `k`. -/
def roleRow (r : ℕ) : ℕ → List (Cell A) → List (Role A)
  | _, [] => []
  | k, c :: cs => roleCell ds r k c ++ roleRow r (k + 1) cs

/-- The roles of rows numbered from `r`. -/
def roleRows : ℕ → List (List (Cell A)) → List (Role A)
  | _, [] => []
  | r, [row] => roleRow ds r 0 row
  | r, row :: row' :: rs => roleRow ds r 0 row ++ .sepR r :: roleRows (r + 1) (row' :: rs)

/-- The roles of the whole word. -/
def roleList (rows : List (List (Cell A))) : List (Role A) :=
  .st :: (roleRows ds 0 rows ++ [.en])

/-! ## The roles spell the word -/

theorem map_letter_roleBits (r k : ℕ) (c : Cell A) :
    ∀ (j : ℕ) (ds' : List A), (roleBits r k c j ds').map Role.letter = encBits ds' c.1
  | _, [] => rfl
  | j, d :: ds' => by
    simp only [roleBits, List.map_cons, map_letter_roleBits r k c (j + 1) ds', encBits,
      Role.letter]

theorem map_letter_roleCell (r k : ℕ) (c : Cell A) :
    (roleCell ds r k c).map Role.letter = encCell ds c := by
  simp [roleCell, encCell, map_letter_roleBits, Role.letter]

theorem map_letter_roleRow (r : ℕ) :
    ∀ (k : ℕ) (cs : List (Cell A)), (roleRow ds r k cs).map Role.letter = encRow ds cs
  | _, [] => rfl
  | k, c :: cs => by
    simp [roleRow, encRow, map_letter_roleCell, map_letter_roleRow r (k + 1) cs]

theorem map_letter_roleRows :
    ∀ (r : ℕ) (rows : List (List (Cell A))), (roleRows ds r rows).map Role.letter = encRows ds rows
  | _, [] => rfl
  | r, [row] => by simp [roleRows, encRows, map_letter_roleRow]
  | r, row :: row' :: rs => by
    simp [roleRows, encRows, map_letter_roleRow, map_letter_roleRows (r + 1) (row' :: rs),
      Role.letter]

theorem map_letter_roleList (rows : List (List (Cell A))) :
    (roleList ds rows).map Role.letter = enc ds rows := by
  simp [roleList, enc, map_letter_roleRows, Role.letter]

/-! ## Consecutive roles -/

/-- Consecutive roles of the word of rows with `nr` rows, row `r` having `len r` cells,
over `N` digits. -/
def Next (N : ℕ) (len : ℕ → ℕ) (nr : ℕ) : Role A → Role A → Prop
  | .st, .bitR r k j _ _ => r = 0 ∧ k = 0 ∧ j = 0
  | .st, .tileR r k _ => r = 0 ∧ k = 0 ∧ N = 0
  | .bitR r k j _ c, .bitR r' k' j' _ c' => r' = r ∧ k' = k ∧ j' = j + 1 ∧ c' = c
  | .bitR r k j _ c, .tileR r' k' c' => r' = r ∧ k' = k ∧ j + 1 = N ∧ c' = c
  | .tileR r k _, .bitR r' k' j' _ _ => r' = r ∧ k' = k + 1 ∧ j' = 0 ∧ k + 1 < len r
  | .tileR r k _, .tileR r' k' _ => r' = r ∧ k' = k + 1 ∧ N = 0 ∧ k + 1 < len r
  | .tileR r k _, .sepR r' => r' = r ∧ k + 1 = len r ∧ r + 1 < nr
  | .tileR r k _, .en => k + 1 = len r ∧ r + 1 = nr
  | .sepR r, .bitR r' k' j' _ _ => r' = r + 1 ∧ k' = 0 ∧ j' = 0
  | .sepR r, .tileR r' k' _ => r' = r + 1 ∧ k' = 0 ∧ N = 0
  | _, _ => False

/-- The first role of cell `k` of row `r`. -/
def CellHead (N r k : ℕ) (ρ : Role A) : Prop :=
  (∃ d c, ρ = .bitR r k 0 d c) ∨ (N = 0 ∧ ∃ c, ρ = .tileR r k c)

variable {len : ℕ → ℕ} {nr : ℕ}

theorem next_st {N : ℕ} {ρ : Role A} (h : CellHead N 0 0 ρ) : Next N len nr .st ρ := by
  rcases h with ⟨d, c, rfl⟩ | ⟨hN, c, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, hN⟩

theorem next_tile {N r k : ℕ} {c : Cell A} {ρ : Role A} (h : CellHead N r (k + 1) ρ)
    (hk : k + 1 < len r) : Next N len nr (.tileR r k c) ρ := by
  rcases h with ⟨d, c, rfl⟩ | ⟨hN, c, rfl⟩
  · exact ⟨rfl, rfl, rfl, hk⟩
  · exact ⟨rfl, rfl, hN, hk⟩

theorem next_sep {N r : ℕ} {ρ : Role A} (h : CellHead N (r + 1) 0 ρ) :
    Next N len nr (.sepR r) ρ := by
  rcases h with ⟨d, c, rfl⟩ | ⟨hN, c, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, hN⟩

theorem roleBits_length (r k : ℕ) (c : Cell A) :
    ∀ (j : ℕ) (ds' : List A), (roleBits r k c j ds').length = ds'.length
  | _, [] => rfl
  | j, d :: ds' => by simp [roleBits, roleBits_length r k c (j + 1) ds']

theorem roleBits_chain (r k : ℕ) (c : Cell A) (N : ℕ) :
    ∀ (j : ℕ) (ds' : List A), (roleBits r k c j ds').IsChain (Next N len nr)
  | _, [] => .nil
  | j, [d] => .singleton _
  | j, d :: d' :: ds' => by
    rw [roleBits, roleBits, List.isChain_cons_cons]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have := roleBits_chain r k c N (j + 1) (d' :: ds')
    rwa [roleBits] at this

theorem roleBits_getLast (r k : ℕ) (c : Cell A) :
    ∀ (j : ℕ) (ds' : List A), ∀ x ∈ (roleBits r k c j ds').getLast?,
      ∃ d, x = .bitR r k (j + ds'.length - 1) d c
  | _, [] => by simp [roleBits]
  | j, [d] => by simp [roleBits]
  | j, d :: d' :: ds' => by
    intro x hx
    have : (roleBits r k c j (d :: d' :: ds')).getLast? =
        (roleBits r k c (j + 1) (d' :: ds')).getLast? := by
      rw [roleBits, roleBits, List.getLast?_cons_cons]
    rw [this] at hx
    obtain ⟨d'', rfl⟩ := roleBits_getLast r k c (j + 1) (d' :: ds') x hx
    exact ⟨d'', by simp; omega⟩

theorem roleCell_chain (r k : ℕ) (c : Cell A) :
    (roleCell ds r k c).IsChain (Next ds.length len nr) := by
  rw [roleCell]
  refine (roleBits_chain r k c _ 0 ds).append (.singleton _) ?_
  intro x hx y hy
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy
  obtain ⟨d, rfl⟩ := roleBits_getLast r k c 0 ds x hx
  have hne : ds ≠ [] := by
    rintro rfl; simp [roleBits] at hx
  have : 0 < ds.length := List.length_pos_iff.mpr hne
  exact ⟨rfl, rfl, by omega, rfl⟩

theorem roleCell_head (r k : ℕ) (c : Cell A) :
    ∀ x ∈ (roleCell ds r k c).head?, CellHead ds.length r k x := by
  intro x hx
  cases ds with
  | nil =>
    simp [roleCell, roleBits] at hx
    exact Or.inr ⟨rfl, c, hx.symm⟩
  | cons d ds' =>
    simp [roleCell, roleBits] at hx
    exact Or.inl ⟨d, c, hx.symm⟩

theorem roleCell_getLast (r k : ℕ) (c : Cell A) :
    (roleCell ds r k c).getLast? = some (.tileR r k c) := by
  simp [roleCell]

theorem roleCell_ne_nil (r k : ℕ) (c : Cell A) : roleCell ds r k c ≠ [] := by
  simp [roleCell]

theorem roleRow_chain (r : ℕ) :
    ∀ (k : ℕ) (cs : List (Cell A)), k + cs.length ≤ len r →
      (roleRow ds r k cs).IsChain (Next ds.length len nr) ∧
      (∀ x ∈ (roleRow ds r k cs).head?, CellHead ds.length r k x) ∧
      (∀ x ∈ (roleRow ds r k cs).getLast?, ∃ c, x = .tileR r (k + cs.length - 1) c)
  | _, [], _ => by simp [roleRow]
  | k, c :: cs, hl => by
    obtain ⟨h1, h2, h3⟩ := roleRow_chain r (k + 1) cs (by simp at hl; omega)
    refine ⟨(roleCell_chain ds r k c).append h1 ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [roleCell_getLast] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hcs : cs ≠ [] := by rintro rfl; simp [roleRow] at hy
      have : cs.length ≥ 1 := List.length_pos_iff.mpr hcs
      exact next_tile (h2 y hy) (by simp at hl; omega)
    · intro x hx
      rw [roleRow, List.head?_append_of_ne_nil _ (roleCell_ne_nil ds r k c)] at hx
      exact roleCell_head ds r k c x hx
    · intro x hx
      rw [roleRow, List.getLast?_append] at hx
      cases hcs : (roleRow ds r (k + 1) cs).getLast? with
      | none =>
        rw [hcs, roleCell_getLast] at hx
        simp only [Option.none_or, Option.mem_def, Option.some.injEq] at hx
        have : cs = [] := by
          cases cs with
          | nil => rfl
          | cons c' cs' => simp [roleRow, roleCell] at hcs
        subst this
        exact ⟨c, by simp [← hx]⟩
      | some y =>
        rw [hcs] at hx
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
        subst hx
        obtain ⟨c', hc'⟩ := h3 y hcs
        exact ⟨c', by rw [hc']; simp only [List.length_cons]; congr 1; omega⟩

theorem roleRow_ne_nil (r k : ℕ) {cs : List (Cell A)} (h : cs ≠ []) : roleRow ds r k cs ≠ [] := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [roleRow, roleCell]

theorem roleRows_ne_nil (r : ℕ) {rows : List (List (Cell A))} (h0 : rows ≠ [])
    (hne : ∀ row ∈ rows, row ≠ []) : roleRows ds r rows ≠ [] := by
  obtain ⟨row, rs, rfl⟩ := List.exists_cons_of_ne_nil h0
  cases rs with
  | nil => exact roleRow_ne_nil ds _ _ (hne row (by simp))
  | cons _ _ =>
    rw [roleRows]; exact List.append_ne_nil_of_left_ne_nil
      (roleRow_ne_nil ds _ _ (hne row (by simp))) _

theorem roleRows_chain :
    ∀ (r : ℕ) (rows : List (List (Cell A))), (∀ row ∈ rows, row ≠ []) →
      (∀ i (h : i < rows.length), len (r + i) = rows[i].length) → r + rows.length ≤ nr →
      (roleRows ds r rows).IsChain (Next ds.length len nr) ∧
      (∀ x ∈ (roleRows ds r rows).head?, CellHead ds.length r 0 x) ∧
      (∀ x ∈ (roleRows ds r rows).getLast?,
        ∃ k c, x = .tileR (r + rows.length - 1) k c ∧ k + 1 = len (r + rows.length - 1))
  | _, [], _, _, _ => by simp [roleRows]
  | r, [row], hne, hlen, _ => by
    have hl := hlen 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at hl
    obtain ⟨h1, h2, h3⟩ := roleRow_chain ds (len := len) (nr := nr) r 0 row (by omega)
    refine ⟨h1, h2, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := h3 x hx
    have : row.length ≥ 1 := List.length_pos_iff.mpr (hne row (by simp))
    exact ⟨row.length - 1, c, by simp, by simp; omega⟩
  | r, row :: row' :: rs, hne, hlen, hnr => by
    have hl := hlen 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at hl
    obtain ⟨h1, h2, h3⟩ := roleRow_chain ds (len := len) (nr := nr) r 0 row (by omega)
    obtain ⟨g1, g2, g3⟩ := roleRows_chain (r + 1) (row' :: rs)
      (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      (fun i hi => by
        have := hlen (i + 1) (by simp at hi ⊢; omega)
        rw [show r + (i + 1) = r + 1 + i by omega] at this
        simpa using this)
      (by simp at hnr ⊢; omega)
    have hrow : row ≠ [] := hne row (List.mem_cons_self ..)
    have hrow' : roleRows ds (r + 1) (row' :: rs) ≠ [] :=
      roleRows_ne_nil ds _ (List.cons_ne_nil _ _) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, ?_, ?_⟩
    · rw [roleRows]
      refine h1.append ?_ ?_
      · refine List.IsChain.cons_of_ne_nil hrow' g1 ?_
        exact next_sep (g2 _ (List.head?_eq_some_head hrow'))
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        obtain ⟨c, rfl⟩ := h3 x hx
        have : row.length ≥ 1 := List.length_pos_iff.mpr hrow
        refine ⟨rfl, by omega, ?_⟩
        simp at hnr; omega
    · intro x hx
      rw [roleRows, List.head?_append_of_ne_nil _ (roleRow_ne_nil ds _ _ hrow)] at hx
      exact h2 x hx
    · intro x hx
      rw [roleRows, List.getLast?_append, List.getLast?_cons] at hx
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      cases hl : (roleRows ds (r + 1) (row' :: rs)).getLast? with
      | none => exact absurd hl (by simpa using hrow')
      | some y =>
        simp only [Option.getD_some]
        obtain ⟨k, c, rfl, hk⟩ := g3 y hl
        refine ⟨k, c, ?_, ?_⟩
        · simp; omega
        · simp only [List.length_cons] at hk ⊢
          rw [show r + (rs.length + 1 + 1) - 1 = r + 1 + (rs.length + 1) - 1 by omega]
          exact hk

/-- The number of cells of row `r`. -/
def rowLen (rows : List (List (Cell A))) (r : ℕ) : ℕ := (rows.getD r []).length

/-- The roles of a well-shaped word are a chain of consecutive roles. -/
theorem roleList_chain {rows : List (List (Cell A))} (h0 : rows ≠ [])
    (hne : ∀ row ∈ rows, row ≠ []) :
    (roleList ds rows).IsChain (Next ds.length (rowLen rows) rows.length) := by
  obtain ⟨g1, g2, g3⟩ := roleRows_chain ds (len := rowLen rows) (nr := rows.length) 0 rows hne
    (fun i hi => by simp [rowLen, hi]) (by simp)
  have hR : roleRows ds 0 rows ≠ [] := roleRows_ne_nil ds 0 h0 hne
  rw [roleList]
  refine List.IsChain.cons_of_ne_nil (by simp) (g1.append (.singleton _) ?_) ?_
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    obtain ⟨k, c, rfl, hk⟩ := g3 x hx
    have : rows.length ≥ 1 := List.length_pos_iff.mpr h0
    refine ⟨by simpa using hk, by simp; omega⟩
  · rw [List.head_append_of_ne_nil hR]
    exact next_st (g2 _ (List.head?_eq_some_head hR))

/-! ## Inverting `Next` -/

section NextInv

variable {N : ℕ} {len : ℕ → ℕ} {nr : ℕ}

theorem next_into_bit {ρ : Role A} {r' k' j' : ℕ} {e' : A} {c' : Cell A}
    (h : Next N len nr ρ (.bitR r' k' j' e' c')) :
    (ρ = .st ∧ r' = 0 ∧ k' = 0 ∧ j' = 0) ∨ (∃ r, ρ = .sepR r ∧ r' = r + 1 ∧ k' = 0 ∧ j' = 0) ∨
    (∃ k c, ρ = .tileR r' k c ∧ k' = k + 1 ∧ j' = 0 ∧ k + 1 < len r') ∨
    (∃ j e, ρ = .bitR r' k' j e c' ∧ j' = j + 1) := by
  cases ρ with
  | st => exact Or.inl ⟨rfl, h⟩
  | en => exact h.elim
  | sepR r => exact Or.inr (Or.inl ⟨r, rfl, h⟩)
  | bitR r k j e c =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨j, e, rfl, rfl⟩))
  | tileR r k c =>
    obtain ⟨rfl, rfl, rfl, hk⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨k, c, rfl, rfl, rfl, hk⟩))

theorem next_into_tile {ρ : Role A} {r' k' : ℕ} {c' : Cell A}
    (h : Next N len nr ρ (.tileR r' k' c')) :
    (ρ = .st ∧ r' = 0 ∧ k' = 0 ∧ N = 0) ∨ (∃ r, ρ = .sepR r ∧ r' = r + 1 ∧ k' = 0 ∧ N = 0) ∨
    (∃ k c, ρ = .tileR r' k c ∧ k' = k + 1 ∧ N = 0 ∧ k + 1 < len r') ∨
    (∃ j e, ρ = .bitR r' k' j e c' ∧ j + 1 = N) := by
  cases ρ with
  | st => exact Or.inl ⟨rfl, h⟩
  | en => exact h.elim
  | sepR r => exact Or.inr (Or.inl ⟨r, rfl, h⟩)
  | bitR r k j e c =>
    obtain ⟨rfl, rfl, hj, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨j, e, rfl, hj⟩))
  | tileR r k c =>
    obtain ⟨rfl, rfl, hN, hk⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨k, c, rfl, rfl, hN, hk⟩))

theorem next_into_sep {ρ : Role A} {r' : ℕ} (h : Next N len nr ρ (.sepR r')) :
    ∃ k c, ρ = .tileR r' k c ∧ k + 1 = len r' ∧ r' + 1 < nr := by
  cases ρ with
  | tileR r k c =>
    obtain ⟨rfl, hk, hr⟩ := h
    exact ⟨k, c, rfl, hk, hr⟩
  | _ => exact h.elim

theorem next_into_en {ρ : Role A} (h : Next N len nr ρ .en) :
    ∃ r k c, ρ = .tileR r k c ∧ k + 1 = len r ∧ r + 1 = nr := by
  cases ρ with
  | tileR r k c => exact ⟨r, k, c, rfl, h⟩
  | _ => exact h.elim

end NextInv

/-! ## Contents of the roles -/

theorem roleBits_mem_st {r k j : ℕ} {c : Cell A} :
    ∀ {ds' : List A}, (Role.st ∉ roleBits r k c j ds') ∧ (Role.en ∉ roleBits r k c j ds')
  | [] => by simp [roleBits]
  | d0 :: ds' => by
    rw [roleBits, List.mem_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => by cases h) (fun h => roleBits_mem_st.1 h),
      fun h => h.elim (fun h => by cases h) (fun h => roleBits_mem_st.2 h)⟩


/-- What a role of the word of `rows` says about `rows`. -/
def RoleOK (rows : List (List (Cell A))) : Role A → Prop
  | .st => True
  | .en => True
  | .sepR r => r + 1 < rows.length
  | .bitR r k j d c => (∃ row, rows[r]? = some row ∧ row[k]? = some c) ∧ ds[j]? = some d
  | .tileR r k c => ∃ row, rows[r]? = some row ∧ row[k]? = some c

theorem mem_roleBits {r k j j' : ℕ} {c c' : Cell A} {d : A} :
    ∀ {ds' : List A} {r' k' : ℕ}, Role.bitR r' k' j' d c' ∈ roleBits r k c j ds' →
      r' = r ∧ k' = k ∧ c' = c ∧ j ≤ j' ∧ ds'[j' - j]? = some d
  | [], _, _, h => by simp [roleBits] at h
  | d0 :: ds', r', k', h => by
    rw [roleBits, List.mem_cons] at h
    rcases h with h | h
    · cases h; simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_roleBits h
      refine ⟨h1, h2, h3, by omega, ?_⟩
      have : j' - j = (j' - (j + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact h5

theorem tile_not_mem_roleBits {r k j r' k' : ℕ} {c c' : Cell A} :
    ∀ {ds' : List A}, Role.tileR r' k' c' ∉ roleBits r k c j ds'
  | [] => by simp [roleBits]
  | d0 :: ds' => by
    rw [roleBits, List.mem_cons]
    rintro (h | h)
    · cases h
    · exact tile_not_mem_roleBits h

theorem sep_not_mem_roleBits {r k j r' : ℕ} {c : Cell A} :
    ∀ {ds' : List A}, Role.sepR r' ∉ roleBits r k c j ds'
  | [] => by simp [roleBits]
  | d0 :: ds' => by
    rw [roleBits, List.mem_cons]
    rintro (h | h)
    · cases h
    · exact sep_not_mem_roleBits h

theorem mem_roleRow {r : ℕ} :
    ∀ {k : ℕ} {cs : List (Cell A)} {ρ : Role A}, ρ ∈ roleRow ds r k cs →
      (∃ j d c k', ρ = .bitR r k' j d c ∧ k ≤ k' ∧ cs[k' - k]? = some c ∧ ds[j]? = some d) ∨
      (∃ c k', ρ = .tileR r k' c ∧ k ≤ k' ∧ cs[k' - k]? = some c)
  | _, [], ρ, h => by simp [roleRow] at h
  | k, c :: cs, ρ, h => by
    rw [roleRow, List.mem_append] at h
    rcases h with h | h
    · rw [roleCell, List.mem_append] at h
      rcases h with h | h
      · cases ρ with
        | bitR r' k' j' d' c' =>
          obtain ⟨h1, h2, h3, -, h5⟩ := mem_roleBits h
          subst h1 h2 h3
          exact Or.inl ⟨j', d', c', k', rfl, le_rfl, by simp, by simpa using h5⟩
        | tileR => exact absurd h tile_not_mem_roleBits
        | sepR => exact absurd h sep_not_mem_roleBits
        | st => simp [roleBits_mem_st] at h
        | en => simp [roleBits_mem_st] at h
      · simp only [List.mem_singleton] at h
        subst h
        exact Or.inr ⟨c, k, rfl, le_rfl, by simp⟩
    · rcases mem_roleRow h with ⟨j, d, c', k', rfl, h1, h2, h3⟩ | ⟨c', k', rfl, h1, h2⟩
      · refine Or.inl ⟨j, d, c', k', rfl, by omega, ?_, h3⟩
        have : k' - k = (k' - (k + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ]; exact h2
      · refine Or.inr ⟨c', k', rfl, by omega, ?_⟩
        have : k' - k = (k' - (k + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ]; exact h2

theorem mem_roleRows :
    ∀ {r : ℕ} {rows : List (List (Cell A))} {ρ : Role A}, ρ ∈ roleRows ds r rows →
      (∃ j d c k r', ρ = .bitR r' k j d c ∧ r ≤ r' ∧
        (∃ row, rows[r' - r]? = some row ∧ row[k]? = some c) ∧ ds[j]? = some d) ∨
      (∃ c k r', ρ = .tileR r' k c ∧ r ≤ r' ∧ ∃ row, rows[r' - r]? = some row ∧ row[k]? = some c) ∨
      (∃ r', ρ = .sepR r' ∧ r ≤ r' ∧ r' - r + 1 < rows.length)
  | _, [], ρ, h => by simp [roleRows] at h
  | r, [row], ρ, h => by
    rw [roleRows] at h
    rcases mem_roleRow ds h with ⟨j, d, c, k, rfl, -, h2, h3⟩ | ⟨c, k, rfl, -, h2⟩
    · exact Or.inl ⟨j, d, c, k, r, rfl, le_rfl, ⟨row, by simp, by simpa using h2⟩, h3⟩
    · exact Or.inr (Or.inl ⟨c, k, r, rfl, le_rfl, row, by simp, by simpa using h2⟩)
  | r, row :: row' :: rs, ρ, h => by
    rw [roleRows, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · rcases mem_roleRow ds h with ⟨j, d, c, k, rfl, -, h2, h3⟩ | ⟨c, k, rfl, -, h2⟩
      · exact Or.inl ⟨j, d, c, k, r, rfl, le_rfl, ⟨row, by simp, by simpa using h2⟩, h3⟩
      · exact Or.inr (Or.inl ⟨c, k, r, rfl, le_rfl, row, by simp, by simpa using h2⟩)
    · subst h
      exact Or.inr (Or.inr ⟨r, rfl, le_rfl, by simp⟩)
    · have shift : ∀ r', r + 1 ≤ r' → r' - r = (r' - (r + 1)) + 1 := by intro r' h; omega
      rcases mem_roleRows h with ⟨j, d, c, k, r', rfl, h1, ⟨rw', h2, h2'⟩, h3⟩ |
          ⟨c, k, r', rfl, h1, rw', h2, h2'⟩ | ⟨r', rfl, h1, h2⟩
      · refine Or.inl ⟨j, d, c, k, r', rfl, by omega, ⟨rw', ?_, h2'⟩, h3⟩
        rw [shift r' h1, List.getElem?_cons_succ]; exact h2
      · refine Or.inr (Or.inl ⟨c, k, r', rfl, by omega, rw', ?_, h2'⟩)
        rw [shift r' h1, List.getElem?_cons_succ]; exact h2
      · refine Or.inr (Or.inr ⟨r', rfl, by omega, ?_⟩)
        simp only [List.length_cons] at h2 ⊢; omega

theorem roleOK_of_mem {rows : List (List (Cell A))} {ρ : Role A} (h : ρ ∈ roleList ds rows) :
    RoleOK ds rows ρ := by
  rw [roleList, List.mem_cons, List.mem_append, List.mem_singleton] at h
  rcases h with rfl | h | rfl
  · trivial
  · rcases mem_roleRows ds h with ⟨j, d, c, k, r', rfl, -, h2, h3⟩ | ⟨c, k, r', rfl, -, h2⟩ |
        ⟨r', rfl, -, h2⟩
    · exact ⟨by simpa using h2, h3⟩
    · simpa [RoleOK] using h2
    · simpa [RoleOK] using h2
  · trivial

/-! ## Runs of automata -/

section Runs

variable {L R σ : Type}

theorem run_inv_aux (M : NFA L σ) (lt : R → L) (Nx : R → R → Prop) (Val : R → Prop)
    (P : R → σ → R → Prop) (ρ0 : R)
    (hstep : ∀ ρ ρ' s s', Val ρ → Val ρ' → Nx ρ ρ' → P ρ0 s ρ → s' ∈ M.step s (lt ρ') →
      P ρ0 s' ρ') :
    ∀ (rest : List R) (ρ : R) (S : Set σ), (∀ s ∈ S, P ρ0 s ρ) → (ρ :: rest).IsChain Nx →
      (∀ x ∈ ρ :: rest, Val x) → ∀ s ∈ M.evalFrom S (rest.map lt),
        P ρ0 s ((ρ :: rest).getLast (List.cons_ne_nil _ _))
  | [], ρ, S, hS, _, _, s, hs => hS s hs
  | ρ' :: rest, ρ, S, hS, hc, hv, s, hs => by
    rw [List.map_cons, NFA.evalFrom_cons] at hs
    rw [List.isChain_cons_cons] at hc
    have := run_inv_aux M lt Nx Val P ρ0 hstep rest ρ' _ ?_ hc.2
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) s hs
    · rwa [List.getLast_cons_cons]
    · intro s' hs'
      obtain ⟨s0, hs0, hs'⟩ := NFA.mem_stepSet.mp hs'
      exact hstep ρ ρ' s0 s' (hv ρ (List.mem_cons_self ..))
        (hv ρ' (by simp)) hc.1 (hS s0 hs0) hs'

/-- **Run invariant**: an invariant `P ρ₀ s ρ` (started at role `ρ₀`, in state `s`, after
reading the letter of role `ρ`) propagated along consecutive roles holds at the end of
every run on a chain of roles. -/
theorem run_inv (M : NFA L σ) (lt : R → L) (Nx : R → R → Prop) (Val : R → Prop)
    (P : R → σ → R → Prop)
    (hstart : ∀ ρ, Val ρ → ∀ s0 ∈ M.start, ∀ s ∈ M.step s0 (lt ρ), P ρ s ρ)
    (hstep : ∀ ρ0 ρ ρ' s s', Val ρ → Val ρ' → Nx ρ ρ' → P ρ0 s ρ → s' ∈ M.step s (lt ρ') →
      P ρ0 s' ρ')
    {ρ0 : R} {rest : List R} (hc : (ρ0 :: rest).IsChain Nx) (hv : ∀ x ∈ ρ0 :: rest, Val x)
    {s : σ} (hs : s ∈ M.evalFrom M.start ((ρ0 :: rest).map lt)) :
    P ρ0 s ((ρ0 :: rest).getLast (List.cons_ne_nil _ _)) := by
  rw [List.map_cons, NFA.evalFrom_cons] at hs
  refine run_inv_aux M lt Nx Val P ρ0 (hstep ρ0) rest ρ0 _ ?_ hc hv s hs
  intro s' hs'
  obtain ⟨s0, hs0, hs'⟩ := NFA.mem_stepSet.mp hs'
  exact hstart ρ0 (hv ρ0 (List.mem_cons_self ..)) s0 hs0 s' hs'

/-- **No factor is accepted**, when the invariant excludes final states and the empty word
is rejected. -/
theorem no_factor (M : NFA L σ) (lt : R → L) (Nx : R → R → Prop) (Val : R → Prop)
    (P : R → σ → R → Prop) (W : List R) (hW : W.IsChain Nx) (hWv : ∀ x ∈ W, Val x)
    (hstart : ∀ ρ, Val ρ → ∀ s0 ∈ M.start, ∀ s ∈ M.step s0 (lt ρ), P ρ s ρ)
    (hstep : ∀ ρ0 ρ ρ' s s', Val ρ → Val ρ' → Nx ρ ρ' → P ρ0 s ρ → s' ∈ M.step s (lt ρ') →
      P ρ0 s' ρ')
    (hfin : ∀ ρ0 ρ s, Val ρ0 → Val ρ → s ∈ M.accept → P ρ0 s ρ → False)
    (hnil : ∀ s ∈ M.start, s ∉ M.accept) :
    ∀ z, z <:+: W.map lt → z ∉ M.accepts := by
  intro z hz hacc
  obtain ⟨rs, hrs, rfl⟩ := List.infix_map_iff.mp hz
  rw [NFA.mem_accepts] at hacc
  obtain ⟨s, hsacc, hs⟩ := hacc
  cases rs with
  | nil => exact hnil s hs hsacc
  | cons ρ0 rest =>
    have hc := hW.infix hrs
    have hv : ∀ x ∈ ρ0 :: rest, Val x := fun x hx => hWv x (hrs.subset hx)
    exact hfin ρ0 _ s (hv ρ0 (List.mem_cons_self ..)) (hv _ (List.getLast_mem _)) hsacc
      (run_inv M lt Nx Val P hstart hstep hc hv hs)

/-- Runs, for constructing accepting runs. -/
def Run (M : NFA L σ) (s : σ) (w : List L) (s' : σ) : Prop := s' ∈ M.evalFrom {s} w

theorem Run.nil (M : NFA L σ) (s : σ) : Run M s [] s := by simp [Run]

theorem evalFrom_mono (M : NFA L σ) : ∀ (w : List L) {S T : Set σ}, S ⊆ T →
    M.evalFrom S w ⊆ M.evalFrom T w
  | [], S, T, h => by simpa using h
  | l :: w, S, T, h => by
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    refine evalFrom_mono M w fun q hq => ?_
    obtain ⟨p, hp, hq⟩ := NFA.mem_stepSet.mp hq
    exact NFA.mem_stepSet.mpr ⟨p, h hp, hq⟩

theorem Run.cons {M : NFA L σ} {s s1 s' : σ} {l : L} {w : List L} (h1 : s1 ∈ M.step s l)
    (h2 : Run M s1 w s') : Run M s (l :: w) s' := by
  unfold Run at *
  rw [NFA.evalFrom_cons]
  refine evalFrom_mono M w ?_ h2
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  exact NFA.mem_stepSet.mpr ⟨s, rfl, h1⟩

theorem Run.single {M : NFA L σ} {s s' : σ} {l : L} (h : s' ∈ M.step s l) : Run M s [l] s' :=
  Run.cons h (Run.nil M s')

theorem Run.append {M : NFA L σ} {s s1 s' : σ} {u v : List L} (h1 : Run M s u s1)
    (h2 : Run M s1 v s') : Run M s (u ++ v) s' := by
  unfold Run at *
  rw [NFA.evalFrom_append]
  refine evalFrom_mono M v ?_ h2
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  exact h1

theorem Run.accepts {M : NFA L σ} {s0 sF : σ} {w : List L} (h0 : s0 ∈ M.start)
    (h : Run M s0 w sF) (hF : sF ∈ M.accept) : w ∈ M.accepts := by
  rw [NFA.mem_accepts]
  refine ⟨sF, hF, evalFrom_mono M w ?_ h⟩
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  exact h0

theorem mem_evalFrom_iff_exists (M : NFA L σ) :
    ∀ (w : List L) (S : Set σ) (s' : σ), s' ∈ M.evalFrom S w ↔ ∃ s ∈ S, Run M s w s'
  | [], S, s' => by simp [Run]
  | l :: w, S, s' => by
    simp only [Run, NFA.evalFrom_cons]
    rw [mem_evalFrom_iff_exists M w]
    constructor
    · rintro ⟨s1, hs1, h⟩
      obtain ⟨s, hs, h1⟩ := NFA.mem_stepSet.mp hs1
      refine ⟨s, hs, ?_⟩
      rw [mem_evalFrom_iff_exists M w]
      exact ⟨s1, NFA.mem_stepSet.mpr ⟨s, rfl, h1⟩, h⟩
    · rintro ⟨s, hs, h⟩
      rw [mem_evalFrom_iff_exists M w] at h
      obtain ⟨s1, hs1, h⟩ := h
      obtain ⟨s0, hs0, h1⟩ := NFA.mem_stepSet.mp hs1
      rw [Set.mem_singleton_iff] at hs0
      subst hs0
      exact ⟨s1, NFA.mem_stepSet.mpr ⟨s0, hs, h1⟩, h⟩

theorem Run.cons_iff {M : NFA L σ} {s s' : σ} {l : L} {w : List L} :
    Run M s (l :: w) s' ↔ ∃ s1 ∈ M.step s l, Run M s1 w s' := by
  constructor
  · intro h
    unfold Run at h
    rw [NFA.evalFrom_cons, mem_evalFrom_iff_exists] at h
    obtain ⟨s1, hs1, h⟩ := h
    obtain ⟨s0, hs0, h1⟩ := NFA.mem_stepSet.mp hs1
    rw [Set.mem_singleton_iff] at hs0
    subst hs0
    exact ⟨s1, h1, h⟩
  · rintro ⟨s1, h1, h⟩
    exact Run.cons h1 h

theorem Run.nil_iff {M : NFA L σ} {s s' : σ} : Run M s [] s' ↔ s' = s := by
  simp [Run]

theorem accepts_iff_run {M : NFA L σ} {w : List L} :
    w ∈ M.accepts ↔ ∃ s0 ∈ M.start, ∃ sF ∈ M.accept, Run M s0 w sF := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨sF, hF, h⟩
    rw [mem_evalFrom_iff_exists] at h
    obtain ⟨s0, h0, h⟩ := h
    exact ⟨s0, h0, sF, hF, h⟩
  · rintro ⟨s0, h0, sF, hF, h⟩
    exact ⟨sF, hF, (mem_evalFrom_iff_exists M w _ _).mpr ⟨s0, h0, h⟩⟩

/-- A run along a list of letters each read in a loop. -/
theorem Run.loop {M : NFA L σ} {s : σ} : ∀ {w : List L}, (∀ l ∈ w, s ∈ M.step s l) → Run M s w s
  | [], _ => Run.nil M s
  | l :: w, h => Run.cons (h l (List.mem_cons_self ..)) (Run.loop fun l' hl' => h l' (by simp [hl']))

end Runs

end VM
