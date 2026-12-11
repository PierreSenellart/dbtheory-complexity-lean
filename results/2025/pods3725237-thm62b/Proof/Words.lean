import Proof.Tiling

/-!
# Encodings of rows of cells

A cell is a block (a map `A → Bool × Bool`); a row is a nonempty list of cells; an
encoding is `▷ R₀ # R₁ # ⋯ # Rₕ ◁`, each cell written `c` followed by its block.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

/-- A cell. -/
abbrev Cell (A : Type) := A → Bool × Bool

section Defs

variable (es : List A)

/-- The word of a cell. -/
def cw (β : Cell A) : List Lt := .cel :: blkw es β

/-- The word of a row. -/
def rowW (r : List (Cell A)) : List Lt := r.flatMap (cw es)

/-- The word of the rows, from the first one to `◁`. -/
def tl : List (List (Cell A)) → List Lt
  | [] => [.stop]
  | [r] => rowW es r ++ [.stop]
  | r :: r' :: rs => rowW es r ++ .sep :: tl (r' :: rs)

/-- The rows before a given row, each followed by `#`. -/
def preW (R : List (List (Cell A))) : List Lt := R.flatMap fun r => rowW es r ++ [.sep]

/-- The rows after a given row, each preceded by `#`, then `◁`. -/
def postW (R : List (List (Cell A))) : List Lt := R.flatMap (fun r => .sep :: rowW es r) ++ [.stop]

end Defs

section Basic

variable {es : List A}

@[simp] theorem rowW_nil : rowW es [] = [] := rfl

@[simp] theorem rowW_cons (β : Cell A) (r : List (Cell A)) :
    rowW es (β :: r) = .cel :: blkw es β ++ rowW es r := rfl

@[simp] theorem rowW_append (r r' : List (Cell A)) : rowW es (r ++ r') = rowW es r ++ rowW es r' := by
  simp [rowW]

@[simp] theorem preW_nil : preW es [] = [] := rfl
@[simp] theorem preW_append (R R' : List (List (Cell A))) :
    preW es (R ++ R') = preW es R ++ preW es R' := by simp [preW]
@[simp] theorem preW_cons (r : List (Cell A)) (R : List (List (Cell A))) :
    preW es (r :: R) = rowW es r ++ .sep :: preW es R := by simp [preW]

@[simp] theorem postW_nil : postW es [] = [.stop] := rfl
@[simp] theorem postW_cons (r : List (Cell A)) (R : List (List (Cell A))) :
    postW es (r :: R) = .sep :: rowW es r ++ postW es R := by simp [postW]

theorem tl_cons (r : List (Cell A)) (R : List (List (Cell A))) :
    tl es (r :: R) = rowW es r ++ postW es R := by
  induction R generalizing r with
  | nil => simp [tl]
  | cons r' R ih => simp [tl, ih]

theorem postW_split (R1 : List (List (Cell A))) (r : List (Cell A)) (R2 : List (List (Cell A))) :
    postW es (R1 ++ r :: R2) = .sep :: (preW es R1 ++ rowW es r ++ postW es R2) := by
  induction R1 with
  | nil => simp
  | cons a R1 ih => rw [List.cons_append, postW_cons, ih]; simp

/-- **Splitting at a row.** -/
theorem tl_split (R1 : List (List (Cell A))) (r : List (Cell A)) (R2 : List (List (Cell A))) :
    tl es (R1 ++ r :: R2) = preW es R1 ++ rowW es r ++ postW es R2 := by
  cases R1 with
  | nil => simp [tl_cons]
  | cons r1 R1 => rw [List.cons_append, tl_cons, postW_split]; simp

theorem count_sep_blkw (l : List A) (β : Cell A) : (blkw l β).count .sep = 0 := by
  simp [blkw, List.count_eq_zero]

theorem count_sep_rowW (r : List (Cell A)) : (rowW es r).count .sep = 0 := by
  induction r with
  | nil => rfl
  | cons β r ih => simp [List.count_cons, ih, count_sep_blkw]

theorem count_sep_preW (R : List (List (Cell A))) : (preW es R).count .sep = R.length := by
  induction R with
  | nil => rfl
  | cons r R ih => simp [List.count_cons, count_sep_rowW, ih]

theorem not_mem_rowW {y : Lt} (hy : y ≠ .cel) (hb : ¬y.isBl) (r : List (Cell A)) :
    y ∉ rowW es r := by
  induction r with
  | nil => simp
  | cons β r ih =>
    intro h
    simp only [rowW_cons, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact hy h
    · exact hb (blkw_all_bl _ _ y h)
    · exact ih h

end Basic

/-! ### Alignment -/

section Align

variable {es : List A}

theorem blkw_eq_of_append {β β' : Cell A} {s s' : List Lt}
    (h : blkw es β ++ s = blkw es β' ++ s') : blkw es β = blkw es β' ∧ s = s' := by
  have hl : (blkw es β).length = (blkw es β').length := by simp
  exact List.append_inj h hl

theorem cell_eq_of_blkw (hes : IsEs es) {β β' : Cell A} (h : blkw es β = blkw es β') : β = β' := by
  funext a
  have := (List.map_inj_left.mp h) a (hes.mem a)
  simp only [Lt.bl.injEq] at this
  exact Prod.ext this.1 this.2

/-- **Alignment inside a row**: a delimiter in a row starts a cell. -/
theorem align_row (r : List (Cell A)) (P S : List Lt) (c : Lt) (hc : ¬c.isBl)
    (h : rowW es r = P ++ c :: S) :
    c = .cel ∧ ∃ c1 β c2, r = c1 ++ β :: c2 ∧ P = rowW es c1 ∧ S = blkw es β ++ rowW es c2 := by
  induction r generalizing P with
  | nil => simp at h
  | cons β r ih =>
    rw [rowW_cons] at h
    rcases P with _ | ⟨p, P⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], β, r, rfl, rfl, rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hp, h⟩ := h
      rcases List.append_eq_append_iff.mp h with ⟨a', hP, hS⟩ | ⟨c', hb, hS⟩
      · obtain ⟨hc', c1, β', c2, rfl, rfl, rfl⟩ := ih a' hS
        refine ⟨hc', β :: c1, β', c2, rfl, ?_, rfl⟩
        rw [hP, ← hp]; simp
      · rcases c' with _ | ⟨c0, c'⟩
        · simp only [List.append_nil] at hb
          simp only [List.nil_append] at hS
          obtain ⟨hc', c1, β', c2, rfl, h1, rfl⟩ := ih [] hS.symm
          refine ⟨hc', β :: c1, β', c2, rfl, ?_, rfl⟩
          rw [← hp, ← hb]; simp [← h1]
        · simp only [List.cons_append, List.cons.injEq] at hS
          exfalso
          apply hc
          rw [hS.1]
          exact blkw_all_bl es β c0 (by rw [hb]; simp)

/-- **Alignment in an encoding**: a delimiter starts a cell, or is a row separator, or
is the final `◁`. -/
theorem align (rows : List (List (Cell A))) (hne : rows ≠ []) (P S : List Lt) (c : Lt)
    (hc : ¬c.isBl) (h : tl es rows = P ++ c :: S) :
    (c = .cel ∧ ∃ R1 c1 β c2 R2, rows = R1 ++ (c1 ++ β :: c2) :: R2 ∧
      P = preW es R1 ++ rowW es c1 ∧ S = blkw es β ++ rowW es c2 ++ postW es R2) ∨
    (c = .sep ∧ ∃ R1 r R2, R2 ≠ [] ∧ rows = R1 ++ r :: R2 ∧
      P = preW es R1 ++ rowW es r ∧ S = tl es R2) ∨
    (c = .stop ∧ S = []) := by
  induction rows generalizing P with
  | nil => exact absurd rfl hne
  | cons r R ih =>
    rw [tl_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hP, hS⟩ | ⟨c', hb, hS⟩
    · -- the delimiter is after the row `r`
      rcases R with _ | ⟨r', R'⟩
      · simp only [postW_nil] at hS
        rcases a' with _ | ⟨a, a'⟩
        · simp only [List.nil_append, List.cons.injEq] at hS
          exact Or.inr (Or.inr ⟨hS.1.symm, hS.2.symm⟩)
        · simp only [List.cons_append, List.cons.injEq] at hS
          have := congrArg List.length hS.2
          simp at this
      · rw [postW_cons] at hS
        rcases a' with _ | ⟨a, a'⟩
        · rw [List.nil_append] at hS
          obtain ⟨h1, h2⟩ := List.cons.inj hS
          subst h1
          refine Or.inr (Or.inl ⟨rfl, [], r, r' :: R', by simp, rfl, ?_, ?_⟩)
          · rw [hP]; simp
          · rw [tl_cons]; exact h2.symm
        · simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨ha, hS⟩ := hS
          subst ha
          rcases ih (by simp) a' (by rw [tl_cons]; exact hS) with
            ⟨hc', R1, c1, β, c2, R2, hR, hP', hS'⟩ | ⟨hc', R1, r1, R2, hR2, hR, hP', hS'⟩ |
            ⟨hc', hS'⟩
          · refine Or.inl ⟨hc', r :: R1, c1, β, c2, R2, by rw [hR]; rfl, ?_, hS'⟩
            rw [hP, hP']; simp
          · refine Or.inr (Or.inl ⟨hc', r :: R1, r1, R2, hR2, by rw [hR]; rfl, ?_, hS'⟩)
            rw [hP, hP']; simp
          · exact Or.inr (Or.inr ⟨hc', hS'⟩)
    · rcases c' with _ | ⟨c0, c'⟩
      · rw [List.append_nil] at hb
        rw [List.nil_append] at hS
        rcases R with _ | ⟨r', R'⟩
        · rw [postW_nil] at hS
          obtain ⟨h1, h2⟩ := List.cons.inj hS
          exact Or.inr (Or.inr ⟨h1, h2⟩)
        · rw [postW_cons] at hS
          obtain ⟨h1, h2⟩ := List.cons.inj hS
          subst h1
          refine Or.inr (Or.inl ⟨rfl, [], r, r' :: R', by simp, rfl, ?_, ?_⟩)
          · rw [hb]; simp
          · rw [tl_cons]; exact h2
      · simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, hS⟩ := hS
        obtain ⟨hc', c1, β, c2, rfl, rfl, hS'⟩ := align_row r P c' c hc hb
        refine Or.inl ⟨hc', [], c1, β, c2, R, rfl, by simp, ?_⟩
        rw [hS, hS']

end Align

end Proof
