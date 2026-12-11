import Proof.Errs

/-!
# Parsing words made of cells and rows
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem cellW_inj {cw cw' : List Ltr} {γ γ' : Γ} (hl : cw.length = cw'.length)
    (h : cellW cw γ = cellW cw' γ') : cw = cw' ∧ γ = γ' := by
  simp only [cellW, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨h1, code_inj h2⟩

theorem cellW_ne_nil (cw : List Ltr) (γ : Γ) : cellW cw γ ≠ [] := by simp [cellW]

theorem rowW_eq_nil {R : List (List Ltr × Γ)} : rowW R = [] ↔ R = [] := by
  constructor
  · intro h
    rcases R with _ | ⟨x, R⟩
    · rfl
    · rw [rowW_cons] at h; simp [cellW] at h
  · rintro rfl; rfl

theorem rowW_split {R : List (List Ltr × Γ)} {c : ℕ} (hc : c < R.length) :
    rowW R = rowW (R.take c) ++ cellW R[c].1 R[c].2 ++ rowW (R.drop (c + 1)) := by
  conv_lhs => rw [← List.take_append_drop c R, List.drop_eq_getElem_cons hc]
  rw [rowW_append, rowW_cons, List.append_assoc]

theorem rowW_cells_form {N : ℕ} {R : List (List Ltr × Γ)} (hR : RowBits N R) :
    ∀ x ∈ R.map (fun x => cellW x.1 x.2), ∃ y, x = hs :: y ∧ hs ∉ y := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  refine ⟨x.1 ++ code x.2, rfl, ?_⟩
  simp only [List.mem_append, not_or]
  exact ⟨hs_not_mem_bits (hR x hx), hs_not_mem_code x.2⟩

theorem rowW_split_at_hs {N : ℕ} {R : List (List Ltr × Γ)} (hR : RowBits N R) {p s : List Ltr}
    (h : rowW R = p ++ hs :: s) :
    ∃ c, ∃ hc : c < R.length, p = rowW (R.take c) ∧ hs :: s = rowW (R.drop c) := by
  obtain ⟨c, hc, e1, e2⟩ := flatten_split (rowW_cells_form hR) h
  simp only [List.length_map] at hc
  refine ⟨c, hc, ?_, ?_⟩
  · rw [e1, ← List.map_take]; rfl
  · rw [e2, ← List.map_drop]; rfl

/-- A cell factor of a row is a cell of the row. -/
theorem cell_of_rowW {N : ℕ} {R : List (List Ltr × Γ)} (hR : RowBits N R) {cw : List Ltr}
    (hcw : IsBits N cw) {γ : Γ} {p s : List Ltr} (h : rowW R = p ++ cellW cw γ ++ s) :
    ∃ c, ∃ hc : c < R.length, R[c] = (cw, γ) ∧ p = rowW (R.take c) ∧
      s = rowW (R.drop (c + 1)) := by
  have h' : rowW R = p ++ hs :: (cw ++ code γ ++ s) := by rw [h]; simp [cellW]
  obtain ⟨c, hc, e1, e2⟩ := rowW_split_at_hs hR h'
  rw [List.drop_eq_getElem_cons hc, rowW_cons] at e2
  have hl : (cellW cw γ).length = (cellW R[c].1 R[c].2).length := by
    rw [length_cellW, length_cellW, hcw.length, (hR _ (List.getElem_mem hc)).length]
  have e3 : cellW cw γ ++ s = cellW R[c].1 R[c].2 ++ rowW (R.drop (c + 1)) := by
    rw [← e2]; simp [cellW]
  obtain ⟨e4, e5⟩ := List.append_inj e3 hl
  obtain ⟨h1, h2⟩ := cellW_inj (by rw [hcw.length, (hR _ (List.getElem_mem hc)).length]) e4
  exact ⟨c, hc, by rw [Prod.ext_iff]; exact ⟨h1.symm, h2.symm⟩, e1, e5⟩

/-- A row starting with `#` and some letters: they are a prefix of the first cell. -/
theorem first_of_rowW {N : ℕ} {R : List (List Ltr × Γ)} (hR : RowBits N R) {w s : List Ltr}
    (hw : w.length ≤ N) (h : rowW R = hs :: w ++ s) :
    ∃ x L, R = x :: L ∧ w <+: x.1 := by
  rcases R with _ | ⟨x, L⟩
  · simp [rowW_nil] at h
  · refine ⟨x, L, rfl, ?_⟩
    rw [rowW_cons, cellW] at h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    have hx := (hR x (by simp)).length
    have hp1 : w <+: x.1 ++ (code x.2 ++ rowW L) := ⟨s, h.symm⟩
    exact List.prefix_of_prefix_length_le hp1 (List.prefix_append _ _) (by omega)

/-- A cell-shaped suffix of a row is its last cell. -/
theorem last_of_rowW {N : ℕ} {R : List (List Ltr × Γ)} (hR : RowBits N R) {p w cc : List Ltr}
    (hw : w.length = N) (hcc : cc.length = Fintype.card Γ)
    (h : rowW R = p ++ hs :: (w ++ cc)) :
    ∃ hc : R.length - 1 < R.length, R[R.length - 1].1 = w := by
  obtain ⟨c, hc, -, e2⟩ := rowW_split_at_hs hR h
  rw [List.drop_eq_getElem_cons hc, rowW_cons] at e2
  have hx := (hR _ (List.getElem_mem hc)).length
  have hlen := congrArg List.length e2
  simp only [List.length_cons, List.length_append, length_cellW, hx, hw, hcc] at hlen
  have hnil : rowW (R.drop (c + 1)) = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil, cellW] at e2
  simp only [List.cons.injEq, true_and] at e2
  have e3 := (List.append_inj e2 (by rw [hw, hx])).1
  rw [rowW_eq_nil, List.drop_eq_nil_iff] at hnil
  have hc' : c = R.length - 1 := by omega
  subst hc'
  exact ⟨hc, e3.symm⟩

/-! ### Rows of a word -/

/-- All rows have bit counters. -/
def AllBits (N : ℕ) (Rs : List (List (List Ltr × Γ))) : Prop := ∀ R ∈ Rs, RowBits N R

theorem jn_infix_row {N : ℕ} {R0 : List (List Ltr × Γ)} {Rs : List (List (List Ltr × Γ))}
    (hb : AllBits N (R0 :: Rs)) {p v s : List Ltr} (hv : dl ∉ v)
    (h : rowsW R0 Rs = p ++ v ++ s) :
    ∃ t, ∃ ht : t < (R0 :: Rs).length, v <:+: rowW (R0 :: Rs)[t] := by
  rcases jn_infix (dl_not_mem_rowW (hb R0 (by simp)))
    (by
      intro x hx
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
      exact dl_not_mem_rowW (hb R (by simp [hR]))) hv h with h1 | ⟨x, hx, h2⟩
  · exact ⟨0, by simp, h1⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
    exact ⟨i + 1, by simp [hi], by simpa using h2⟩

theorem jn_split_row {N : ℕ} {R0 : List (List Ltr × Γ)} {Rs : List (List (List Ltr × Γ))}
    (hb : AllBits N (R0 :: Rs)) {p s : List Ltr} (h : rowsW R0 Rs = p ++ dl :: s) :
    ∃ t, ∃ ht : t + 1 < (R0 :: Rs).length,
      p = rowsW R0 (Rs.take t) ∧ s = rowsW (R0 :: Rs)[t + 1] (Rs.drop (t + 1)) := by
  obtain ⟨t, ht, e1, e2⟩ := jn_split (dl_not_mem_rowW (hb R0 (by simp)))
    (by
      intro x hx
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
      exact dl_not_mem_rowW (hb R (by simp [hR]))) h
  simp only [List.length_map] at ht
  refine ⟨t, by simp; omega, ?_, ?_⟩
  · rw [e1, rowsW, List.map_take]
  · rw [e2, rowsW, List.map_drop]; simp

theorem rowsW_last_row (R0 : List (List Ltr × Γ)) (Rs : List (List (List Ltr × Γ))) :
    ((Rs.map rowW).getLast?.getD (rowW R0)) = rowW ((R0 :: Rs).getLast (by simp)) := by
  induction Rs using List.reverseRecOn with
  | nil => simp
  | append_singleton Rs R _ =>
    simp [List.getLast_append]

theorem rowsW_cons (R0 R1 : List (List Ltr × Γ)) (Rs : List (List (List Ltr × Γ))) :
    rowsW R0 (R1 :: Rs) = rowW R0 ++ dl :: rowsW R1 Rs := by
  simp [rowsW, jn]

theorem rowW_prefix_rowsW (R0 : List (List Ltr × Γ)) (Rs : List (List (List Ltr × Γ))) :
    rowW R0 <+: rowsW R0 Rs := by
  simp [rowsW, jn]

/-- Consecutive rows are a factor. -/
theorem rows_infix {R0 : List (List Ltr × Γ)} {Rs : List (List (List Ltr × Γ))} {t : ℕ}
    (ht : t + 1 < (R0 :: Rs).length) :
    rowW (R0 :: Rs)[t] ++ dl :: rowW (R0 :: Rs)[t + 1] <:+: rowsW R0 Rs := by
  induction Rs generalizing R0 t with
  | nil => simp at ht
  | cons R1 Rs ih =>
    rw [rowsW_cons]
    rcases t with _ | t
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      obtain ⟨X, hX⟩ := rowW_prefix_rowsW R1 Rs
      have hp : rowW R0 ++ dl :: rowW R1 <+: rowW R0 ++ dl :: rowsW R1 Rs := ⟨X, by rw [← hX]; simp⟩
      exact hp.isInfix
    · have := ih (R0 := R1) (t := t) (by simpa using ht)
      simp only [List.getElem_cons_succ]
      rw [show rowW R0 ++ dl :: rowsW R1 Rs = (rowW R0 ++ [dl]) ++ rowsW R1 Rs by simp]
      exact this.trans (List.suffix_append _ _).isInfix

theorem row_infix {R0 : List (List Ltr × Γ)} {Rs : List (List (List Ltr × Γ))} {t : ℕ}
    (ht : t < (R0 :: Rs).length) : rowW (R0 :: Rs)[t] <:+: rowsW R0 Rs := by
  rcases t with _ | t
  · exact (rowW_prefix_rowsW R0 Rs).isInfix
  · have := rows_infix (R0 := R0) (Rs := Rs) (t := t) ht
    rw [show rowW (R0 :: Rs)[t] ++ dl :: rowW (R0 :: Rs)[t + 1] =
      (rowW (R0 :: Rs)[t] ++ [dl]) ++ rowW (R0 :: Rs)[t + 1] by simp] at this
    exact (List.suffix_append _ _).isInfix.trans this

end Red
