import Proof.Shape

/-!
# The columns of the matrix

The columns of the matrix are `d`, `x_i`, `y_i` and `z_{i,j}`; `colEquiv φ` numbers them, and the
lemmas below compute which columns each row contains.
-/

namespace Red

open Problem Cslib.Logic.PL

lemma any_hitRow_map_range {m : ℕ} (f : ℕ → Bool) (u : Fin m → Bool) :
    (hitRow (List.ofFn u) ((List.range m).map f)).any id = true ↔
      ∃ c : Fin m, f c = true ∧ u c = true := by
  have h : hitRow (List.ofFn u) ((List.range m).map f) = List.ofFn (fun c => f c && u c) := by
    apply List.ext_getElem (by simp [hitRow])
    intro i h1 h2
    simp [hitRow]
  rw [h, List.any_eq_true]
  simp only [List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, h⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨_, ⟨c, rfl⟩, by simp [h.1, h.2]⟩

/-- The columns: `d`, then `x_i`, then `y_i`, then `z_{i,j}`. -/
abbrev Col (n t : ℕ) := Unit ⊕ (Fin n ⊕ (Fin n ⊕ (Fin n × Fin t)))

/-- The numbering of the columns. -/
def colEquiv (φ : CNF ℕ) : Col (nv φ) (tw φ) ≃ Fin (nc φ) :=
  (Equiv.sumCongr finOneEquiv.symm
    ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

@[simp] lemma colEquiv_d (φ : CNF ℕ) (a : Unit) : ((colEquiv φ (Sum.inl a)) : ℕ) = 0 := rfl

@[simp] lemma colEquiv_x (φ : CNF ℕ) (i : Fin (nv φ)) :
    ((colEquiv φ (Sum.inr (Sum.inl i))) : ℕ) = 1 + (i : ℕ) := rfl

@[simp] lemma colEquiv_y (φ : CNF ℕ) (i : Fin (nv φ)) :
    ((colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))) : ℕ) = 1 + (nv φ + (i : ℕ)) := rfl

@[simp] lemma colEquiv_z (φ : CNF ℕ) (i : Fin (nv φ)) (j : Fin (tw φ)) :
    ((colEquiv φ (Sum.inr (Sum.inr (Sum.inr (i, j))))) : ℕ) =
      1 + (nv φ + (nv φ + ((j : ℕ) + tw φ * (i : ℕ)))) := rfl

/-- A row given by a predicate on column numbers is hit by `u` exactly when some column of the
row has weight `1`. -/
lemma hit_iff (φ : CNF ℕ) (f : ℕ → Bool) (u : Fin (nc φ) → Bool) :
    (hitRow (List.ofFn u) ((List.range (nc φ)).map f)).any id = true ↔
      ∃ c : Col (nv φ) (tw φ), f (colEquiv φ c) = true ∧ u (colEquiv φ c) = true := by
  rw [any_hitRow_map_range]
  rw [(colEquiv φ).symm.exists_congr_left, Equiv.symm_symm]

section
variable (φ : CNF ℕ) (u : Fin (nc φ) → Bool)

lemma clauseEntry_d (C : Clause ℕ) (a : Unit) : clauseEntry φ C (colEquiv φ (Sum.inl a)) = false := by
  rw [colEquiv_d, clauseEntry]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma clauseEntry_x (C : Clause ℕ) (i : Fin (nv φ)) :
    clauseEntry φ C (colEquiv φ (Sum.inr (Sum.inl i))) = C.contains ((vs φ).getD i 0, true) := by
  have := i.isLt
  rw [colEquiv_x, clauseEntry]
  split_ifs <;> first | (exfalso; omega) | (congr 3; omega)

lemma clauseEntry_y (C : Clause ℕ) (i : Fin (nv φ)) :
    clauseEntry φ C (colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))) =
      C.contains ((vs φ).getD i 0, false) := by
  have := i.isLt
  rw [colEquiv_y, clauseEntry]
  split_ifs <;> first | (exfalso; omega) | (congr 3; omega)

lemma clauseEntry_z (C : Clause ℕ) (i : Fin (nv φ)) (j : Fin (tw φ)) :
    clauseEntry φ C (colEquiv φ (Sum.inr (Sum.inr (Sum.inr (i, j))))) = false := by
  rw [colEquiv_z, clauseEntry]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma hit_dRow : (hitRow (List.ofFn u) (dRow φ)).any id = true ↔
    u (colEquiv φ (Sum.inl ())) = true := by
  unfold dRow
  rw [hit_iff]
  constructor
  · rintro ⟨c, h, hu⟩
    rcases c with ⟨⟩ | i' | i' | ⟨i', j'⟩
    · exact hu
    all_goals simp at h
  · intro h
    exact ⟨Sum.inl (), by simp, h⟩

lemma hit_clauseRow (C : Clause ℕ) : (hitRow (List.ofFn u) (clauseRow φ C)).any id = true ↔
    ∃ i : Fin (nv φ), (C.contains ((vs φ).getD i 0, true) = true ∧
        u (colEquiv φ (Sum.inr (Sum.inl i))) = true) ∨
      (C.contains ((vs φ).getD i 0, false) = true ∧
        u (colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))) = true) := by
  unfold clauseRow
  rw [hit_iff]
  constructor
  · rintro ⟨c, h, hu⟩
    rcases c with ⟨⟩ | i' | i' | ⟨i', j'⟩
    · rw [clauseEntry_d] at h; exact absurd h (by decide)
    · rw [clauseEntry_x] at h; exact ⟨i', Or.inl ⟨h, hu⟩⟩
    · rw [clauseEntry_y] at h; exact ⟨i', Or.inr ⟨h, hu⟩⟩
    · rw [clauseEntry_z] at h; exact absurd h (by decide)
  · rintro ⟨i, ⟨h, hu⟩ | ⟨h, hu⟩⟩
    · exact ⟨Sum.inr (Sum.inl i), by rw [clauseEntry_x]; exact h, hu⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl i)), by rw [clauseEntry_y]; exact h, hu⟩

lemma hit_varRow (i : Fin (nv φ)) : (hitRow (List.ofFn u) (varRow φ i)).any id = true ↔
    u (colEquiv φ (Sum.inr (Sum.inl i))) = true ∨
      u (colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))) = true := by
  unfold varRow
  rw [hit_iff]
  have := i.isLt
  constructor
  · rintro ⟨c, h, hu⟩
    rcases c with ⟨⟩ | i' | i' | ⟨i', j'⟩
    · simp at h; omega
    · simp only [colEquiv_x, Bool.or_eq_true, beq_iff_eq] at h
      have : i' = i := by ext; omega
      subst this; exact Or.inl hu
    · simp only [colEquiv_y, Bool.or_eq_true, beq_iff_eq] at h
      have : i' = i := by ext; omega
      subst this; exact Or.inr hu
    · simp only [colEquiv_z, Bool.or_eq_true, beq_iff_eq] at h
      have := i'.isLt
      omega
  · rintro (h | h)
    · exact ⟨Sum.inr (Sum.inl i), by simp, h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl i)), by simp, h⟩

lemma hit_gadRow_true (i : Fin (nv φ)) (j : Fin (tw φ)) :
    (hitRow (List.ofFn u) (gadRow φ i j true)).any id = true ↔
    u (colEquiv φ (Sum.inr (Sum.inl i))) = true ∨
      u (colEquiv φ (Sum.inr (Sum.inr (Sum.inr (i, j))))) = true := by
  unfold gadRow
  rw [hit_iff]
  have := i.isLt
  have := j.isLt
  constructor
  · rintro ⟨c, h, hu⟩
    rcases c with ⟨⟩ | i' | i' | ⟨i', j'⟩
    · simp at h; omega
    · simp only [colEquiv_x, Bool.or_eq_true, beq_iff_eq, ite_true] at h
      have : i' = i := by have := i'.isLt; ext; omega
      subst this; exact Or.inl hu
    · simp only [colEquiv_y, Bool.or_eq_true, beq_iff_eq, ite_true] at h
      have := i'.isLt
      exfalso; omega
    · simp only [colEquiv_z, Bool.or_eq_true, beq_iff_eq, ite_true] at h
      have := i'.isLt
      have := j'.isLt
      rcases h with h | h
      · exfalso; nlinarith
      · have hij : i' = i ∧ j' = j := by
          have h' : (j' : ℕ) + tw φ * i' = j + tw φ * i := by omega
          have := Nat.add_mul_mod_self_left (j' : ℕ) (tw φ) i'
          have := Nat.add_mul_mod_self_left (j : ℕ) (tw φ) i
          have := Nat.add_mul_div_left (j' : ℕ) i' (show 0 < tw φ by omega)
          have := Nat.add_mul_div_left (j : ℕ) i (show 0 < tw φ by omega)
          constructor <;> ext <;> simp_all [Nat.mod_eq_of_lt, Nat.div_eq_of_lt]
        obtain ⟨rfl, rfl⟩ := hij
        exact Or.inr hu
  · rintro (h | h)
    · exact ⟨Sum.inr (Sum.inl i), by simp, h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (i, j))), by simp, h⟩

lemma hit_gadRow_false (i : Fin (nv φ)) (j : Fin (tw φ)) :
    (hitRow (List.ofFn u) (gadRow φ i j false)).any id = true ↔
    u (colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))) = true ∨
      u (colEquiv φ (Sum.inr (Sum.inr (Sum.inr (i, j))))) = true := by
  unfold gadRow
  rw [hit_iff]
  have := i.isLt
  have := j.isLt
  constructor
  · rintro ⟨c, h, hu⟩
    rcases c with ⟨⟩ | i' | i' | ⟨i', j'⟩
    · simp at h; omega
    · simp only [colEquiv_x, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, ite_false] at h
      have := i'.isLt
      exfalso; omega
    · simp only [colEquiv_y, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, ite_false] at h
      have : i' = i := by have := i'.isLt; ext; omega
      subst this; exact Or.inl hu
    · simp only [colEquiv_z, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, ite_false] at h
      have := i'.isLt
      have := j'.isLt
      rcases h with h | h
      · exfalso; nlinarith
      · have hij : i' = i ∧ j' = j := by
          have h' : (j' : ℕ) + tw φ * i' = j + tw φ * i := by omega
          have := Nat.add_mul_mod_self_left (j' : ℕ) (tw φ) i'
          have := Nat.add_mul_mod_self_left (j : ℕ) (tw φ) i
          have := Nat.add_mul_div_left (j' : ℕ) i' (show 0 < tw φ by omega)
          have := Nat.add_mul_div_left (j : ℕ) i (show 0 < tw φ by omega)
          constructor <;> ext <;> simp_all [Nat.mod_eq_of_lt, Nat.div_eq_of_lt]
        obtain ⟨rfl, rfl⟩ := hij
        exact Or.inr hu
  · rintro (h | h)
    · exact ⟨Sum.inr (Sum.inr (Sum.inl i)), by simp, h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (i, j))), by simp, h⟩

end

end Red
