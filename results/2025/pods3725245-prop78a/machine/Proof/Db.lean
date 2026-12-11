import Proof.Sorted

/-! # Membership in the constructed database -/

namespace Red
open Problem

/-- The constructed database. -/
def db (N : ℕ) (P : List (ℕ × ℕ)) : Database := ((triples N P).map ofTriple).toFinset

/-- Source position of edge number `j`. -/
def src (P : List (ℕ × ℕ)) (j : ℕ) : ℕ := (P.getD j (0, 0)).1
/-- Target position of edge number `j`. -/
def dst (P : List (ℕ × ℕ)) (j : ℕ) : ℕ := (P.getD j (0, 0)).2

theorem mem_triples {N : ℕ} {P : List (ℕ × ℕ)} {t : ℕ × ℕ × ℕ} :
    t ∈ triples N P ↔ (∃ p < N, t = (2 * p, 0, 2 * p + 1)) ∨
      (∃ j < P.length, src P j < N ∧ t = (2 * src P j + 1, 1, base N j)) ∨
      (∃ j < P.length, dst P j < N ∧ t = (2 * dst P j + 1, 1, base N j + 10)) ∨
      (∃ j < P.length, t ∈ gadgetOf (base N j)) := by
  simp only [triples, vertexBlock, linkFacts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, src, dst]
  constructor
  · rintro (⟨p, hp, rfl | ⟨j, hj, h | h⟩⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i hb
        rw [beq_iff_eq] at hb
        subst h
        exact Or.inr (Or.inl ⟨j, hj, hb ▸ hp, by rw [hb]⟩)
      · simp at h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i hb
        rw [beq_iff_eq] at hb
        subst h
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, hb ▸ hp, by rw [hb]⟩))
      · simp at h
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, h⟩))
  · rintro (⟨p, hp, rfl⟩ | ⟨j, hj, hs, rfl⟩ | ⟨j, hj, hs, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨p, hp, Or.inl rfl⟩
    · refine Or.inl ⟨_, hs, Or.inr ⟨j, hj, Or.inl ?_⟩⟩
      simp
    · refine Or.inl ⟨_, hs, Or.inr ⟨j, hj, Or.inr ?_⟩⟩
      simp
    · exact Or.inr ⟨j, hj, h⟩

theorem mem_db {N : ℕ} {P : List (ℕ × ℕ)} {w w' : ℕ} {x : Letter} :
    (w, x, w') ∈ db N P ↔ ∃ t ∈ triples N P, t.1 = w ∧ letterOf t.2.1 = x ∧ t.2.2 = w' := by
  simp only [db, List.mem_toFinset, List.mem_map, ofTriple, Prod.mk.injEq]

/-- Validity of the index graph: positions are in range. -/
def Valid (N : ℕ) (P : List (ℕ × ℕ)) : Prop := ∀ j < P.length, src P j < N ∧ dst P j < N

section
variable {N : ℕ} {P : List (ℕ × ℕ)} {w w' : ℕ}

theorem mem_a : (w, .a, w') ∈ db N P ↔
    (∃ p < N, w = 2 * p ∧ w' = 2 * p + 1) ∨
    (∃ j < P.length, w = base N j + 5 ∧ w' = base N j + 6) := by
  rw [mem_db]
  constructor
  · rintro ⟨t, ht, rfl, hx, rfl⟩
    rcases mem_triples.1 ht with ⟨p, hp, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, hg⟩
    · exact Or.inl ⟨p, hp, rfl, rfl⟩
    · simp [letterOf] at hx
    · simp [letterOf] at hx
    · simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [letterOf] at hx
      exact Or.inr ⟨j, hj, rfl, rfl⟩
  · rintro (⟨p, hp, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact ⟨_, mem_triples.2 (Or.inl ⟨p, hp, rfl⟩), rfl, rfl, rfl⟩
    · exact ⟨(base N j + 5, 0, base N j + 6),
        mem_triples.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, by simp [gadgetOf]⟩))), rfl, rfl, rfl⟩

theorem mem_b (hv : Valid N P) : (w, .b, w') ∈ db N P ↔
    (∃ j < P.length, w = 2 * src P j + 1 ∧ w' = base N j) ∨
    (∃ j < P.length, w = 2 * dst P j + 1 ∧ w' = base N j + 10) ∨
    (∃ j < P.length, w = base N j + 6 ∧ w' = base N j + 7) := by
  rw [mem_db]
  constructor
  · rintro ⟨t, ht, rfl, hx, rfl⟩
    rcases mem_triples.1 ht with ⟨p, hp, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, hg⟩
    · simp [letterOf] at hx
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)
    · simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [letterOf] at hx
      exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact ⟨_, mem_triples.2 (Or.inr (Or.inl ⟨j, hj, (hv j hj).1, rfl⟩)), rfl, rfl, rfl⟩
    · exact ⟨_, mem_triples.2 (Or.inr (Or.inr (Or.inl ⟨j, hj, (hv j hj).2, rfl⟩))), rfl, rfl,
        rfl⟩
    · exact ⟨(base N j + 6, 1, base N j + 7),
        mem_triples.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, by simp [gadgetOf]⟩))), rfl, rfl, rfl⟩

theorem mem_gadget_letter {i : ℕ} {x : Letter} (hi : 2 ≤ i) (hx : ∀ k, letterOf k = x ↔ k = i) :
    (w, x, w') ∈ db N P ↔ ∃ j < P.length, (w, i, w') ∈ gadgetOf (base N j) := by
  rw [mem_db]
  constructor
  · rintro ⟨t, ht, rfl, hxx, rfl⟩
    rw [hx] at hxx
    subst hxx
    rcases mem_triples.1 ht with ⟨p, hp, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, hg⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · exact ⟨j, hj, hg⟩
  · rintro ⟨j, hj, hg⟩
    exact ⟨_, mem_triples.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, hg⟩))), rfl, (hx _).2 rfl, rfl⟩

theorem mem_c : (w, .c, w') ∈ db N P ↔ ∃ j < P.length,
    (w = base N j ∧ w' = base N j + 1) ∨ (w = base N j + 7 ∧ w' = base N j + 8) ∨
      (w = base N j + 10 ∧ w' = base N j + 8) := by
  rw [mem_gadget_letter (i := 2) le_rfl (fun k => by
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [letterOf])]
  simp [gadgetOf]

theorem mem_d : (w, .d, w') ∈ db N P ↔ ∃ j < P.length,
    (w = base N j + 1 ∧ w' = base N j + 2) ∨ (w = base N j + 8 ∧ w' = base N j + 9) := by
  rw [mem_gadget_letter (i := 3) (by omega) (fun k => by
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [letterOf])]
  simp [gadgetOf]

theorem mem_e : (w, .e, w') ∈ db N P ↔ ∃ j < P.length,
    (w = base N j ∧ w' = base N j + 3) ∨ (w = base N j + 7 ∧ w' = base N j + 3) := by
  rw [mem_gadget_letter (i := 4) (by omega) (fun k => by
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [letterOf])]
  simp [gadgetOf]

theorem mem_f : (w, .f, w') ∈ db N P ↔ ∃ j < P.length,
    w = base N j + 3 ∧ w' = base N j + 4 := by
  rw [mem_db]
  constructor
  · rintro ⟨t, ht, rfl, hxx, rfl⟩
    rcases mem_triples.1 ht with ⟨p, hp, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ | ⟨j, hj, hg⟩
    · simp [letterOf] at hxx
    · simp [letterOf] at hxx
    · simp [letterOf] at hxx
    · simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [letterOf] at hxx
      exact ⟨j, hj, rfl, rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨(base N j + 3, 5, base N j + 4),
      mem_triples.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, by simp [gadgetOf]⟩))), rfl, rfl, rfl⟩

end

end Red
