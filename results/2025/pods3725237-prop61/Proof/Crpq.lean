import Problem

/-! # Containment of a single atom in a conjunction of parallel atoms

`x –K→ y ⫅ ⋀ᵢ x –Lᵢ→ y` holds exactly when every word of `K` has a factor lying in every `Lᵢ`. -/

namespace Proof

open Problem

variable {k : ℕ}

theorem pathLabel_append {G : GraphDB k} :
    ∀ (a b : List (Fin k)) (u v : Fin G.n),
      G.PathLabel u (a ++ b) v ↔ ∃ m, G.PathLabel u a m ∧ G.PathLabel m b v
  | [], b, u, v => by simp [GraphDB.PathLabel]
  | c :: a, b, u, v => by
    simp only [List.cons_append, GraphDB.PathLabel]
    constructor
    · rintro ⟨u', he, hp⟩
      obtain ⟨m, h1, h2⟩ := (pathLabel_append a b u' v).mp hp
      exact ⟨m, ⟨u', he, h1⟩, h2⟩
    · rintro ⟨m, ⟨u', he, h1⟩, h2⟩
      exact ⟨u', he, (pathLabel_append a b u' v).mpr ⟨m, h1, h2⟩⟩

/-- The path database of a word. -/
def pathDB (w : List (Fin k)) : GraphDB k where
  n := w.length + 1
  edges := Finset.univ.filter fun e =>
    e.2.2.val = e.1.val + 1 ∧ ∃ h : e.1.val < w.length, w[e.1.val] = e.2.1

theorem mem_pathDB_edges (w : List (Fin k)) (e : Fin (pathDB w).n × Fin k × Fin (pathDB w).n) :
    e ∈ (pathDB w).edges ↔ e.2.2.val = e.1.val + 1 ∧ ∃ h : e.1.val < w.length, w[e.1.val] = e.2.1 := by
  unfold pathDB
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem pathDB_full (w : List (Fin k)) :
    ∀ (i : ℕ) (hi : i + (w.drop i).length < w.length + 1),
      (pathDB w).PathLabel ⟨i, by simp only [pathDB]; omega⟩ (w.drop i)
        ⟨w.length, by simp only [pathDB]; omega⟩ := by
  intro i hi
  induction h : (w.drop i).length generalizing i with
  | zero =>
    have : w.drop i = [] := List.length_eq_zero_iff.mp h
    rw [this]
    simp only [GraphDB.PathLabel, Fin.mk.injEq]
    simp at this
    rw [List.length_drop] at h
    omega
  | succ m ih =>
    have hlt : i < w.length := by rw [List.length_drop] at h; omega
    rw [List.drop_eq_getElem_cons hlt]
    refine ⟨⟨i + 1, by simp only [pathDB]; omega⟩, ?_, ?_⟩
    · rw [mem_pathDB_edges]
      exact ⟨rfl, hlt, rfl⟩
    · have h' : (w.drop (i + 1)).length = m := by simp [List.length_drop] at h ⊢; omega
      exact ih (i + 1) (by omega) h'

theorem pathDB_label (w : List (Fin k)) :
    ∀ (x : List (Fin k)) (u v : Fin (pathDB w).n), (pathDB w).PathLabel u x v →
      v.val = u.val + x.length ∧ x = (w.drop u.val).take x.length
  | [], u, v, h => by
    simp only [GraphDB.PathLabel] at h
    subst h
    simp
  | a :: x, u, v, h => by
    obtain ⟨u', he, hp⟩ := h
    obtain ⟨h1, h2⟩ := pathDB_label w x u' v hp
    rw [mem_pathDB_edges] at he
    obtain ⟨hu', hlt, ha⟩ := he
    simp only at hu' hlt ha
    refine ⟨by simp; omega, ?_⟩
    rw [List.drop_eq_getElem_cons hlt, ha, List.length_cons, List.take_succ_cons, ← hu', ← h2]

/-- **Containment of `x –K→ y` in `⋀ᵢ x –Lᵢ→ y`**, over finite graph databases. -/
theorem contained_iff (LK : Language (Fin k)) {ι : Type*} (Ls : ι → Language (Fin k)) :
    (∀ G : GraphDB k, (∃ u v, ∃ w ∈ LK, G.PathLabel u w v) →
      ∃ u v, ∀ i, ∃ w ∈ Ls i, G.PathLabel u w v) ↔
    ∀ w ∈ LK, w ∈ factorClosure {x | ∀ i, x ∈ Ls i} := by
  constructor
  · intro h w hw
    obtain ⟨u, v, huv⟩ := h (pathDB w) ⟨⟨0, by simp [pathDB]⟩, ⟨w.length, by simp [pathDB]⟩, w, hw,
      by simpa using pathDB_full w 0 (by simp)⟩
    refine ⟨w.take u.val, (w.drop u.val).take (v.val - u.val),
      (w.drop u.val).drop (v.val - u.val), ?_, ?_⟩
    · intro i
      obtain ⟨x, hx, hp⟩ := huv i
      obtain ⟨h1, h2⟩ := pathDB_label w x u v hp
      have : v.val - u.val = x.length := by omega
      rw [this, ← h2]
      exact hx
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro h G ⟨u, v, w, hw, hp⟩
    obtain ⟨a, x, b, hx, rfl⟩ := h w hw
    obtain ⟨m, h1, h2⟩ := (pathLabel_append (a ++ x) b u v).mp hp
    obtain ⟨m', h3, h4⟩ := (pathLabel_append a x u m).mp h1
    exact ⟨m', m, fun i => ⟨x, hx i, h4⟩⟩

end Proof
