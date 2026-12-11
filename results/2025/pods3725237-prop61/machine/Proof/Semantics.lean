import Problem

/-!
# Containment of `x –K→ y` in `⋀_j x –L_j→ y` as a word property

`γ₁ ⫅ γ₂` holds exactly when every word of `K` has a factor that lies in every `L_j`.
-/

namespace Problem

variable {k : Param}

theorem GraphDB.pathLabel_append (G : GraphDB k) (a b : Fin G.n) (u x : List (Alphabet k)) :
    G.PathLabel a (u ++ x) b ↔ ∃ c, G.PathLabel a u c ∧ G.PathLabel c x b := by
  induction u generalizing a with
  | nil => simp [GraphDB.PathLabel]
  | cons c u ih =>
    simp only [List.cons_append, GraphDB.PathLabel, ih]
    constructor
    · rintro ⟨u', h1, c', h2, h3⟩; exact ⟨c', ⟨u', h1, h2⟩, h3⟩
    · rintro ⟨c', ⟨u', h1, h2⟩, h3⟩; exact ⟨u', h1, c', h2, h3⟩

/-- The path database of a word. -/
def pathDB (w : List (Alphabet k)) : GraphDB k where
  n := w.length + 1
  edges := (Finset.univ : Finset (Fin w.length)).image fun i => (i.castSucc, w[i], i.succ)

theorem mem_pathDB_edges (w : List (Alphabet k)) (a b : Fin (w.length + 1)) (c : Alphabet k) :
    (a, c, b) ∈ (pathDB w).edges ↔ b.val = a.val + 1 ∧ w[a.val]? = some c := by
  change (a, c, b) ∈ Finset.image (fun i : Fin w.length => (i.castSucc, w[i], i.succ)) Finset.univ ↔ _
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    subst h1 h3 h2
    simp
  · rintro ⟨h1, h2⟩
    have ha : a.val < w.length := by
      by_contra h; simp [List.getElem?_eq_none (by omega : w.length ≤ a.val)] at h2
    refine ⟨⟨a.val, ha⟩, Fin.ext rfl, ?_, Fin.ext (by simp [h1])⟩
    rw [List.getElem?_eq_getElem ha] at h2
    exact Option.some.inj h2

theorem pathDB_pathLabel (w : List (Alphabet k)) (a b : Fin (w.length + 1))
    (x : List (Alphabet k)) :
    (pathDB w).PathLabel a x b ↔ b.val = a.val + x.length ∧ x <+: w.drop a.val := by
  induction x generalizing a with
  | nil =>
    simp only [GraphDB.PathLabel, List.length_nil, add_zero, List.nil_prefix, and_true]
    exact ⟨fun h => h ▸ rfl, fun h => Fin.ext h.symm⟩
  | cons c x ih =>
    simp only [GraphDB.PathLabel]
    constructor
    · rintro ⟨a', he, hp⟩
      obtain ⟨h1, h2⟩ := (mem_pathDB_edges w a a' c).1 he
      obtain ⟨h3, h4⟩ := (ih a').1 hp
      refine ⟨by simp; omega, ?_⟩
      have ha : a.val < w.length := by
        by_contra h; simp [List.getElem?_eq_none (by omega : w.length ≤ a.val)] at h2
      rw [List.drop_eq_getElem_cons ha]
      rw [List.getElem?_eq_getElem ha] at h2
      rw [Option.some.inj h2]
      rw [h1, ← List.drop_drop] at h4
      simpa [List.drop_drop] using h4
    · rintro ⟨h1, h2⟩
      have ha : a.val < w.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (by omega)] at h2
        simp at h2
      rw [List.drop_eq_getElem_cons ha] at h2
      simp only [List.cons_prefix_cons] at h2
      refine ⟨(⟨a.val + 1, by omega⟩ : Fin (w.length + 1)), ?_, ?_⟩
      · refine (mem_pathDB_edges w a ⟨a.val + 1, by omega⟩ c).2 ?_
        simp [List.getElem?_eq_getElem ha, h2.1]
      · refine (ih ⟨a.val + 1, by omega⟩).2 ?_
        refine ⟨by simp at h1 ⊢; omega, ?_⟩
        simpa [List.drop_drop, Nat.add_comm] using h2.2

theorem contained_iff (I : Instance) :
    (I.gamma1 k).Contained (I.gamma2 k) ↔
      ∀ w ∈ I.K.lang k, ∃ u x v, w = u ++ x ++ v ∧ ∀ A ∈ I.Ls, x ∈ A.lang k := by
  constructor
  · intro h w hw
    have hsat : (I.gamma1 k).Satisfies (pathDB w) := by
      refine ⟨![(⟨0, by omega⟩ : Fin (w.length + 1)), (⟨w.length, by omega⟩ : Fin (w.length + 1))],
        ?_⟩
      intro α hα
      obtain rfl := List.mem_singleton.1 hα
      refine ⟨w, hw, ?_⟩
      refine (pathDB_pathLabel w _ _ w).2 ?_
      simp [varX, varY]
    obtain ⟨f, hf⟩ := h _ hsat
    by_cases hL : I.Ls = []
    · exact ⟨w, [], [], by simp, by simp [hL]⟩
    obtain ⟨A0, hA0⟩ := List.exists_mem_of_ne_nil _ hL
    let a : Fin (w.length + 1) := f varX
    let b : Fin (w.length + 1) := f varY
    have key : ∀ A ∈ I.Ls, ∃ x ∈ A.lang k, b.val = a.val + x.length ∧ x <+: w.drop a.val := by
      intro A hA
      obtain ⟨x, hx, hp⟩ := hf ⟨varX, A.lang k, varY⟩ (List.mem_map.2 ⟨A, hA, rfl⟩)
      exact ⟨x, hx, (pathDB_pathLabel w a b x).1 hp⟩
    obtain ⟨x0, -, hb0, hp0⟩ := key A0 hA0
    have hab : a.val ≤ b.val := by omega
    have hb : b.val ≤ w.length := Nat.lt_succ_iff.1 b.isLt
    refine ⟨w.take a.val, (w.drop a.val).take (b.val - a.val), w.drop b.val, ?_, ?_⟩
    · have : w.drop a.val = (w.drop a.val).take (b.val - a.val) ++ w.drop b.val := by
        conv_lhs => rw [← List.take_append_drop (b.val - a.val) (w.drop a.val)]
        rw [List.drop_drop, show a.val + (b.val - a.val) = b.val by omega]
      rw [List.append_assoc, ← this, List.take_append_drop]
    · intro A hA
      obtain ⟨x, hx, hb', hp⟩ := key A hA
      obtain ⟨t, ht⟩ := hp
      have : (w.drop a.val).take (b.val - a.val) = x := by
        rw [← ht, List.take_append_of_le_length (by omega)]
        rw [List.take_of_length_le (by omega)]
      rw [this]; exact hx
  · rintro h G ⟨f, hf⟩
    obtain ⟨w, hw, hp⟩ := hf ⟨varX, I.K.lang k, varY⟩ (List.mem_singleton_self _)
    obtain ⟨u, x, v, rfl, hx⟩ := h w hw
    rw [List.append_assoc, GraphDB.pathLabel_append] at hp
    obtain ⟨c1, -, hp⟩ := hp
    rw [GraphDB.pathLabel_append] at hp
    obtain ⟨c2, hp, -⟩ := hp
    refine ⟨![c1, c2], ?_⟩
    intro α hα
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hα
    exact ⟨x, hx A hA, by simpa [varX, varY] using hp⟩

end Problem
