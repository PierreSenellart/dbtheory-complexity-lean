import Proof.Walks

/-!
# Further facts on simple walks

* a simple walk is determined by its set of facts and its start (`sw_eq_of_subset`);
* every nonempty walk contains a simple walk with the same ends (`exists_sw_of_walk`);
* the sources of a walk are its start followed by its targets except the last.
-/

namespace Proof

open Problem

lemma map_src_eq {a b : ℕ} : ∀ {fs : List Fact}, IsWalk a fs b →
    fs.map Fact.src = (a :: fs.map Fact.tgt).dropLast
  | [], _ => rfl
  | [f], h => by simp [h.1]
  | f :: g :: gs, h => by
    have := map_src_eq (fs := g :: gs) h.2
    simp only [List.map_cons] at this ⊢
    rw [List.dropLast_cons_cons, h.1, this]

lemma SW.start_not_mem_tgt {a b : ℕ} {fs : List Fact} (h : SW a fs b) (hab : a ≠ b) :
    a ∉ fs.map Fact.tgt := by
  intro ha
  obtain ⟨hw, hne, hs, ht⟩ := h
  have hsrc := map_src_eq hw
  have hlast : (fs.map Fact.tgt).getLast (by simpa using hne) = b := by
    rw [List.getLast_map]; exact hw.getLast_tgt hne
  have hsplit := List.dropLast_append_getLast (l := fs.map Fact.tgt) (by simpa using hne)
  rw [hlast] at hsplit
  rw [← hsplit] at ha
  rcases List.mem_append.1 ha with ha | ha
  · rw [List.dropLast_cons_of_ne_nil (by simpa using hne)] at hsrc
    rw [hsrc] at hs
    exact (List.nodup_cons.1 hs).1 ha
  · exact hab (List.mem_singleton.1 ha)

lemma SW.end_not_mem_src {a b : ℕ} {fs : List Fact} (h : SW a fs b) (hab : a ≠ b) :
    b ∉ fs.map Fact.src := by
  intro hb
  obtain ⟨hw, hne, hs, ht⟩ := h
  have hsrc := map_src_eq hw
  have hlast : (fs.map Fact.tgt).getLast (by simpa using hne) = b := by
    rw [List.getLast_map]; exact hw.getLast_tgt hne
  have hsplit := List.dropLast_append_getLast (l := fs.map Fact.tgt) (by simpa using hne)
  rw [hlast] at hsplit
  rw [hsrc, List.dropLast_cons_of_ne_nil (by simpa using hne)] at hb
  rcases List.mem_cons.1 hb with hb | hb
  · exact hab hb.symm
  · rw [← hsplit] at ht
    exact List.nodup_append.1 ht |>.2.2 b hb b (List.mem_singleton.2 rfl) rfl

/-- A simple walk is determined by its start, its end and its facts. -/
theorem sw_eq_of_subset {a b : ℕ} : ∀ {P Q : List Fact}, SW a P b → SW a Q b →
    (∀ g ∈ Q, g ∈ P) → Q = P
  | [], _, hP, _, _ => absurd rfl hP.2.1
  | _, [], _, hQ, _ => absurd rfl hQ.2.1
  | f :: P', g :: Q', hP, hQ, hsub => by
    -- the first facts agree
    have hg := hsub g (by simp)
    have hfg : g = f := by
      have hs := hP.2.2.1
      rcases List.mem_cons.1 hg with h | h
      · exact h
      · exfalso
        simp only [List.map_cons, List.nodup_cons] at hs
        exact hs.1 (List.mem_map.2 ⟨g, h, by rw [hQ.1.1, hP.1.1]⟩)
    subst hfg
    -- the remaining facts of `Q'` are in `P'`
    have hsub' : ∀ x ∈ Q', x ∈ P' := by
      intro x hx
      rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem _ hx)) with h | h
      · exfalso
        subst h
        have hs := hQ.2.2.1
        simp only [List.map_cons, List.nodup_cons] at hs
        exact hs.1 (List.mem_map.2 ⟨_, hx, rfl⟩)
      · exact h
    by_cases hQ' : Q' = []
    · subst hQ'
      have hgb : g.tgt = b := hQ.1.2
      by_cases hP' : P' = []
      · rw [hP']
      · exfalso
        have ht := hP.2.2.2
        simp only [List.map_cons, List.nodup_cons] at ht
        apply ht.1
        rw [hgb]
        exact List.mem_map.2 ⟨P'.getLast hP', List.getLast_mem hP', hP.1.2.getLast_tgt hP'⟩
    · have hP' : P' ≠ [] := by
        intro h; subst h
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Q' hQ'
        exact absurd (hsub' x hx) (by simp)
      have hPs : SW g.tgt P' b := ⟨hP.1.2, hP', (List.nodup_cons.1 (by simpa using hP.2.2.1)).2,
        (List.nodup_cons.1 (by simpa using hP.2.2.2)).2⟩
      have hQs : SW g.tgt Q' b := ⟨hQ.1.2, hQ', (List.nodup_cons.1 (by simpa using hQ.2.2.1)).2,
        (List.nodup_cons.1 (by simpa using hQ.2.2.2)).2⟩
      rw [sw_eq_of_subset hPs hQs hsub']

lemma exists_dup {α : Type} : ∀ {l : List α}, ¬ l.Nodup →
    ∃ l1 x l2 l3, l = l1 ++ x :: (l2 ++ x :: l3)
  | [], h => absurd List.nodup_nil h
  | y :: l', h => by
    by_cases hy : y ∈ l'
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
      exact ⟨[], y, s, t, by simp⟩
    · have : ¬ l'.Nodup := fun h' => h (List.nodup_cons.2 ⟨hy, h'⟩)
      obtain ⟨l1, x, l2, l3, rfl⟩ := exists_dup this
      exact ⟨y :: l1, x, l2, l3, by simp⟩

/-- Every nonempty walk contains a simple walk with the same ends. -/
theorem exists_sw_of_walk {a b : ℕ} : ∀ (n : ℕ) (fs : List Fact), fs.length ≤ n →
    IsWalk a fs b → fs ≠ [] → ∃ gs, SW a gs b ∧ ∀ g ∈ gs, g ∈ fs
  | 0, fs, hn, _, hne => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | n + 1, fs, hn, hw, hne => by
    by_cases hs : (fs.map Fact.src).Nodup
    · by_cases ht : (fs.map Fact.tgt).Nodup
      · exact ⟨fs, ⟨hw, hne, hs, ht⟩, fun g hg => hg⟩
      · obtain ⟨l1, x, l2, l3, h⟩ := exists_dup ht
        rw [List.map_eq_append_iff] at h
        obtain ⟨A, rest, rfl, rfl, h⟩ := h
        rw [List.map_eq_cons_iff] at h
        obtain ⟨f, rest', rfl, hfx, h⟩ := h
        rw [List.map_eq_append_iff] at h
        obtain ⟨B, rest'', rfl, rfl, h⟩ := h
        rw [List.map_eq_cons_iff] at h
        obtain ⟨g, C, rfl, hgx, rfl⟩ := h
        -- cut out `B ++ [g]`
        have hw' := hw
        rw [isWalk_append] at hw'
        obtain ⟨m, hA, hrest⟩ := hw'
        rw [isWalk_cons, isWalk_append] at hrest
        obtain ⟨hfm, m', hB, hgC⟩ := hrest
        rw [isWalk_cons] at hgC
        have hcut : IsWalk a (A ++ f :: C) b := by
          rw [isWalk_append]
          exact ⟨m, hA, hfm, by rw [hfx, ← hgx]; exact hgC.2⟩
        obtain ⟨gs, hgs, hsub⟩ := exists_sw_of_walk n (A ++ f :: C)
          (by simp only [List.length_append, List.length_cons] at hn ⊢; omega) hcut (by simp)
        refine ⟨gs, hgs, fun y hy => ?_⟩
        have := hsub y hy
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    · obtain ⟨l1, x, l2, l3, h⟩ := exists_dup hs
      rw [List.map_eq_append_iff] at h
      obtain ⟨A, rest, rfl, rfl, h⟩ := h
      rw [List.map_eq_cons_iff] at h
      obtain ⟨f, rest', rfl, hfx, h⟩ := h
      rw [List.map_eq_append_iff] at h
      obtain ⟨B, rest'', rfl, rfl, h⟩ := h
      rw [List.map_eq_cons_iff] at h
      obtain ⟨g, C, rfl, hgx, rfl⟩ := h
      -- cut out `f :: B`
      have hw' := hw
      rw [isWalk_append] at hw'
      obtain ⟨m, hA, hrest⟩ := hw'
      rw [isWalk_cons, isWalk_append] at hrest
      obtain ⟨hfm, m', hB, hgC⟩ := hrest
      have hcut : IsWalk a (A ++ g :: C) b := by
        rw [isWalk_append]
        refine ⟨m, hA, ?_⟩
        rw [isWalk_cons]
        exact ⟨by rw [hgx, ← hfx, hfm], hgC.2⟩
      obtain ⟨gs, hgs, hsub⟩ := exists_sw_of_walk n (A ++ g :: C)
        (by simp only [List.length_append, List.length_cons] at hn ⊢; omega) hcut (by simp)
      refine ⟨gs, hgs, fun y hy => ?_⟩
      have := hsub y hy
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto

/-- The simple walks through a single simple walk. -/
theorem swFin_of_sw {a b : ℕ} {P : List Fact} (hP : SW a P b) :
    swFin P.toFinset a b = {P} := by
  ext Q
  rw [mem_swFin, Finset.mem_singleton]
  constructor
  · rintro ⟨hQ, hsub⟩
    exact sw_eq_of_subset hP hQ fun g hg => List.mem_toFinset.1 (hsub g hg)
  · rintro rfl
    exact ⟨hP, fun g hg => List.mem_toFinset.2 hg⟩

end Proof
