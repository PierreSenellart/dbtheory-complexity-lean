import Proof.ReductionBasic

/-! # From an exact cover to a bounded repair

Every element moves (distance 1) to the first set in `C` among the sets of the cover containing it.
-/

open Cslib.Complexity

namespace Proof.Red

variable {C : List (List ℕ)}

theorem findIdx_congr' {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.findIdx p = l.findIdx q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx_cons, List.findIdx_cons, h a (by simp),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

section Cover

variable {Dc : Finset (List ℕ)} (hD : IsExactCover C Dc)
include hD

theorem cover_unique {u : ℕ} (hu : u ∈ C.flatten) {S₁ S₂ : List ℕ} (h₁ : S₁ ∈ Dc) (hu₁ : u ∈ S₁)
    (h₂ : S₂ ∈ Dc) (hu₂ : u ∈ S₂) : S₁ = S₂ :=
  Finset.card_le_one.mp (hD.2 u hu).le S₁ (by simp [h₁, hu₁]) S₂ (by simp [h₂, hu₂])

theorem cover_exists {u : ℕ} (hu : u ∈ C.flatten) : ∃ S ∈ Dc, u ∈ S := by
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hD.2 u hu]; omega : 0 < (Dc.filter (u ∈ ·)).card)
  exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩

end Cover

/-- The index of the set to which an element moves. -/
noncomputable def g (C : List (List ℕ)) (Dc : Finset (List ℕ)) (u : ℕ) : ℕ :=
  C.findIdx fun S => decide (S ∈ Dc ∧ u ∈ S)

theorem g_spec {Dc : Finset (List ℕ)} (hD : IsExactCover C Dc) {u : ℕ} (hu : u ∈ C.flatten) :
    g C Dc u < C.length ∧ C.getD (g C Dc u) [] ∈ Dc ∧ u ∈ C.getD (g C Dc u) [] := by
  obtain ⟨S, hS, huS⟩ := cover_exists hD hu
  have hlt : g C Dc u < C.length :=
    List.findIdx_lt_length_of_exists ⟨S, hD.1 S hS, by simp [hS, huS]⟩
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  rw [List.getD_eq_getElem _ _ hlt]
  simpa [g] using this

theorem g_eq {Dc : Finset (List ℕ)} (hD : IsExactCover C Dc) {u w : ℕ} (hu : u ∈ C.flatten)
    (hw : w ∈ C.flatten) {S : List ℕ} (hS : S ∈ Dc) (huS : u ∈ S) (hwS : w ∈ S) :
    g C Dc u = g C Dc w := by
  unfold g
  refine findIdx_congr' _ _ _ fun S' _ => ?_
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (cover_unique hD hu h1 h2 hS huS) ▸ hwS⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (cover_unique hD hw h1 h2 hS hwS) ▸ huS⟩

/-- The repair built from an exact cover. -/
noncomputable def Erep (C : List (List ℕ)) (Dc : Finset (List ℕ)) : Problem.Database :=
  (firsts C).map fun t => (0, C.flatten.length + g C Dc (el C t))

theorem repair_of_cover (htr : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) {Dc : Finset (List ℕ)}
    (hD : IsExactCover C Dc) : Problem.IsBoundedRepair (main C) (Erep C Dc) := by
  classical
  constructor
  · rw [cells_main, Erep, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro t ht
    have htL := ((mem_firsts C).mp ht).1
    obtain ⟨hg, -, hmem⟩ := g_spec hD (el_mem C htL)
    refine ⟨rfl, by simp only [main_numPoints]; omega, ?_⟩
    rw [δ_main C (by omega) (by omega), show (main C).threshold = 1 from rfl]
    unfold distQ
    rw [ite_eq_right (by omega)]
    have : adj C t (C.flatten.length + g C Dc (el C t)) = true := by
      simp only [adj, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨htL, by omega⟩, by simpa [el] using hmem⟩
    rw [this, Bool.true_or, ite_eq_left rfl]
  · rw [satisfies_main_iff, Erep]
    intro v hv
    rw [count_map_firsts C (fun t => C.flatten.length + g C Dc (el C t)) v]
    by_cases hex : ∃ t ∈ firsts C, C.flatten.length + g C Dc (el C t) = v
    · right
      obtain ⟨t₀, ht₀, rfl⟩ := hex
      have ht₀L := ((mem_firsts C).mp ht₀).1
      obtain ⟨-, hSD, hS₀⟩ := g_spec hD (el_mem C ht₀L)
      set S := C.getD (g C Dc (el C t₀)) [] with hSdef
      have hcongr : (firsts C).countP (fun t =>
          decide (C.flatten.length + g C Dc (el C t) = C.flatten.length + g C Dc (el C t₀))) =
          (firsts C).countP (fun t => decide (el C t ∈ S)) := by
        refine List.countP_congr fun t ht => ?_
        have htL := ((mem_firsts C).mp ht).1
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          have h' : g C Dc (el C t) = g C Dc (el C t₀) := by omega
          have := (g_spec hD (el_mem C htL)).2.2
          rwa [h'] at this
        · intro h
          rw [g_eq hD (el_mem C htL) (el_mem C ht₀L) hSD h hS₀]
      rw [hcongr, countP_firsts_el C (· ∈ S)]
      have hSC : S ∈ C := hD.1 S hSD
      have hfilter : C.flatten.toFinset.filter (· ∈ S) = S.toFinset := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_flatten.mpr ⟨S, hSC, h⟩, h⟩⟩
      rw [hfilter, List.toFinset_card_of_nodup (htr S hSC).2, (htr S hSC).1]
    · left
      rw [List.countP_eq_zero]
      intro t ht h
      exact hex ⟨t, ht, of_decide_eq_true h⟩

end Proof.Red
