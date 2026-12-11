import Proof.HardParse

/-!
# The reduction from non-3-colorability: removing the stops from the output word
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {V : Type} [LinearOrder V] [Language.graph.Structure V] [Fintype V] [Nonempty V]

/-- Removing stops. -/
abbrev noStop (w : List Letter) : List Letter := w.filter fun c => c ≠ .stop

theorem flatMap_sortV_min {β : Type} (G : V → List β) (hG : ∀ v, v ≠ minV → G v = []) :
    (sortV V).flatMap G = G minV := by
  obtain ⟨rest, hr, hne⟩ := sortV_eq (V := V)
  rw [hr, List.flatMap_cons]
  have : rest.flatMap G = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro v hv
    exact hG v (hne v hv)
  rw [this, List.append_nil]

theorem noStop_map_min (g : V → Letter) (hg : ∀ v, v ≠ minV → g v = .stop)
    (hm : g minV ≠ .stop) : noStop ((sortV V).map g) = [g minV] := by
  obtain ⟨rest, hr, hne⟩ := sortV_eq (V := V)
  rw [hr, noStop, List.map_cons, List.filter_cons_of_pos (by simpa using hm)]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  simp [hg v (hne v hv)]

theorem noStop_map_all (g : V → Letter) (hg : ∀ v, g v ≠ .stop) :
    noStop ((sortV V).map g) = (sortV V).map g := by
  rw [noStop, List.filter_eq_self]
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨v, -, rfl⟩ := hc
  simpa using hg v

theorem noStop_map_none {α : Type} (l : List α) (g : α → Letter) (hg : ∀ v, g v = .stop) :
    noStop (l.map g) = [] := by
  rw [noStop, List.filter_eq_nil_iff]
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨v, -, rfl⟩ := hc
  simp [hg v]

theorem noStop_flatMap {α : Type} (l : List α) (F : α → List Letter) :
    noStop (l.flatMap F) = l.flatMap fun a => noStop (F a) := List.filter_flatMap

theorem noStop_append (a b : List Letter) : noStop (a ++ b) = noStop a ++ noStop b :=
  List.filter_append _ _

theorem map_blockL (tags : List HTag) (g : HTag × (Fin 3 → V) → Letter) :
    (blockL V tags).map g = (sortV V).flatMap fun x => (sortV V).flatMap fun y =>
      tags.flatMap fun t => (sortV V).map fun w => g (posOf t x y w) := by
  simp [blockL, List.map_flatMap, List.map_map, Function.comp_def]

theorem noStop_head : noStop ((blockL V headTags).map (ltrOf Edge minV)) = [Letter.close] := by
  rw [map_blockL, noStop_flatMap, flatMap_sortV_min]
  · rw [noStop_flatMap, flatMap_sortV_min]
    · simp only [headTags, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [noStop_map_min]
      · simp [ltrOf]
      · intro v hv; simp [ltrOf, hv]
      · simp [ltrOf]
    · intro y hy
      simp only [headTags, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact noStop_map_none _ _ (fun w => by simp [ltrOf, hy])
  · intro x hx
    rw [noStop_flatMap, List.flatMap_eq_nil_iff]
    intro y _
    simp only [headTags, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact noStop_map_none _ _ (fun w => by simp [ltrOf, hx])

theorem noStop_tail : noStop ((blockL V tailTags).map (ltrOf Edge minV)) = tailW := by
  rw [map_blockL, noStop_flatMap, flatMap_sortV_min]
  · rw [noStop_flatMap, flatMap_sortV_min]
    · rw [tailTags, List.flatMap_map, noStop_flatMap]
      have : ∀ i : Fin tailW.length, noStop ((sortV V).map fun w =>
          ltrOf Edge minV (posOf (Sum.inr (Sum.inr i)) minV minV w)) = [tailW.get i] := by
        intro i
        rw [noStop_map_min]
        · simp [ltrOf]
        · intro v hv; simp [ltrOf, hv]
        · simpa [ltrOf] using tailW_ne_stop i
      simp only [this]
      rw [← List.map_eq_flatMap]
      exact List.map_get_finRange tailW
    · intro y hy
      rw [noStop_flatMap, List.flatMap_eq_nil_iff]
      intro t ht
      simp only [tailTags, List.mem_map] at ht
      obtain ⟨i, -, rfl⟩ := ht
      exact noStop_map_none _ _ (fun w => by simp [ltrOf, hy])
  · intro x hx
    rw [noStop_flatMap, List.flatMap_eq_nil_iff]
    intro y _
    rw [noStop_flatMap, List.flatMap_eq_nil_iff]
    intro t ht
    simp only [tailTags, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact noStop_map_none _ _ (fun w => by simp [ltrOf, hx])

theorem bodyTags_eq : bodyTags = [Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2),
    Sum.inr (Sum.inl 3), Sum.inr (Sum.inl 4), Sum.inr (Sum.inl 5)] := by decide

theorem noStop_cell (x y : V) :
    noStop (bodyTags.flatMap fun t => (sortV V).map fun w => ltrOf Edge minV (posOf t x y w)) =
      if Edge x y then factW' ((sortV V).map fun _ => false) (vDigits x) (vDigits y) else [] := by
  rw [bodyTags_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, noStop_append]
  split_ifs with he
  · have e0 : noStop ((sortV V).map fun w => ltrOf Edge minV (posOf (Sum.inr (Sum.inl 0)) x y w)) =
        ((sortV V).map fun _ => false).map digS := by
      rw [noStop_map_all _ (fun v => by simp [ltrOf, he, bodyLetter])]
      simp [ltrOf, he, bodyLetter, digS]
    have e1 : noStop ((sortV V).map fun w => ltrOf Edge minV (posOf (Sum.inr (Sum.inl 1)) x y w)) =
        (vDigits x).map digE := by
      rw [noStop_map_all _ (fun v => by simp only [ltrOf, he, bodyLetter]; split_ifs <;> simp_all)]
      simp only [vDigits, List.map_map]
      congr 1
      funext v
      simp only [Function.comp, ltrOf, he, bodyLetter, digE]
      split_ifs <;> simp_all
    have e3 : noStop ((sortV V).map fun w => ltrOf Edge minV (posOf (Sum.inr (Sum.inl 3)) x y w)) =
        (vDigits y).map digE := by
      rw [noStop_map_all _ (fun v => by simp only [ltrOf, he, bodyLetter]; split_ifs <;> simp_all)]
      simp only [vDigits, List.map_map]
      congr 1
      funext v
      simp only [Function.comp, ltrOf, he, bodyLetter, digE]
      split_ifs <;> simp_all
    have emin : ∀ s : Fin 6, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 3 →
        noStop ((sortV V).map fun w => ltrOf Edge minV (posOf (Sum.inr (Sum.inl s)) x y w)) =
          [if s.val = 5 then Letter.close else Letter.sep] := by
      intro s h0 h1 h3
      rw [noStop_map_min]
      · simp [ltrOf, he, bodyLetter, h0, h1, h3]
      · intro v hv; simp [ltrOf, he, bodyLetter, h0, h1, h3, hv]
      · simp only [ltrOf, bodyLetter, h0, h1, h3, posOf, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, he, if_true, if_false]
        split_ifs <;> simp
    rw [e0, e1, e3, emin 2 (by decide) (by decide) (by decide),
      emin 4 (by decide) (by decide) (by decide), emin 5 (by decide) (by decide) (by decide)]
    simp [factW']
  · have hnone : ∀ s : Fin 6, noStop ((sortV V).map fun w =>
        ltrOf Edge minV (posOf (Sum.inr (Sum.inl s)) x y w)) = [] :=
      fun s => noStop_map_none _ _ (fun w => by simp [ltrOf, he])
    simp only [hnone, List.append_nil]

theorem noStop_body : noStop ((blockL V bodyTags).map (ltrOf Edge minV)) = bodyW V := by
  rw [map_blockL, noStop_flatMap, bodyW]
  congr 1
  funext x
  rw [noStop_flatMap]
  congr 1
  funext y
  exact noStop_cell x y

theorem noStop_word : noStop (word (Out V)) = [Letter.close] ++ bodyW V ++ tailW := by
  rw [word_out, allL, List.map_append, List.map_append, noStop_append, noStop_append,
    noStop_head, noStop_body, noStop_tail]

theorem parse_out : parse (word (Out V)) = xG V := by
  rw [parse_filter_stop, ← noStop, noStop_word, parse_filtered]

end Proof

end
