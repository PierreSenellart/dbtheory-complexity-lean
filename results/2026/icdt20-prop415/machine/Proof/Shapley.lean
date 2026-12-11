import Mathlib

/-!
# The permutation formula for Shapley sums

For a finite type `ι`, a distinguished element `a` and an ordering `e : ι ≃ Fin n`, the set of
predecessors of `a` is `predSet e a`. Summing a function of the predecessor set over all
orderings gives the usual subset formula with weights `|B|! (n - 1 - |B|)!`.
-/

open Finset

namespace ShapleyComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The predecessors of `a` in the ordering `e`. -/
def predSet {n : ℕ} (e : ι ≃ Fin n) (a : ι) : Finset ι := univ.filter fun i => e i < e a

theorem mem_predSet {n : ℕ} (e : ι ≃ Fin n) (a i : ι) : i ∈ predSet e a ↔ e i < e a := by
  simp [predSet]

theorem card_predSet {n : ℕ} (e : ι ≃ Fin n) (a : ι) : (predSet e a).card = (e a).val := by
  have h : predSet e a = (univ.filter fun q : Fin n => q < e a).map e.symm.toEmbedding := by
    ext i
    simp only [predSet, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hi
      exact ⟨e i, hi, by simp⟩
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
  rw [h, card_map]
  have : (univ.filter fun q : Fin n => q < e a) = univ.filter fun q : Fin n => (q : ℕ) < (e a : ℕ) := by
    ext q; simp only [mem_filter, mem_univ, true_and]; exact Fin.lt_def
  rw [this, Fin.card_filter_val_lt]
  have := (e a).isLt
  omega

section Fiber

variable (a : ι) (B : Finset ι)

/-- The elements other than `a` and outside `B`. -/
def rest : Finset ι := univ.filter fun i => i ∉ B ∧ i ≠ a

theorem card_rest (haB : a ∉ B) : (rest a B).card = Fintype.card ι - 1 - B.card := by
  have h1 : rest a B = (univ \ B).erase a := by
    ext i; simp [rest, and_comm]
  rw [h1, card_erase_of_mem (by simp [haB]), card_sdiff_of_subset (subset_univ _), card_univ]
  omega

variable {a B}

/-- The ordering built from orderings of `B` and of the rest, with `a` in between. -/
def buildFun {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) (i : ι) : Fin n :=
  if h : i ∈ B then ⟨f ⟨i, h⟩, by
      have := (f ⟨i, h⟩).isLt
      have := card_le_univ B
      omega⟩
  else if h' : i = a then ⟨B.card, by
      have : (insert a B).card ≤ Fintype.card ι := card_le_univ _
      rw [card_insert_of_notMem haB] at this
      omega⟩
  else ⟨B.card + 1 + g ⟨i, by simp [rest, h, h']⟩, by
      have := (g ⟨i, by simp [rest, h, h']⟩).isLt
      have : (insert a B).card ≤ Fintype.card ι := card_le_univ _
      rw [card_insert_of_notMem haB] at this
      omega⟩

theorem buildFun_injective {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) :
    Function.Injective (buildFun hn haB f g) := by
  intro i j hij
  unfold buildFun at hij
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · simp only [hi, hj, dite_true, Fin.mk.injEq] at hij
    have := f.injective (Fin.ext hij)
    simpa using this
  · simp only [hi, hj, dite_true, dite_false, Fin.mk.injEq] at hij
    have := (f ⟨i, hi⟩).isLt
    split_ifs at hij <;> simp at hij <;> omega
  · simp only [hi, hj, dite_true, dite_false, Fin.mk.injEq] at hij
    have := (f ⟨j, hj⟩).isLt
    split_ifs at hij <;> simp at hij <;> omega
  · simp only [hi, hj, dite_false] at hij
    by_cases hia : i = a <;> by_cases hja : j = a
    · rw [hia, hja]
    · simp only [hia, hja, dite_true, dite_false, Fin.mk.injEq] at hij; omega
    · simp only [hia, hja, dite_true, dite_false, Fin.mk.injEq] at hij; omega
    · simp only [hia, hja, dite_false, Fin.mk.injEq] at hij
      have hi' : i ∈ rest a B := by simp [rest, hi, hia]
      have hj' : j ∈ rest a B := by simp [rest, hj, hja]
      have h2 := g.injective (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) (Fin.ext (by omega))
      simpa using h2

/-- The ordering built from orderings of `B` and of the rest. -/
noncomputable def build {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) : ι ≃ Fin n :=
  Equiv.ofBijective (buildFun hn haB f g)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨buildFun_injective hn haB f g, by simp [hn]⟩)

theorem build_apply {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) (i : ι) :
    build hn haB f g i = buildFun hn haB f g i := rfl

theorem build_a {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) :
    (build hn haB f g a).val = B.card := by
  simp [build_apply, buildFun, haB]

theorem predSet_build {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B)
    (f : B ≃ Fin B.card) (g : rest a B ≃ Fin (n - 1 - B.card)) :
    predSet (build hn haB f g) a = B := by
  ext i
  rw [mem_predSet, Fin.lt_def, build_a]
  rw [build_apply]
  unfold buildFun
  by_cases hi : i ∈ B
  · simp only [hi, dite_true, iff_true]
    exact (f ⟨i, hi⟩).isLt
  · simp only [hi, dite_false, iff_false]
    split_ifs <;> simp <;> omega

/-- From an ordering with predecessor set `B`, its restriction to `B`. -/
noncomputable def restrB {n : ℕ} (e : ι ≃ Fin n) (he : predSet e a = B) : B ≃ Fin B.card :=
  Equiv.ofBijective
    (fun b => ⟨e b, by
      have hb : (b : ι) ∈ predSet e a := he ▸ b.2
      rw [mem_predSet] at hb
      have := card_predSet e a
      rw [he] at this
      rw [this]; exact hb⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => by
        simp only [Fin.mk.injEq] at h
        exact Subtype.ext (e.injective (Fin.ext h)), by simp⟩)

/-- From an ordering with predecessor set `B`, its restriction to the rest. -/
noncomputable def restrC {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B) (e : ι ≃ Fin n)
    (he : predSet e a = B) : rest a B ≃ Fin (n - 1 - B.card) :=
  Equiv.ofBijective
    (fun c => ⟨e c - B.card - 1, by
      have hc := c.2
      simp only [rest, mem_filter, mem_univ, true_and] at hc
      have h1 : ¬ (c : ι) ∈ predSet e a := he ▸ hc.1
      rw [mem_predSet, not_lt] at h1
      have h2 : e c ≠ e a := fun h => hc.2 (e.injective h)
      have h3 := card_predSet e a
      rw [he] at h3
      have := (e c).isLt
      have h4 : (e a).val < (e c).val := lt_of_le_of_ne h1 (fun h => h2 (Fin.ext h.symm))
      omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => by
        simp only [Fin.mk.injEq] at h
        have hx := x.2
        have hy := y.2
        simp only [rest, mem_filter, mem_univ, true_and] at hx hy
        have h1 : ¬ (x : ι) ∈ predSet e a := he ▸ hx.1
        have h1' : ¬ (y : ι) ∈ predSet e a := he ▸ hy.1
        rw [mem_predSet, not_lt] at h1 h1'
        have h2 : e x ≠ e a := fun h => hx.2 (e.injective h)
        have h2' : e y ≠ e a := fun h => hy.2 (e.injective h)
        have h3 := card_predSet e a
        rw [he] at h3
        have h4 : (e a).val < (e x).val := lt_of_le_of_ne h1 (fun h => h2 (Fin.ext h.symm))
        have h4' : (e a).val < (e y).val := lt_of_le_of_ne h1' (fun h => h2' (Fin.ext h.symm))
        exact Subtype.ext (e.injective (Fin.ext (by omega))), by
        simp [card_rest a B haB, hn]⟩)

theorem build_restr {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B) (e : ι ≃ Fin n)
    (he : predSet e a = B) : build hn haB (restrB e he) (restrC hn haB e he) = e := by
  ext i
  rw [build_apply]
  have h3 := card_predSet e a
  rw [he] at h3
  unfold buildFun
  by_cases hi : i ∈ B
  · simp [hi, restrB]
  · simp only [hi, dite_false]
    by_cases hia : i = a
    · subst hia; simp [h3]
    · simp only [hia, dite_false, restrC, Equiv.ofBijective_apply]
      have h1 : ¬ i ∈ predSet e a := he ▸ hi
      rw [mem_predSet, not_lt] at h1
      have h2 : e i ≠ e a := fun h => hia (e.injective h)
      have h4 : (e a).val < (e i).val := lt_of_le_of_ne h1 (fun h => h2 (Fin.ext h.symm))
      omega

theorem card_fiber {n : ℕ} (hn : Fintype.card ι = n) (haB : a ∉ B) :
    (univ.filter fun e : ι ≃ Fin n => predSet e a = B).card =
      B.card.factorial * (n - 1 - B.card).factorial := by
  rw [← Fintype.card_subtype]
  have hcard : Fintype.card ((B ≃ Fin B.card) × (rest a B ≃ Fin (n - 1 - B.card))) =
      B.card.factorial * (n - 1 - B.card).factorial := by
    rw [Fintype.card_prod]
    have e1 : B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
    have e2 : rest a B ≃ Fin (n - 1 - B.card) :=
      Fintype.equivFinOfCardEq (by simp [card_rest a B haB, hn])
    rw [Fintype.card_equiv e1, Fintype.card_equiv e2]
    simp [card_rest a B haB, hn]
  rw [← hcard]
  symm
  refine Fintype.card_congr (Equiv.ofBijective
    (fun p => ⟨build hn haB p.1 p.2, predSet_build hn haB p.1 p.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨f, g⟩ ⟨f', g'⟩ h
    simp only [Subtype.mk.injEq] at h
    have hf : f = f' := by
      ext ⟨b, hb⟩
      have := congrArg (fun e : ι ≃ Fin n => (e b).val) h
      simpa [build_apply, buildFun, hb] using this
    have hg : g = g' := by
      ext ⟨c, hc⟩
      have hc' := hc
      simp only [rest, mem_filter, mem_univ, true_and] at hc'
      have := congrArg (fun e : ι ≃ Fin n => (e c).val) h
      simp only [build_apply, buildFun, hc'.1, hc'.2, dite_false] at this
      omega
    rw [hf, hg]
  · rintro ⟨e, he⟩
    exact ⟨(restrB e he, restrC hn haB e he), Subtype.ext (build_restr hn haB e he)⟩

end Fiber

/-- **The permutation formula.** -/
theorem sum_orderings {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : Fintype.card ι = n) (a : ι)
    (F : Finset ι → R) :
    ∑ e : ι ≃ Fin n, F (predSet e a) =
      ∑ B ∈ (univ.erase a).powerset, (B.card.factorial * (n - 1 - B.card).factorial) • F B := by
  rw [← sum_fiberwise_of_maps_to (g := fun e => predSet e a) (t := (univ.erase a).powerset)]
  · refine sum_congr rfl fun B hB => ?_
    have haB : a ∉ B := fun h => by simpa using (mem_powerset.1 hB) h
    rw [sum_congr rfl (g := fun _ => F B) (fun e he => by rw [(mem_filter.1 he).2]),
      sum_const, card_fiber hn haB]
  · intro e _
    rw [mem_powerset]
    intro i hi
    rw [mem_predSet] at hi
    exact mem_erase.2 ⟨fun h => by subst h; exact lt_irrefl _ hi, mem_univ _⟩

end ShapleyComb
