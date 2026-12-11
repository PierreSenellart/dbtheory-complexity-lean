import Proof.HardInterp

/-!
# The reduction from non-3-colorability: the output word

The positions of the output structure, listed in increasing order, and the output word.
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {V : Type} [LinearOrder V] [Language.graph.Structure V] [Fintype V] [Nonempty V]

/-- A position. -/
abbrev posOf (t : HTag) (x y w : V) : HTag × (Fin 3 → V) := (t, ![x, y, w])

/-- The vertices in increasing order. -/
def sortV (V : Type) [LinearOrder V] [Fintype V] : List V := (Finset.univ : Finset V).sort (· ≤ ·)

theorem sortV_pairwise : (sortV V).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2

theorem mem_sortV (x : V) : x ∈ sortV V := by simp [sortV]

theorem sortV_eq : ∃ rest, sortV V = minV :: rest ∧ ∀ v ∈ rest, v ≠ minV := by
  have hpw := sortV_pairwise (V := V)
  rcases h : sortV V with _ | ⟨a, rest⟩
  · exact absurd (h ▸ mem_sortV (minV : V)) (by simp)
  · rw [h] at hpw
    have ha : a = minV := by
      apply le_antisymm
      · rcases List.mem_cons.mp (h ▸ mem_sortV (minV : V)) with e | e
        · rw [e]
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 _ e)
      · exact Finset.min'_le _ _ (Finset.mem_univ _)
    subst ha
    exact ⟨rest, rfl, fun v hv => ne_of_gt ((List.pairwise_cons.mp hpw).1 v hv)⟩

/-- The positions of a section, in increasing order. -/
def blockL (V : Type) [LinearOrder V] [Fintype V] (tags : List HTag) :
    List (HTag × (Fin 3 → V)) :=
  (sortV V).flatMap fun x => (sortV V).flatMap fun y => tags.flatMap fun t =>
    (sortV V).map fun w => posOf t x y w

theorem mem_blockL (tags : List HTag) (p : HTag × (Fin 3 → V)) :
    p ∈ blockL V tags ↔ ∃ x y t w, t ∈ tags ∧ p = posOf t x y w := by
  simp only [blockL, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, -, y, -, t, ht, w, -, rfl⟩
    exact ⟨x, y, t, w, ht, rfl⟩
  · rintro ⟨x, y, t, w, ht, rfl⟩
    exact ⟨x, mem_sortV x, y, mem_sortV y, t, ht, w, mem_sortV w, rfl⟩

theorem pw_flatMap {α β : Type} {R : β → β → Prop} {S : α → α → Prop} (l : List α)
    (f : α → List β) (hl : l.Pairwise S) (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hc : ∀ a ∈ l, ∀ b ∈ l, S a b → ∀ x ∈ f a, ∀ y ∈ f b, R x y) : (l.flatMap f).Pairwise R :=
  List.pairwise_flatMap.mpr ⟨hf, hl.imp_of_mem fun ha hb h => hc _ ha _ hb h⟩

theorem keyLt_pos {t t' : HTag} {x y w x' y' w' : V} :
    KeyLt (posOf t x y w) (posOf t' x' y' w') ↔ secOf t < secOf t' ∨ secOf t = secOf t' ∧
      (x < x' ∨ x = x' ∧ (y < y' ∨ y = y' ∧ (slotOf t < slotOf t' ∨ slotOf t = slotOf t' ∧
        w < w'))) := by
  rw [keyLt_iff]; simp

theorem blockL_pairwise (tags : List HTag) (s0 : ℕ) (hsec : ∀ t ∈ tags, secOf t = s0)
    (hslot : tags.Pairwise fun t t' => slotOf t < slotOf t') :
    (blockL V tags).Pairwise KeyLt := by
  unfold blockL
  apply pw_flatMap _ _ sortV_pairwise
  · intro x _
    apply pw_flatMap _ _ sortV_pairwise
    · intro y _
      apply pw_flatMap _ _ hslot
      · intro t _
        rw [List.pairwise_map]
        refine sortV_pairwise.imp fun h => ?_
        rw [keyLt_pos]; simp [h]
      · intro t ht t' ht' h p hp q hq
        simp only [List.mem_map] at hp hq
        obtain ⟨w, -, rfl⟩ := hp
        obtain ⟨w', -, rfl⟩ := hq
        rw [keyLt_pos, hsec t ht, hsec t' ht']; simp [h]
    · intro y _ y' _ h p hp q hq
      simp only [List.mem_flatMap, List.mem_map] at hp hq
      obtain ⟨t, ht, w, -, rfl⟩ := hp
      obtain ⟨t', ht', w', -, rfl⟩ := hq
      rw [keyLt_pos, hsec t ht, hsec t' ht']; simp [h]
  · intro x _ x' _ h p hp q hq
    simp only [List.mem_flatMap, List.mem_map] at hp hq
    obtain ⟨y, -, t, ht, w, -, rfl⟩ := hp
    obtain ⟨y', -, t', ht', w', -, rfl⟩ := hq
    rw [keyLt_pos, hsec t ht, hsec t' ht']; simp [h]

/-- The tags of the head. -/
def headTags : List HTag := [Sum.inl 0]

/-- The tags of the body. -/
def bodyTags : List HTag := (List.finRange 6).map fun s => Sum.inr (Sum.inl s)

/-- The tags of the tail. -/
def tailTags : List HTag := (List.finRange tailW.length).map fun i => Sum.inr (Sum.inr i)

/-- All positions, in increasing order. -/
def allL (V : Type) [LinearOrder V] [Fintype V] : List (HTag × (Fin 3 → V)) :=
  blockL V headTags ++ blockL V bodyTags ++ blockL V tailTags

theorem allL_pairwise : (allL V).Pairwise KeyLt := by
  have hfin : ∀ k, (List.finRange k).Pairwise (· < ·) := fun k => List.pairwise_lt_finRange k
  have h1 := blockL_pairwise (V := V) headTags 0 (by simp [headTags, secOf]) (by simp [headTags])
  have h2 := blockL_pairwise (V := V) bodyTags 1 (by simp [bodyTags, secOf])
    (by rw [bodyTags, List.pairwise_map]; exact (hfin 6).imp fun h => by simpa [slotOf] using h)
  have h3 := blockL_pairwise (V := V) tailTags 2 (by simp [tailTags, secOf])
    (by rw [tailTags, List.pairwise_map]; exact (hfin _).imp fun h => by simpa [slotOf] using h)
  have hsec : ∀ (tags : List HTag) (s : ℕ), (∀ t ∈ tags, secOf t = s) →
      ∀ p ∈ blockL V tags, secOf p.1 = s := by
    intro tags s h p hp
    obtain ⟨x, y, t, w, ht, rfl⟩ := (mem_blockL tags p).mp hp
    exact h t ht
  have s1 := hsec headTags 0 (by simp [headTags, secOf])
  have s2 := hsec bodyTags 1 (by simp [bodyTags, secOf])
  have s3 := hsec tailTags 2 (by simp [tailTags, secOf])
  unfold allL
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨h1, h2, fun p hp q hq => ?_⟩, h3, fun p hp q hq => ?_⟩
  · rw [keyLt_iff, s1 p hp, s2 q hq]; simp
  · rw [keyLt_iff, s3 q hq]
    rcases List.mem_append.mp hp with hp | hp
    · rw [s1 p hp]; simp
    · rw [s2 p hp]; simp

theorem mem_allL (p : HTag × (Fin 3 → V)) : p ∈ allL V := by
  obtain ⟨t, f⟩ := p
  have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
  rw [hf]
  simp only [allL, List.mem_append]
  rcases t with t | s | i
  · left; left
    exact (mem_blockL _ _).mpr ⟨_, _, Sum.inl t, _, by simp [headTags, Subsingleton.elim t 0], rfl⟩
  · left; right
    exact (mem_blockL _ _).mpr ⟨_, _, Sum.inr (Sum.inl s), _, by simp [bodyTags], rfl⟩
  · right
    exact (mem_blockL _ _).mpr ⟨_, _, Sum.inr (Sum.inr i), _, by simp [tailTags], rfl⟩

theorem keyLt_irrefl (p : HTag × (Fin 3 → V)) : ¬ KeyLt p p := lt_irrefl (keyOf p)

theorem keyLt_asymm (p q : HTag × (Fin 3 → V)) : KeyLt p q → ¬ KeyLt q p :=
  fun h h' => lt_asymm (α := Lex (ℕ × Lex (V × Lex (V × Lex (ℕ × V))))) h h'

theorem keyLt_trans (p q r : HTag × (Fin 3 → V)) : KeyLt p q → KeyLt q r → KeyLt p r :=
  fun h h' => lt_trans (α := Lex (ℕ × Lex (V × Lex (V × Lex (ℕ × V))))) h h'

theorem keyLt_total (p q : HTag × (Fin 3 → V)) : KeyLt p q ∨ p = q ∨ KeyLt q p := by
  rcases lt_trichotomy (keyOf p) (keyOf q) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (keyOf_injective h))
  · exact Or.inr (Or.inr h)

theorem allL_nodup : (allL V).Nodup :=
  List.Pairwise.imp (fun {a b} (h : KeyLt a b) (e : a = b) => by subst e; exact keyLt_irrefl _ h)
    allL_pairwise

/-! ### The output structure -/

/-- The output structure. -/
abbrev Out (V : Type) : Type := hardInterp.Map V

theorem out_lt (p q : Out V) : Lt p q ↔ KeyLt p q := by
  obtain ⟨t, f⟩ := p
  obtain ⟨t', f'⟩ := q
  unfold Lt
  rw [FOInterpretation.relMap_map]
  change (ltKeyF t t').Realize _ ↔ _
  rw [← realize_ltKeyF t t' f f']
  apply iff_of_eq
  congr 1
  funext r
  obtain ⟨i, j⟩ := r
  fin_cases i <;> rfl

theorem out_has (c : Letter) (p : Out V) : Has c p ↔ ltrOf Edge minV p = c := by
  obtain ⟨t, f⟩ := p
  unfold Has
  rw [FOInterpretation.relMap_map]
  change (letterF t c).Realize _ ↔ _
  rw [← realize_letterF t c f]
  apply iff_of_eq
  congr 1
  funext r
  obtain ⟨i, j⟩ := r
  fin_cases i
  rfl

instance : Fintype (Out V) := inferInstanceAs (Fintype (HTag × (Fin 3 → V)))

theorem word_out : word (Out V) = (allL V).map (ltrOf Edge minV) :=
  word_eq_map (A := Out V) (allL V) allL_nodup mem_allL
    (allL_pairwise.imp fun h => (out_lt _ _).mpr h)
    (fun x h => keyLt_irrefl x ((out_lt _ _).mp h))
    (fun x y h h' => keyLt_asymm x y ((out_lt _ _).mp h) ((out_lt _ _).mp h'))
    _ (fun x c => out_has c x)

theorem wellFormed_out (b : ℕ) : Spec.wellFormed b (Out V) := by
  show Out V ⊨ wfSentence b
  rw [realize_wfSentence]
  intro x y z
  simp only [out_lt, out_has]
  refine ⟨keyLt_irrefl x, fun h => keyLt_trans _ _ _ h.1 h.2, keyLt_total x y, ⟨_, rfl⟩, ?_⟩
  rintro ⟨⟨c, d⟩, hcd⟩ ⟨h1, h2⟩
  exact hcd (h1.symm.trans h2)

end Proof

end
