import Proof.Addr

/-!
# The columns of the wide corridor, listed in order

`posL` is the list of the columns (sets of digits) in increasing binary order: it
starts at the empty column, ends at the full one, and each column is followed by its
increment.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Classical

variable {A : Type} [Language.wtile.Structure A] [Finite A]

/-- The type of columns (a structure, so that no order instance leaks in). -/
structure PosT (A : Type) [Language.wtile.Structure A] where
  val : A → Prop
  isPos : IsPos val

theorem PosT.val_injective : Function.Injective (PosT.val (A := A)) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ h; cases h; rfl

instance : Finite (PosT A) := Finite.of_injective _ PosT.val_injective

theorem isLinOrd_pos (hlin : IsLinOrd (WTLe (A := A))) :
    IsLinOrd (fun s t : PosT A => WMSetLe WTLe s.val t.val) :=
  let h := isLinOrd_wmSetLe (α := A) hlin
  ⟨fun _ => h.1 _, fun _ _ _ => h.2.1 _ _ _, fun _ _ h1 h2 => PosT.val_injective (h.2.2.1 _ _ h1 h2),
    fun _ _ => h.2.2.2 _ _⟩

/-- The columns, in increasing order. -/
noncomputable def posL (hlin : IsLinOrd (WTLe (A := A))) : List (A → Prop) :=
  letI := (isLinOrd_pos hlin).toLinearOrder
  letI : Fintype (PosT A) := Fintype.ofFinite _
  ((Finset.univ : Finset (PosT A)).sort (· ≤ ·)).map PosT.val

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem posL_pairwise : (posL hlin).Pairwise (fun s t => WMSetLe WTLe s t ∧ s ≠ t) := by
  let _ := (isLinOrd_pos hlin).toLinearOrder
  let _ : Fintype (PosT A) := Fintype.ofFinite _
  have h1 := Finset.pairwise_sort (Finset.univ : Finset (PosT A)) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset (PosT A)) (· ≤ ·)
  unfold posL
  rw [List.pairwise_map]
  refine (h1.and h2).imp fun h => ⟨h.1, fun he => h.2 (PosT.val_injective he)⟩

theorem mem_posL {s : A → Prop} : s ∈ posL hlin ↔ IsPos s := by
  let _ := (isLinOrd_pos hlin).toLinearOrder
  let _ : Fintype (PosT A) := Fintype.ofFinite _
  unfold posL
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩

theorem posL_nodup : (posL hlin).Nodup :=
  (posL_pairwise hlin).imp fun h => h.2

theorem posL_isPos {i : ℕ} (hi : i < (posL hlin).length) : IsPos (posL hlin)[i] :=
  (mem_posL hlin).1 (List.getElem_mem hi)

omit hlin [Finite A] in
theorem empty_isPos : IsPos (fun _ : A => False) := fun _ h => h.elim

theorem posL_ne_nil : posL hlin ≠ [] :=
  List.ne_nil_of_mem ((mem_posL hlin).2 empty_isPos)

theorem posL_length_pos : 0 < (posL hlin).length := List.length_pos_iff.2 (posL_ne_nil hlin)

theorem posL_lt {i j : ℕ} (hi : i < (posL hlin).length) (hj : j < (posL hlin).length)
    (hij : i < j) : WMSetLe WTLe (posL hlin)[i] (posL hlin)[j] ∧ (posL hlin)[i] ≠ (posL hlin)[j] :=
  List.pairwise_iff_getElem.1 (posL_pairwise hlin) i j hi hj hij

theorem posL_le_iff {i j : ℕ} (hi : i < (posL hlin).length) (hj : j < (posL hlin).length) :
    WMSetLe WTLe (posL hlin)[i] (posL hlin)[j] ↔ i ≤ j := by
  have hset := isLinOrd_wmSetLe (α := A) hlin
  constructor
  · intro h
    by_contra hc
    have := posL_lt hlin hj hi (by omega)
    exact this.2 (hset.2.2.1 _ _ this.1 h)
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (posL_lt hlin hi hj h).1
    · exact hset.1 _

omit hlin in
/-- The index of a column. -/
noncomputable def idxP (hlin : IsLinOrd (WTLe (A := A))) (s : A → Prop) : ℕ :=
  (posL hlin).idxOf s

theorem idxP_lt {s : A → Prop} (hs : IsPos s) : idxP hlin s < (posL hlin).length :=
  List.idxOf_lt_length_of_mem ((mem_posL hlin).2 hs)

theorem posL_idxP {s : A → Prop} (hs : IsPos s) : (posL hlin)[idxP hlin s]'(idxP_lt hlin hs) = s :=
  List.getElem_idxOf _

theorem idxP_posL {i : ℕ} (hi : i < (posL hlin).length) : idxP hlin (posL hlin)[i] = i :=
  (posL_nodup hlin).idxOf_getElem i hi

theorem posL_inj {i j : ℕ} {hi : i < (posL hlin).length} {hj : j < (posL hlin).length}
    (h : (posL hlin)[i] = (posL hlin)[j]) : i = j :=
  (posL_nodup hlin).getElem_inj_iff.1 h

/-- Consecutive columns are successors. -/
theorem posL_succPos {i : ℕ} (hi : i + 1 < (posL hlin).length) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (posL hlin)[i])
      (Sum.inl (posL hlin)[i + 1]) := by
  obtain ⟨hle, hne⟩ := posL_lt hlin (i := i) (j := i + 1) (by omega) hi (by omega)
  refine ⟨posL_isPos hlin _, posL_isPos hlin _, hle, fun h => hne ((inl_eq_inl).1 h), ?_⟩
  rintro (r | r) hr h1 h2
  · have hm := idxP_lt hlin hr
    have e := posL_idxP hlin hr
    rw [← e] at h1 h2
    have := (posL_le_iff hlin (by omega) hm).1 h1
    have := (posL_le_iff hlin hm hi).1 h2
    rcases (by omega : idxP hlin r = i ∨ idxP hlin r = i + 1) with h | h
    · left; rw [← e]; simp only [h]
    · right; rw [← e]; simp only [h]
  · exact absurd hr id

theorem posL_inc {i : ℕ} (hi : i + 1 < (posL hlin).length) :
    (posL hlin)[i + 1] = IncOf (posL hlin)[i] :=
  ((succPos_iff hlin).1 (posL_succPos hlin hi)).2.2

theorem posL_not_full {i : ℕ} (hi : i + 1 < (posL hlin).length) : ¬ Full (posL hlin)[i] :=
  ((succPos_iff hlin).1 (posL_succPos hlin hi)).2.1

theorem posL_zero : ∀ x, ¬ ((posL hlin)[0]'(posL_length_pos hlin)) x := by
  have hset := isLinOrd_wmSetLe (α := A) hlin
  have hm := idxP_lt hlin (empty_isPos (A := A))
  have e := posL_idxP hlin (empty_isPos (A := A))
  have h1 := (posL_le_iff hlin (posL_length_pos hlin) hm).2 (Nat.zero_le _)
  rw [e] at h1
  have h2 := wmSetLe_of_empty hlin (s := fun _ => False) (fun _ h => h) ((posL hlin)[0])
  have := hset.2.2.1 _ _ h1 h2
  rw [this]; exact fun _ h => h

theorem posL_last :
    Full ((posL hlin)[(posL hlin).length - 1]'(Nat.sub_one_lt_of_lt (posL_length_pos hlin))) := by
  have hp := posL_length_pos hlin
  have hmax := (maxPos_iff hlin (s := (posL hlin)[(posL hlin).length - 1])).1 ⟨posL_isPos hlin _, ?_⟩
  · exact hmax.2
  rintro (q | q) hq
  · have hm := idxP_lt hlin hq
    have e := posL_idxP hlin hq
    rw [← e]
    exact (posL_le_iff hlin hm (by omega)).2 (by omega)
  · exact absurd hq id

theorem posL_succPos_iff {i j : ℕ} (hi : i < (posL hlin).length) (hj : j < (posL hlin).length) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (posL hlin)[i])
      (Sum.inl (posL hlin)[j]) ↔ j = i + 1 := by
  constructor
  · intro h
    obtain ⟨-, hf, he⟩ := (succPos_iff hlin).1 h
    have hi1 : i + 1 < (posL hlin).length := by
      by_contra hc
      have : i = (posL hlin).length - 1 := by omega
      subst this
      exact hf (posL_last hlin)
    rw [← posL_inc hlin hi1] at he
    exact posL_inj hlin he
  · rintro rfl; exact posL_succPos hlin hj

theorem posL_minPos_iff {i : ℕ} (hi : i < (posL hlin).length) :
    MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (posL hlin)[i]) ↔ i = 0 := by
  rw [minPos_iff hlin]
  constructor
  · rintro ⟨-, he⟩
    have e0 : (posL hlin)[i] = (posL hlin)[0]'(posL_length_pos hlin) :=
      funext fun x => propext (iff_of_false (he x) (posL_zero hlin x))
    exact posL_inj hlin e0
  · rintro rfl; exact ⟨posL_isPos hlin _, posL_zero hlin⟩

theorem posL_maxPos_iff {i : ℕ} (hi : i < (posL hlin).length) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (posL hlin)[i]) ↔
      i = (posL hlin).length - 1 := by
  rw [maxPos_iff hlin]
  constructor
  · rintro ⟨-, hf⟩
    by_contra hc
    exact posL_not_full hlin (i := i) (by omega) hf
  · rintro rfl; exact ⟨posL_isPos hlin _, posL_last hlin⟩

end Proof
