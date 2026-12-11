import Proof.Sem

/-!
# Indices of members along `lt`

A *member* is a position of a rule head or an atom (`PosOf`) or a unit (`UnitOf`); its
owner is unique. The index of a member is its position in the list of the members of its
owner, sorted along `lt`. `First`, `Succ` and `Last` are first-order, and a relation `C`
satisfying the first-order recursion `CorrOK` relates exactly the members of equal index.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity Problem

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

/-- `x` is a member of `o`. -/
def Mem (x o : A) : Prop := PosOf x o ∨ UnitOf x o

/-- `x` is the first member of its owner. -/
def First (x : A) : Prop := ∃ o, Mem x o ∧ ∀ z, Mem z o → ¬ Lt z x

/-- `x'` and `x` are consecutive members of the same owner. -/
def Succ (x' x : A) : Prop :=
  ∃ o, Mem x' o ∧ Mem x o ∧ Lt x' x ∧ ∀ z, Mem z o → ¬ (Lt x' z ∧ Lt z x)

/-- `x` is the last member of its owner. -/
def Last (x : A) : Prop := ∃ o, Mem x o ∧ ∀ z, Mem z o → ¬ Lt x z

/-- The first-order recursion defining equality of indices. -/
def CorrOK (C : A → A → Prop) : Prop :=
  ∀ x y, C x y ↔ ((∃ o, Mem x o) ∧ (∃ o, Mem y o) ∧
    ((First x ∧ First y) ∨ ∃ x' y', Succ x' x ∧ Succ y' y ∧ C x' y'))

/-- The members of `o`, in order. -/
noncomputable def memL (o : A) : List A := ordList (Mem · o)

/-- The index of a member in the list of the members of its owner. -/
noncomputable def gidx (x : A) : ℕ := (memL (theF (Mem x))).idxOf x

section

variable (hw : WF A)
include hw

theorem mem_owner_unique {x o o' : A} (h : Mem x o) (h' : Mem x o') : o = o' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨y, -, hu⟩ := hw.fun_posOf x (hw.typ_posOf x o h).1
    rw [hu o h, hu o' h']
  · exact absurd (hw.typ_posOf x o h).1 (unit_not_pos hw (hw.typ_unitOf x o' h').1)
  · exact absurd (hw.typ_posOf x o' h').1 (unit_not_pos hw (hw.typ_unitOf x o h).1)
  · obtain ⟨y, -, hu⟩ := hw.fun_unitOf x (hw.typ_unitOf x o h).1
    rw [hu o h, hu o' h']

theorem theF_mem {x o : A} (h : Mem x o) : theF (Mem x) = o :=
  theF_of_fun hw ⟨o, h, fun z hz => mem_owner_unique hw hz h⟩ h

theorem mem_memL {x o : A} : x ∈ memL o ↔ Mem x o := mem_ordList hw

theorem gidx_of_mem {x o : A} (h : Mem x o) : gidx x = (memL o).idxOf x := by
  rw [gidx, theF_mem hw h]

theorem gidx_lt {x o : A} (h : Mem x o) : gidx x < (memL o).length := by
  rw [gidx_of_mem hw h]
  exact List.idxOf_lt_length_of_mem ((mem_memL hw).mpr h)

theorem getElem_gidx {x o : A} (h : Mem x o) :
    (memL o)[gidx x]'(gidx_lt hw h) = x := by
  simp only [gidx_of_mem hw h]
  exact List.getElem_idxOf _

theorem gidx_getElem {o : A} {i : ℕ} (hi : i < (memL o).length) :
    gidx ((memL o)[i]) = i := by
  have hm : Mem (memL o)[i] o := (mem_memL hw).mp (List.getElem_mem hi)
  rw [gidx_of_mem hw hm]
  exact (nodup_ordList hw _).idxOf_getElem i hi

theorem memL_pairwise (o : A) : (memL o).Pairwise Lt := pairwise_ordList hw _

theorem lt_iff_gidx {x y o : A} (hx : Mem x o) (hy : Mem y o) : Lt x y ↔ gidx x < gidx y := by
  have hp := memL_pairwise hw o
  have hx' := getElem_gidx hw hx
  have hy' := getElem_gidx hw hy
  constructor
  · intro h
    rcases lt_trichotomy (gidx x) (gidx y) with h1 | h1 | h1
    · exact h1
    · have : x = y := by rw [← hx', ← hy']; simp only [h1]
      subst this; exact absurd h (hw.irrefl _)
    · have := List.pairwise_iff_getElem.mp hp _ _ (gidx_lt hw hy) (gidx_lt hw hx) h1
      rw [hx', hy'] at this
      exact absurd (hw.trans _ _ _ h this) (hw.irrefl _)
  · intro h
    have := List.pairwise_iff_getElem.mp hp _ _ (gidx_lt hw hx) (gidx_lt hw hy) h
    rwa [hx', hy'] at this

theorem eq_of_gidx {x y o : A} (hx : Mem x o) (hy : Mem y o) (h : gidx x = gidx y) : x = y := by
  rw [← getElem_gidx hw hx, ← getElem_gidx hw hy]
  simp only [h]

theorem first_iff {x : A} : First x ↔ (∃ o, Mem x o) ∧ gidx x = 0 := by
  constructor
  · rintro ⟨o, hx, h⟩
    refine ⟨⟨o, hx⟩, ?_⟩
    by_contra hne
    have hlt : gidx x - 1 < (memL o).length := by have := gidx_lt hw hx; omega
    have hm : Mem (memL o)[gidx x - 1] o := (mem_memL hw).mp (List.getElem_mem hlt)
    apply h _ hm
    rw [lt_iff_gidx hw hm hx, gidx_getElem hw hlt]
    omega
  · rintro ⟨⟨o, hx⟩, h0⟩
    refine ⟨o, hx, fun z hz hzx => ?_⟩
    rw [lt_iff_gidx hw hz hx, h0] at hzx
    omega

theorem succ_iff {x' x : A} : Succ x' x ↔ ∃ o, Mem x' o ∧ Mem x o ∧ gidx x = gidx x' + 1 := by
  constructor
  · rintro ⟨o, hx', hx, hlt, h⟩
    refine ⟨o, hx', hx, ?_⟩
    have h1 := (lt_iff_gidx hw hx' hx).mp hlt
    by_contra hne
    have hlt2 : gidx x' + 1 < (memL o).length := by have := gidx_lt hw hx; omega
    have hm : Mem (memL o)[gidx x' + 1] o := (mem_memL hw).mp (List.getElem_mem hlt2)
    apply h _ hm
    rw [lt_iff_gidx hw hx' hm, lt_iff_gidx hw hm hx, gidx_getElem hw hlt2]
    omega
  · rintro ⟨o, hx', hx, h⟩
    refine ⟨o, hx', hx, (lt_iff_gidx hw hx' hx).mpr (by omega), fun z hz ⟨h1, h2⟩ => ?_⟩
    rw [lt_iff_gidx hw hx' hz] at h1
    rw [lt_iff_gidx hw hz hx] at h2
    omega

theorem last_iff {x : A} : Last x ↔ ∃ o, Mem x o ∧ gidx x + 1 = (memL o).length := by
  constructor
  · rintro ⟨o, hx, h⟩
    refine ⟨o, hx, ?_⟩
    have := gidx_lt hw hx
    by_contra hne
    have hlt : gidx x + 1 < (memL o).length := by omega
    have hm : Mem (memL o)[gidx x + 1] o := (mem_memL hw).mp (List.getElem_mem hlt)
    apply h _ hm
    rw [lt_iff_gidx hw hx hm, gidx_getElem hw hlt]
    omega
  · rintro ⟨o, hx, h⟩
    refine ⟨o, hx, fun z hz hzx => ?_⟩
    rw [lt_iff_gidx hw hx hz] at hzx
    have := gidx_lt hw hz
    omega

/-- The relation of equal indices. -/
def CorrT (x y : A) : Prop := (∃ o, Mem x o) ∧ (∃ o, Mem y o) ∧ gidx x = gidx y

theorem corrOK_iff {C : A → A → Prop} (hC : CorrOK C) {x y : A} : C x y ↔ CorrT x y := by
  suffices h : ∀ m, ∀ x y : A, gidx x = m → (C x y ↔ CorrT x y) from h _ x y rfl
  intro m
  induction m with
  | zero =>
    intro x y hx
    rw [hC, CorrT]
    constructor
    · rintro ⟨h1, h2, (⟨-, hy⟩ | ⟨x', y', hs, -, -⟩)⟩
      · exact ⟨h1, h2, by rw [hx, ((first_iff hw).mp hy).2]⟩
      · obtain ⟨o, -, -, he⟩ := (succ_iff hw).mp hs
        omega
    · rintro ⟨h1, h2, he⟩
      exact ⟨h1, h2, Or.inl ⟨(first_iff hw).mpr ⟨h1, hx⟩, (first_iff hw).mpr ⟨h2, by omega⟩⟩⟩
  | succ m ih =>
    intro x y hx
    rw [hC, CorrT]
    constructor
    · rintro ⟨h1, h2, (⟨hfx, -⟩ | ⟨x', y', hs, hs', hc⟩)⟩
      · have := ((first_iff hw).mp hfx).2; omega
      · obtain ⟨o, hx'o, hxo, he⟩ := (succ_iff hw).mp hs
        obtain ⟨o', hy'o, hyo, he'⟩ := (succ_iff hw).mp hs'
        have := ((ih x' y' (by omega)).mp hc).2.2
        exact ⟨h1, h2, by omega⟩
    · rintro ⟨⟨o, hxo⟩, ⟨o', hyo⟩, he⟩
      refine ⟨⟨o, hxo⟩, ⟨o', hyo⟩, Or.inr ?_⟩
      have hlx : m < (memL o).length := by have := gidx_lt hw hxo; omega
      have hly : m < (memL o').length := by have := gidx_lt hw hyo; omega
      have hmx : Mem (memL o)[m] o := (mem_memL hw).mp (List.getElem_mem hlx)
      have hmy : Mem (memL o')[m] o' := (mem_memL hw).mp (List.getElem_mem hly)
      refine ⟨_, _, (succ_iff hw).mpr ⟨o, hmx, hxo, ?_⟩, (succ_iff hw).mpr ⟨o', hmy, hyo, ?_⟩, ?_⟩
      · rw [gidx_getElem hw hlx]; omega
      · rw [gidx_getElem hw hly]; omega
      · refine (ih _ _ (gidx_getElem hw hlx)).mpr ⟨⟨o, hmx⟩, ⟨o', hmy⟩, ?_⟩
        rw [gidx_getElem hw hlx, gidx_getElem hw hly]

theorem corrOK_corrT : CorrOK (CorrT (A := A)) := by
  have key : ∀ x y : A, CorrT x y ↔ CorrT x y := fun _ _ => Iff.rfl
  intro x y
  constructor
  · rintro ⟨⟨o, hxo⟩, ⟨o', hyo⟩, he⟩
    refine ⟨⟨o, hxo⟩, ⟨o', hyo⟩, ?_⟩
    rcases Nat.eq_zero_or_pos (gidx x) with h0 | hpos
    · exact Or.inl ⟨(first_iff hw).mpr ⟨⟨o, hxo⟩, h0⟩, (first_iff hw).mpr ⟨⟨o', hyo⟩, by omega⟩⟩
    · right
      have hlx : gidx x - 1 < (memL o).length := by have := gidx_lt hw hxo; omega
      have hly : gidx y - 1 < (memL o').length := by have := gidx_lt hw hyo; omega
      have hmx : Mem (memL o)[gidx x - 1] o := (mem_memL hw).mp (List.getElem_mem hlx)
      have hmy : Mem (memL o')[gidx y - 1] o' := (mem_memL hw).mp (List.getElem_mem hly)
      refine ⟨_, _, (succ_iff hw).mpr ⟨o, hmx, hxo, ?_⟩, (succ_iff hw).mpr ⟨o', hmy, hyo, ?_⟩,
        ⟨⟨o, hmx⟩, ⟨o', hmy⟩, ?_⟩⟩
      · rw [gidx_getElem hw hlx]; omega
      · rw [gidx_getElem hw hly]; omega
      · rw [gidx_getElem hw hlx, gidx_getElem hw hly]; omega
  · rintro ⟨h1, h2, (⟨hx, hy⟩ | ⟨x', y', hs, hs', hc⟩)⟩
    · exact ⟨h1, h2, by rw [((first_iff hw).mp hx).2, ((first_iff hw).mp hy).2]⟩
    · obtain ⟨o, -, -, he⟩ := (succ_iff hw).mp hs
      obtain ⟨o', -, -, he'⟩ := (succ_iff hw).mp hs'
      have := hc.2.2
      exact ⟨h1, h2, by omega⟩

end

end FCProof

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

section Lists

variable (hw : WF A)
include hw

theorem memL_eq_posL {o : A} (ho : IsRule o ∨ IsEqAtom o ∨ IsRelAtom o) : memL o = posL o := by
  unfold memL posL ordList
  refine List.filter_congr fun z _ => ?_
  suffices h : Mem z o ↔ PosOf z o by simp only [h]
  refine ⟨fun h => h.resolve_right fun hu => ?_, Or.inl⟩
  rcases (hw.typ_unitOf z o hu).2 with hd | hp
  · rcases ho with h | h | h
    · exact sort_excl hw (i := 3) (j := 5) (by decide) hd h
    · exact sort_excl hw (i := 3) (j := 6) (by decide) hd h
    · exact sort_excl hw (i := 3) (j := 7) (by decide) hd h
  · rcases ho with h | h | h
    · exact sort_excl hw (i := 8) (j := 5) (by decide) hp h
    · exact sort_excl hw (i := 8) (j := 6) (by decide) hp h
    · exact sort_excl hw (i := 8) (j := 7) (by decide) hp h

theorem memL_eq_units {o : A} (ho : IsDecl o ∨ IsPos o) : memL o = ordList (UnitOf · o) := by
  unfold memL ordList
  refine List.filter_congr fun z _ => ?_
  suffices h : Mem z o ↔ UnitOf z o by simp only [h]
  refine ⟨fun h => h.resolve_left fun hp => ?_, Or.inr⟩
  rcases (hw.typ_posOf z o hp).2 with h | h | h <;> rcases ho with h' | h'
  · exact sort_excl hw (i := 3) (j := 5) (by decide) h' h
  · exact sort_excl hw (i := 8) (j := 5) (by decide) h' h
  · exact sort_excl hw (i := 3) (j := 6) (by decide) h' h
  · exact sort_excl hw (i := 8) (j := 6) (by decide) h' h
  · exact sort_excl hw (i := 3) (j := 7) (by decide) h' h
  · exact sort_excl hw (i := 8) (j := 7) (by decide) h' h

/-- Two owners have equally many members iff their members correspond by index. -/
theorem length_eq_iff_corr {o1 o2 : A} :
    (memL o1).length = (memL o2).length ↔
      (∀ x, Mem x o1 → ∃ y, Mem y o2 ∧ CorrT x y) ∧ (∀ y, Mem y o2 → ∃ x, Mem x o1 ∧ CorrT x y) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have hl : gidx x < (memL o2).length := h ▸ gidx_lt hw hx
      have hm : Mem (memL o2)[gidx x] o2 := (mem_memL hw).mp (List.getElem_mem hl)
      exact ⟨_, hm, ⟨o1, hx⟩, ⟨o2, hm⟩, (gidx_getElem hw hl).symm⟩
    · have hl : gidx y < (memL o1).length := h ▸ gidx_lt hw hy
      have hm : Mem (memL o1)[gidx y] o1 := (mem_memL hw).mp (List.getElem_mem hl)
      exact ⟨_, hm, ⟨o1, hm⟩, ⟨o2, hy⟩, gidx_getElem hw hl⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hl : (memL o2).length < (memL o1).length := hlt
      have hm : Mem (memL o1)[(memL o2).length] o1 := (mem_memL hw).mp (List.getElem_mem hl)
      obtain ⟨y, hy, hc⟩ := h1 _ hm
      have := gidx_lt hw hy
      rw [← hc.2.2, gidx_getElem hw hl] at this
      omega
    · by_contra hlt
      push Not at hlt
      have hl : (memL o1).length < (memL o2).length := hlt
      have hm : Mem (memL o2)[(memL o1).length] o2 := (mem_memL hw).mp (List.getElem_mem hl)
      obtain ⟨x, hx, hc⟩ := h2 _ hm
      have := gidx_lt hw hx
      rw [hc.2.2, gidx_getElem hw hl] at this
      omega

/-- Two lists of member values are equal iff the owners correspond and corresponding members
have equal values. -/
theorem map_eq_iff_corr {β : Type} {o1 o2 : A} (f g : A → β) :
    (memL o1).map f = (memL o2).map g ↔
      ((memL o1).length = (memL o2).length ∧
        ∀ x y, Mem x o1 → Mem y o2 → CorrT x y → f x = g y) := by
  constructor
  · intro h
    have hl : (memL o1).length = (memL o2).length := by
      simpa using congrArg List.length h
    refine ⟨hl, fun x y hx hy hc => ?_⟩
    have h1 := gidx_lt hw hx
    have h2 : gidx x < (memL o2).length := hl ▸ h1
    have := congrArg (fun l => l[gidx x]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq] at this
    rw [getElem_gidx hw hx] at this
    have hy' : (memL o2)[gidx x] = y := by
      simp only [hc.2.2]; exact getElem_gidx hw hy
    rw [hy'] at this
    exact this
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simpa using hl)
    intro i h1 h2
    simp only [List.getElem_map]
    have h1' : i < (memL o1).length := by simpa using h1
    have h2' : i < (memL o2).length := by simpa using h2
    have hm1 : Mem (memL o1)[i] o1 := (mem_memL hw).mp (List.getElem_mem h1')
    have hm2 : Mem (memL o2)[i] o2 := (mem_memL hw).mp (List.getElem_mem h2')
    exact h _ _ hm1 hm2 ⟨⟨o1, hm1⟩, ⟨o2, hm2⟩, by rw [gidx_getElem hw h1', gidx_getElem hw h2']⟩

end Lists

end FCProof
