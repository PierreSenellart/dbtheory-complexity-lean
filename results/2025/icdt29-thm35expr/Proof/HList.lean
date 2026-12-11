import Proof.HWF
import Proof.Complete

/-!
# Hardness: lists of positions and units of the constructed structure
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR

theorem mem_allTags (t : Tag) : t ∈ allTags := by cases t <;> decide

theorem lk_inv {R : LinkR} {t t' : Tag} {s : SelT} (h : lk R t = some (t', s)) :
    t ∈ allTags.filter (fun u => decide ((lk R u).map Prod.fst = some t')) :=
  List.mem_filter.mpr ⟨mem_allTags t, by simp [h]⟩

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

noncomputable instance : Nonempty (Out A) := ⟨cstE tU (Or.inl rfl) trivial⟩

/-- A sorted list equal to an `ordList`. -/
theorem ordList_eq {X : Type} [Language.fcProgram.Structure X] [Fintype X] [Nonempty X]
    (hw : WF X) {P : X → Prop} {l : List X} (hl : l.Pairwise Lt) (hm : ∀ a, a ∈ l ↔ P a) :
    ordList P = l := by
  have : Std.Antisymm (Lt (A := X)) :=
    ⟨fun a b h1 h2 => absurd (hw.trans _ _ _ h1 h2) (hw.irrefl a)⟩
  have : Std.Irrefl (Lt (A := X)) := ⟨hw.irrefl⟩
  exact List.Pairwise.eq_of_mem_iff (pairwise_ordList hw P) hl fun a => by
    rw [mem_ordList hw, hm]

variable (A) in
/-- The variables, in the order of the input. -/
noncomputable def sortedV : List A := (Finset.univ.filter fun y : A => IsQVar y).sort (· ≤ ·)

theorem mem_sortedV {y : A} : y ∈ sortedV A ↔ IsQVar y := by
  simp [sortedV]

theorem sortedV_lt : (sortedV A).Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise

theorem nodup_sortedV : (sortedV A).Nodup := Finset.sort_nodup _ _

/-- An element, or a default one if the triple is not an element. -/
noncomputable def mkD (t : Tag) (c : Fin 3 → A) : Out A :=
  if h : DomL t c then ⟨(t, c), h⟩ else cstE tU (Or.inl rfl) trivial

theorem mkD_val {t : Tag} {c : Fin 3 → A} (h : DomL t c) : (mkD t c).1 = (t, c) := by
  have : mkD t c = (⟨(t, c), h⟩ : Out A) := dif_pos h
  rw [this]

/-- The triple of one coordinate. -/
noncomputable def c1 (x : A) : Fin 3 → A := ![x, mn A, mn A]
/-- The triple of two coordinates. -/
noncomputable def c2 (x y : A) : Fin 3 → A := ![x, y, mn A]
/-- The triple of three coordinates. -/
def c3 (x y z : A) : Fin 3 → A := ![x, y, z]
/-- The triple of no coordinate. -/
noncomputable def c0 : Fin 3 → A := fun _ => mn A

@[simp] theorem c1_0 (x : A) : c1 x 0 = x := rfl
@[simp] theorem c1_1 (x : A) : c1 x 1 = mn A := rfl
@[simp] theorem c1_2 (x : A) : c1 x 2 = mn A := rfl
@[simp] theorem c2_0 (x y : A) : c2 x y 0 = x := rfl
@[simp] theorem c2_1 (x y : A) : c2 x y 1 = y := rfl
@[simp] theorem c2_2 (x y : A) : c2 x y 2 = mn A := rfl
@[simp] theorem c3_0 (x y z : A) : c3 x y z 0 = x := rfl
@[simp] theorem c3_1 (x y z : A) : c3 x y z 1 = y := rfl
@[simp] theorem c3_2 (x y z : A) : c3 x y z 2 = z := rfl
@[simp] theorem c0_j (j : Fin 3) : (c0 : Fin 3 → A) j = mn A := rfl

theorem pad_c0 (t : Tag) : Pad t (c0 : Fin 3 → A) := fun _ _ => rfl
theorem pad_c1 {t : Tag} (h : arT t = 1) (x : A) : Pad t (c1 x) := by
  intro j hj; fin_cases j <;> simp_all
theorem pad_c2 {t : Tag} (h : arT t = 2) (x y : A) : Pad t (c2 x y) := by
  intro j hj; fin_cases j <;> simp_all
theorem pad_c3 {t : Tag} (h : arT t = 3) (x y z : A) : Pad t (c3 x y z) := by
  intro j hj; have := j.2; omega

theorem eq_c0 {t : Tag} {c : Fin 3 → A} (hp : Pad t c) (h : arT t = 0) : c = c0 :=
  funext fun j => hp j (by omega)
theorem eq_c1 {t : Tag} {c : Fin 3 → A} (hp : Pad t c) (h : arT t = 1) : c = c1 (c 0) := by
  funext j; fin_cases j
  · rfl
  · exact hp 1 (by simp [h])
  · exact hp 2 (by simp [h])
theorem eq_c2 {t : Tag} {c : Fin 3 → A} (hp : Pad t c) (h : arT t = 2) : c = c2 (c 0) (c 1) := by
  funext j; fin_cases j
  · rfl
  · rfl
  · exact hp 2 (by simp [h])
theorem eq_c3 (c : Fin 3 → A) : c = c3 (c 0) (c 1) (c 2) := by
  funext j; fin_cases j <;> rfl

theorem selC_sN (c : Fin 3 → A) : selC sN c = c0 := by
  funext j; fin_cases j <;> rfl
theorem selC_s0 (c : Fin 3 → A) : selC s0 c = c1 (c 0) := by
  funext j; fin_cases j <;> rfl
theorem selC_s1 (c : Fin 3 → A) : selC s1 c = c1 (c 1) := by
  funext j; fin_cases j <;> rfl
theorem selC_s2 (c : Fin 3 → A) : selC s2 c = c1 (c 2) := by
  funext j; fin_cases j <;> rfl
theorem selC_s01 (c : Fin 3 → A) : selC s01 c = c2 (c 0) (c 1) := by
  funext j; fin_cases j <;> rfl
theorem selC_s012 (c : Fin 3 → A) : selC s012 c = c3 (c 0) (c 1) (c 2) := by
  funext j; fin_cases j <;> rfl

theorem c1_inj {x y : A} (h : c1 x = c1 y) : x = y := congrFun h 0
theorem c2_inj {x y x' y' : A} (h : c2 x y = c2 x' y') : x = x' ∧ y = y' :=
  ⟨congrFun h 0, congrFun h 1⟩
theorem c3_inj {x y z x' y' z' : A} (h : c3 x y z = c3 x' y' z') : x = x' ∧ y = y' ∧ z = z' :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

/-- A row: the elements of tag `t` whose coordinates are `g y`, for the variables `y`, in
order. -/
noncomputable def row (t : Tag) (g : A → Fin 3 → A) : List (Out A) :=
  (sortedV A).map fun y => mkD t (g y)

theorem row_pairwise {t : Tag} {g : A → Fin 3 → A} (hd : ∀ y, IsQVar y → DomL t (g y))
    (hg : ∀ y y', y < y' → LtL (t, g y) (t, g y')) : (row t g).Pairwise Lt := by
  rw [row, List.pairwise_map]
  refine (sortedV_lt (A := A)).imp_of_mem fun {y y'} hy hy' h => ?_
  rw [out_lt, mkD_val (hd y (mem_sortedV.mp hy)), mkD_val (hd y' (mem_sortedV.mp hy'))]
  exact hg y y' h

theorem mem_row {t : Tag} {g : A → Fin 3 → A} (hd : ∀ y, IsQVar y → DomL t (g y)) (p : Out A) :
    p ∈ row t g ↔ ∃ y, IsQVar y ∧ p.1 = (t, g y) := by
  rw [row, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_sortedV.mp hy, mkD_val (hd y (mem_sortedV.mp hy))⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨y, mem_sortedV.mpr hy, out_ext (by rw [mkD_val (hd y hy), he])⟩

theorem length_row (t : Tag) (g : A → Fin 3 → A) : (row t g).length = (sortedV A).length := by
  simp [row]

theorem ltL_c1 {t : Tag} {y y' : A} (h : y < y') : LtL (t, c1 y) (t, c1 y') :=
  Or.inr ⟨rfl, Or.inl h⟩
theorem ltL_c2 {t : Tag} {x y y' : A} (h : y < y') : LtL (t, c2 x y) (t, c2 x y') :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩
theorem ltL_c3 {t : Tag} {x x' y y' : A} (h : y < y') : LtL (t, c3 x x' y) (t, c3 x x' y') :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- Sources of a link to a target tag. -/
def srcs (R : LinkR) (t' : Tag) : List Tag :=
  allTags.filter (fun u => decide ((lk R u).map Prod.fst = some t'))

theorem link_src {R : LinkR} {p o : Tag × (Fin 3 → A)} (h : LinkL R p o) :
    p.1 ∈ srcs R o.1 := by
  obtain ⟨s, hs, -⟩ := h
  exact lk_inv hs

theorem link_iff {R : LinkR} {p o : Tag × (Fin 3 → A)} :
    LinkL R p o ↔ ∃ s, lk R p.1 = some (o.1, s) ∧ o.2 = selC s p.2 := Iff.rfl

end FCProof
