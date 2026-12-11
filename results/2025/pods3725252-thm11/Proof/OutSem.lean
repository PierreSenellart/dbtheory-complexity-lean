import Proof.Interp

/-!
# The output of the interpretation, semantically

Facts about the valid raw tuples (`DomSem`): their unused coordinates are the
minimum `m`, so that they are determined by their tag and used coordinates
(`canon_eq`); the identities of strings, positions and digits, with the keys,
determine the elements; and every position has its string, every digit its
position.
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity

section Canon

variable {A : Type} [LinearOrder A]

theorem isMin_eq {a b : A} (ha : IsMin a) (hb : IsMin b) : a = b := le_antisymm (ha b) (hb a)

variable (m : A)

/-- The canonical tuple of a tag and its used coordinates. -/
def canon : XT A → XT A
  | (.inst, _) => (.inst, ![m, m, m, m])
  | (.s0, _) => (.s0, ![m, m, m, m])
  | (.s0p p, w) => (.s0p p, ![w 0, m, m, m])
  | (.s0d p q, w) => (.s0d p q, ![w 0, w 1, m, m])
  | (.cl, w) => (.cl, ![w 0, m, m, m])
  | (.cll p, w) => (.cll p, ![w 0, w 1, m, m])
  | (.clld p q, w) => (.clld p q, ![w 0, w 1, w 2, m])
  | (.clr p, w) => (.clr p, ![w 0, w 1, w 2, m])
  | (.clrd p q, w) => (.clrd p q, ![w 0, w 1, w 2, w 3])
  | (.z, w) => (.z, ![w 0, m, m, m])
  | (.zp p, w) => (.zp p, ![w 0, w 1, m, m])
  | (.zd p q, w) => (.zd p q, ![w 0, w 1, w 2, m])

variable [Language.sat.Structure A]

omit [LinearOrder A] [Language.sat.Structure A] in
theorem fin4_funext {w w' : Fin 4 → A} (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) (h2 : w 2 = w' 2)
    (h3 : w 3 = w' 3) : w = w' := by
  funext j; fin_cases j <;> assumption

/-- Valid tuples are canonical. -/
theorem canon_eq {m : A} (hm : IsMin m) {x : XT A} (h : DomSem x.1 x.2) : canon m x = x := by
  obtain ⟨t, w⟩ := x
  have e : ∀ j, IsMin (w j) → m = w j := fun j hj => isMin_eq hm hj
  cases t <;> simp only [DomSem] at h <;> simp only [canon, Prod.mk.injEq, true_and] <;>
    refine fin4_funext ?_ ?_ ?_ ?_ <;> simp <;> first | rfl | (apply e; tauto)

end Canon

section Facts

variable {A : Type} {m : A}

/-- The kinds of a valid tuple. -/
theorem kinds (x : XT A) :
    x.1 = .inst ∨ (strOf x).isSome ∨ (posStr x).isSome ∨ (pidDig x).isSome := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [strOf, posStr, pidDig]

theorem semS_or_semZ_iff (x : XT A) : (SemS x ∨ SemZ x) ↔ (strOf x).isSome := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [SemS, SemZ, strOf]

theorem not_semS_of_posStr {x : XT A} (h : (posStr x).isSome) : ¬ SemS x ∧ ¬ SemZ x := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp_all [SemS, SemZ, posStr]

theorem not_semS_of_pidDig {x : XT A} (h : (pidDig x).isSome) :
    ¬ SemS x ∧ ¬ SemZ x ∧ posStr x = none := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp_all [SemS, SemZ, posStr, pidDig]

theorem posStr_isSome_iff (x : XT A) : (posStr x).isSome ↔ (pidPos x).isSome := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr, pidPos]

theorem not_semS_and_semZ (x : XT A) : ¬ (SemS x ∧ SemZ x) := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [SemS, SemZ]

theorem strOf_none_of_posStr {x : XT A} (h : (posStr x).isSome) : strOf x = none := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp_all [strOf, posStr]

theorem strOf_none_of_pidDig {x : XT A} (h : (pidDig x).isSome) : strOf x = none := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp_all [strOf, pidDig]

theorem pidDig_none_of_posStr {x : XT A} (h : (posStr x).isSome) : pidDig x = none := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp_all [pidDig, posStr]

variable [LinearOrder A] [Language.sat.Structure A]

/-- String elements are determined by their identity. -/
theorem strOf_inj (hm : IsMin m) {x y : XT A} (hx : DomSem x.1 x.2) (hy : DomSem y.1 y.2)
    (hs : (strOf x).isSome) (h : strOf x = strOf y) : x = y := by
  rw [← canon_eq hm hx, ← canon_eq hm hy]
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  cases t <;> cases t' <;> simp_all [strOf, canon]

/-- Positions are determined by their identity. -/
theorem pidPos_inj (hm : IsMin m) {x y : XT A} (hx : DomSem x.1 x.2) (hy : DomSem y.1 y.2)
    (hs : (pidPos x).isSome) (h : pidPos x = pidPos y) : x = y := by
  rw [← canon_eq hm hx, ← canon_eq hm hy]
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  cases t <;> cases t' <;> simp_all [pidPos, canon]

/-- Digits are determined by their position and their key. -/
theorem dig_inj (hm : IsMin m) {x y : XT A} (hx : DomSem x.1 x.2) (hy : DomSem y.1 y.2)
    (hs : (pidDig x).isSome) (h : pidDig x = pidDig y) (hk : dkey x = dkey y) : x = y := by
  rw [← canon_eq hm hx, ← canon_eq hm hy]
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  cases t <;> cases t' <;> simp_all [pidDig, canon, dkey]

/-- On nice inputs, positions are determined by their string and their key. -/
theorem pos_inj (hnice : IsNice A) (hm : IsMin m) {x y : XT A} (hx : DomSem x.1 x.2)
    (hy : DomSem y.1 y.2) (hs : (posStr x).isSome) (h : posStr x = posStr y)
    (hk : pkey x = pkey y) : x = y := by
  rw [← canon_eq hm hx, ← canon_eq hm hy]
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  cases t <;> cases t' <;> simp_all [posStr, canon, pkey]
  case cll.cll p p' =>
    obtain ⟨hcl, hlit, -⟩ := hx
    obtain ⟨-, hlit', -⟩ := hy
    rw [← h, ← hk] at hlit'
    by_contra hne
    cases p <;> cases p' <;> simp only [LitIn, Bool.false_eq_true, if_false, if_true] at hlit hlit' <;>
      first | exact hne rfl | exact hnice.1 _ hcl _ ⟨hlit, hlit'⟩ | exact hnice.1 _ hcl _ ⟨hlit', hlit⟩

/-- Every valid position has its string. -/
theorem exists_owner (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (hs : (posStr x).isSome) :
    ∃ y : XT A, DomSem y.1 y.2 ∧ strOf y = posStr x := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr] at hs
  · exact ⟨(.s0, ![m, m, m, m]), by simp [DomSem, hm], rfl⟩
  · exact ⟨(.cl, ![w 0, m, m, m]), by simp_all [DomSem], rfl⟩
  · exact ⟨(.cl, ![w 0, m, m, m]), by simp_all [DomSem], rfl⟩
  · exact ⟨(.z, ![w 0, m, m, m]), by simp_all [DomSem], rfl⟩

/-- Every valid digit has its position. -/
theorem exists_pos (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (hs : (pidDig x).isSome) :
    ∃ y : XT A, DomSem y.1 y.2 ∧ pidPos y = pidDig x := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [pidDig] at hs
  case s0d p q => exact ⟨(.s0p p, ![w 0, m, m, m]), by simp [DomSem, hm], rfl⟩
  case clld p q => exact ⟨(.cll p, ![w 0, w 1, m, m]), by simp_all [DomSem], rfl⟩
  case clrd p q => exact ⟨(.clr p, ![w 0, w 1, w 2, m]), by simp_all [DomSem], rfl⟩
  case zd p q => exact ⟨(.zp p, ![w 0, w 1, m, m]), by simp_all [DomSem], rfl⟩

theorem inst_eq (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (h : x.1 = .inst) :
    x = (.inst, ![m, m, m, m]) := by
  rw [← canon_eq hm hx]
  obtain ⟨t, w⟩ := x
  simp only at h
  subst h
  rfl

theorem inst_valid_iff (w : Fin 4 → A) : DomSem .inst w → IsNice A := fun h => h.2.2.2.2

end Facts

end AMProof
