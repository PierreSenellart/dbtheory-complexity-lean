import Proof.HTag
import Proof.Sem
import DescriptiveComplexity.Problems.Qsat

/-!
# Hardness: the constructed structure, at the Lean level

The universe is the set of tagged triples `(t, c)` satisfying `DomL t c`; the relations are
read off the tags through the links `lk`, together with a few special cases (the symbols of
the relation atoms `A1`, `N0`, `N1`, the variables held by the positions of `N0`, `N1`), and
the order is lexicographic.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR

/-- The inverse of `Tag.ctorIdx`. -/
def tagOfIdx (n : ℕ) : Tag := allTags.getD n tX

theorem tagOfIdx_ctorIdx (t : Tag) : tagOfIdx t.ctorIdx = t := by
  cases t <;> rfl

theorem ctorIdx_inj {t t' : Tag} (h : t.ctorIdx = t'.ctorIdx) : t = t' := by
  rw [← tagOfIdx_ctorIdx t, h, tagOfIdx_ctorIdx]

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

variable (A) in
/-- The least element. -/
noncomputable def mn : A := Finset.univ.min' Finset.univ_nonempty

theorem mn_le (a : A) : mn A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

theorem eq_mn_iff {a : A} : a = mn A ↔ ∀ b, a ≤ b :=
  ⟨fun h b => h ▸ mn_le b, fun h => le_antisymm (h _) (mn_le a)⟩

/-! ### The input -/

def IsCl (c : A) : Prop := RelMap qsIsClause ![c]
def PosIn (c x : A) : Prop := RelMap qsPosIn ![c, x]
def NegIn (c x : A) : Prop := RelMap qsNegIn ![c, x]

/-- `x` is the first variable of the prefix. -/
def FirstVar (x : A) : Prop := IsQVar x ∧ ∀ z, IsQVar z → ¬ QPrec z x
/-- `x` is the last variable of the prefix. -/
def LastVar (x : A) : Prop := IsQVar x ∧ ∀ z, IsQVar z → ¬ QPrec x z
/-- `x'` follows `x` in the prefix. -/
def NextVar (x x' : A) : Prop :=
  IsQVar x' ∧ QPrec x x' ∧ ∀ z, IsQVar z → QPrec x z → ¬ QPrec z x'
/-- There is no variable. -/
def NoVar (A : Type) [Language.qsat.Structure A] : Prop := ∀ z : A, ¬ IsQVar z

/-! ### Elements -/

/-- The unused coordinates are the least element. -/
def Pad (t : Tag) (c : Fin 3 → A) : Prop := ∀ j : Fin 3, arT t ≤ j → c j = mn A

/-- The condition on the coordinates of a tag. -/
def vcond : Tag → (Fin 3 → A) → Prop
  | tX, c => IsQVar (c 0)
  | tS, c => IsQVar (c 0)
  | tK, c => IsCl (c 0)
  | tBX, c => IsQVar (c 0)
  | tBK, c => IsCl (c 0)
  | tDS, c => IsQVar (c 0)
  | tDK, c => IsCl (c 0)
  | tUM, c => IsQVar (c 0)
  | tUS, c => IsQVar (c 0) ∧ IsQVar (c 1)
  | tUK, c => IsCl (c 0) ∧ IsQVar (c 1)
  | tRS, c => IsQVar (c 0)
  | tRL, c => IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)
  | tRN, c => IsCl (c 0) ∧ IsQVar (c 1) ∧ NegIn (c 0) (c 1)
  | tE0, c => IsQVar (c 0) ∧ IsQAll (c 0)
  | tE1, c => IsQVar (c 0) ∧ IsQAll (c 0)
  | tXX, c => IsQVar (c 0)
  | tXM, c => IsQVar (c 0)
  | tLp, c => IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)
  | tLn, c => IsCl (c 0) ∧ IsQVar (c 1) ∧ NegIn (c 0) (c 1)
  | tXL, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | tXN, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ NegIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | tN0, c => IsQVar (c 0)
  | tN1, c => IsQVar (c 0) ∧ IsQAll (c 0)
  | tKA, c => IsCl (c 0)
  | tPA1, c => IsQVar (c 0)
  | tPN0, c => IsQVar (c 0) ∧ IsQVar (c 1)
  | tPN1, c => (IsQVar (c 0) ∧ IsQAll (c 0)) ∧ IsQVar (c 1)
  | tPE1, c => IsQVar (c 0) ∧ IsQAll (c 0)
  | tPXX, c => IsQVar (c 0)
  | tPKA, c => IsCl (c 0) ∧ IsQVar (c 1)
  | tPXM, c => IsQVar (c 0)
  | tPLp, c => IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)
  | tPXL, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | tPXN, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ NegIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | tHS, c => IsQVar (c 0) ∧ IsQVar (c 1)
  | tHM, c => IsQVar (c 0)
  | tHL, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ PosIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | tHN, c => (IsCl (c 0) ∧ IsQVar (c 1) ∧ NegIn (c 0) (c 1)) ∧ IsQVar (c 2)
  | _, _ => True

/-- The elements of the constructed structure. -/
def DomL (t : Tag) (c : Fin 3 → A) : Prop :=
  (t = tU ∨ QsatWf A) ∧ vcond t c ∧ Pad t c

/-- A selected coordinate. -/
def SelOK : Option (Fin 3) → (Fin 3 → A) → A → Prop
  | some i, c, a => a = c i
  | none, _, a => a = mn A

/-- The coordinates selected by `s`. -/
noncomputable def selC (s : SelT) (c : Fin 3 → A) : Fin 3 → A := fun j =>
  match s j with
  | some i => c i
  | none => mn A

theorem selOK_iff (s : SelT) (c c' : Fin 3 → A) : (∀ j, SelOK (s j) c (c' j)) ↔ c' = selC s c := by
  constructor
  · intro h; funext j
    have := h j
    unfold selC
    revert this
    cases s j <;> simp [SelOK]
  · rintro rfl j
    unfold selC
    cases s j <;> simp [SelOK]

/-- A link. -/
def LinkL (R : LinkR) (x y : Tag × (Fin 3 → A)) : Prop :=
  ∃ s, lk R x.1 = some (y.1, s) ∧ y.2 = selC s x.2

/-- The symbol of a relation atom. -/
def AtomSymL (x y : Tag × (Fin 3 → A)) : Prop :=
  LinkL atomSym x y ∨
  (x.1 = tA1 ∧ ((y.1 = tS ∧ FirstVar (y.2 0) ∧ Pad tS y.2) ∨
    (y.1 = tM ∧ NoVar A ∧ Pad tM y.2))) ∨
  ((x.1 = tN0 ∨ x.1 = tN1) ∧ ((y.1 = tS ∧ NextVar (x.2 0) (y.2 0) ∧ Pad tS y.2) ∨
    (y.1 = tM ∧ LastVar (x.2 0) ∧ Pad tM y.2)))

/-- The variable of a position. -/
def PosVarL (x y : Tag × (Fin 3 → A)) : Prop :=
  LinkL posVar x y ∨
  ((x.1 = tPN0 ∧ ((x.2 0 = x.2 1 ∧ y.1 = tY0 ∧ Pad tY0 y.2) ∨
    (x.2 0 ≠ x.2 1 ∧ y.1 = tX ∧ y.2 0 = x.2 1 ∧ Pad tX y.2))) ∨
   (x.1 = tPN1 ∧ ((x.2 0 = x.2 1 ∧ y.1 = tY1 ∧ Pad tY1 y.2) ∨
    (x.2 0 ≠ x.2 1 ∧ y.1 = tX ∧ y.2 0 = x.2 1 ∧ Pad tX y.2))))

/-- The order: lexicographic on the tag and the coordinates. -/
def LtL (x y : Tag × (Fin 3 → A)) : Prop :=
  x.1.ctorIdx < y.1.ctorIdx ∨ (x.1 = y.1 ∧ (x.2 0 < y.2 0 ∨ (x.2 0 = y.2 0 ∧
    (x.2 1 < y.2 1 ∨ (x.2 1 = y.2 1 ∧ x.2 2 < y.2 2)))))

/-- The relations, on tagged triples. -/
def relL : ∀ {k : ℕ}, fcProgramRel k → (Fin k → Tag × (Fin 3 → A)) → Prop
  | _, .lt, xs => LtL (xs 0) (xs 1)
  | _, .var, xs => sortT (xs 0).1 = 0
  | _, .sym, xs => sortT (xs 0).1 = 1
  | _, .bitPos, xs => sortT (xs 0).1 = 2
  | _, .decl, xs => sortT (xs 0).1 = 3
  | _, .unit, xs => sortT (xs 0).1 = 4
  | _, .rule, xs => sortT (xs 0).1 = 5
  | _, .eqAtom, xs => sortT (xs 0).1 = 6
  | _, .relAtom, xs => sortT (xs 0).1 = 7
  | _, .pos, xs => sortT (xs 0).1 = 8
  | _, .univ, xs => (xs 0).1 = tU
  | _, .ans, xs => (xs 0).1 = tAns
  | _, .bit, xs => LinkL bit (xs 0) (xs 1)
  | _, .declSym, xs => LinkL declSym (xs 0) (xs 1)
  | _, .unitOf, xs => LinkL unitOf (xs 0) (xs 1)
  | _, .headSym, xs => LinkL headSym (xs 0) (xs 1)
  | _, .inBody, xs => LinkL inBody (xs 0) (xs 1)
  | _, .eqLhs, xs => LinkL eqLhs (xs 0) (xs 1)
  | _, .atomSym, xs => AtomSymL (xs 0) (xs 1)
  | _, .posOf, xs => LinkL posOf (xs 0) (xs 1)
  | _, .posVar, xs => PosVarL (xs 0) (xs 1)

variable (A) in
/-- The constructed structure. -/
def Out : Type := {x : Tag × (Fin 3 → A) // DomL x.1 x.2}

instance : Finite (Out A) := by unfold Out; infer_instance

noncomputable instance : Fintype (Out A) := Fintype.ofFinite _

instance outStr : Language.fcProgram.Structure (Out A) where
  funMap f := isEmptyElim f
  RelMap R xs := relL R fun i => (xs i).1

end FCProof
