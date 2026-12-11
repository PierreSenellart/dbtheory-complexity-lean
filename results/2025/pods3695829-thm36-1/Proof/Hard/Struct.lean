import Proof.Hard.Interp

/-!
# The reduction from Exact Cover: the interpreted structure
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Problem

variable (c : Case) {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

/-- The interpreted structure. -/
abbrev BB (c : Case) (A : Type) [Language.setSystem.Structure A] [LinearOrder A] : Type :=
  (ecInterp c).Map A

section Realize

variable {α : Type} {v : α → A}

@[simp] theorem realize_elemF (x : α) : (elemF x).Realize v ↔ SSElem (v x) := by
  rw [elemF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_famF (x : α) : (famF x).Realize v ↔ SSFam (v x) := by
  rw [famF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_memF (x s : α) : (memF x s).Realize v ↔ SSMem (v x) (v s) := by
  rw [memF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_eqF' (x y : α) : (eqF x y).Realize v ↔ v x = v y := by simp [eqF]
@[simp] theorem realize_botF (z : α) : (botF z).Realize v ↔ v z = Proof.Red.bot A := by
  simp only [botF, Formula.realize_iAlls, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · intro h; exact le_antisymm (h fun _ => Proof.Red.bot A) (Proof.Red.bot_le _)
  · intro h i; rw [h]; exact Proof.Red.bot_le _

end Realize

/-! ### Points -/

variable {c}

theorem pt_ext {x y : BB c A} (h1 : x.1 = y.1) (h2 : x.2 0 = y.2 0) (h3 : x.2 1 = y.2 1) :
    x = y := by
  refine Prod.ext h1 (funext fun i => ?_)
  fin_cases i
  · exact h2
  · exact h3

variable (c) in
/-- The point of a constant. -/
noncomputable def cPt (a : A) : BB c A := (.cst, ![a, Proof.Red.bot A])

variable (c A) in
/-- The bit position. -/
noncomputable def posPt : BB c A := (.pos, ![Proof.Red.bot A, Proof.Red.bot A])

theorem cPt_inj : Function.Injective (cPt c (A := A)) := by
  intro a b h
  have := congrFun (congrArg Prod.snd h) 0
  simpa [cPt] using this

/-! ### The relations -/

theorem cst_iff (x : BB c A) : Spec.Cst (param0 c) x ↔
    x.1 = .cst ∨ (x.1 = .pos ∧ ¬(x.2 0 = Proof.Red.bot A ∧ x.2 1 = Proof.Red.bot A)) := by
  obtain ⟨t, y⟩ := x
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ↔ _
  cases t <;> simp [ecInterp]

theorem entry_iff (x : BB c A) : Spec.Entry (param0 c) x ↔ x.1.isEntry = true := by
  obtain ⟨t, y⟩ := x
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ↔ _
  cases t <;> simp [ecInterp, HT.isEntry]

theorem posn_iff (x : BB c A) : Spec.Posn (param0 c) x ↔ x = posPt c A := by
  obtain ⟨t, y⟩ := x
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ↔ _
  constructor
  · intro h
    cases t <;> simp [ecInterp] at h
    exact pt_ext rfl h.1 h.2
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrFun (congrArg Prod.snd h) 0
    have h3 := congrFun (congrArg Prod.snd h) 1
    simp only [posPt] at h1 h2 h3
    subst h1
    simp [ecInterp, h2, h3]

theorem foreign_iff (x : BB c A) : ¬ Spec.Foreign (param0 c) x := by
  obtain ⟨t, y⟩ := x
  show ¬ (FOInterpretation.relFormula (ecInterp c) _ _).Realize _
  simp [ecInterp]

theorem le_iff (x y : BB c A) : Spec.Le (param0 c) x y ↔ x = posPt c A ∧ y = posPt c A := by
  rw [← posn_iff, ← posn_iff]
  obtain ⟨t, a⟩ := x
  obtain ⟨t', b⟩ := y
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ↔
    (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ∧
      (FOInterpretation.relFormula (ecInterp c) _ _).Realize _
  cases t <;> cases t' <;> simp [ecInterp, and_assoc]

theorem bit_iff (x y : BB c A) : Spec.Bit (param0 c) x y ↔ x.1.isEntry = true ∧ y = posPt c A := by
  rw [← posn_iff]
  obtain ⟨t, a⟩ := x
  obtain ⟨t', b⟩ := y
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _ ↔ _ ∧
      (FOInterpretation.relFormula (ecInterp c) _ _).Realize _
  cases t <;> cases t' <;> simp [ecInterp, HT.isEntry]

/-! ### The predicates of the database -/

omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_iff {P : Pred} : Spec.IsEdb (param0 c) P ↔ edb query0.prog P := Iff.rfl

omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_cases {P : Pred} (h : Spec.IsEdb (param0 c) P) :
    P = pIn ∨ P = pOut ∨ P = pMem ∨ P = pElem ∨ P = pEnd := by
  rw [isEdb_iff] at h
  obtain ⟨hs, hi⟩ := h
  simp only [sch, idb, query0, rules, r0, r1, r2, r3, r4, r5, r6, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, exists_eq_or_imp, exists_eq_left, not_or] at hs hi
  obtain ⟨hG, hT, hK⟩ := hi
  aesop

variable (c) in
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_pIn : Spec.IsEdb (param0 c) pIn := isEdb_iff.mpr (by decide)
variable (c) in
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_pOut : Spec.IsEdb (param0 c) pOut := isEdb_iff.mpr (by decide)
variable (c) in
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_pMem : Spec.IsEdb (param0 c) pMem := isEdb_iff.mpr (by decide)
variable (c) in
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_pElem : Spec.IsEdb (param0 c) pElem := isEdb_iff.mpr (by decide)
variable (c) in
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem isEdb_pEnd : Spec.IsEdb (param0 c) pEnd := isEdb_iff.mpr (by decide)

omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem dbForm_pIn : dbForm pIn = dbIn := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem dbForm_pOut : dbForm pOut = dbIn := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem dbForm_pMem : dbForm pMem = dbMem := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem dbForm_pElem : dbForm pElem = dbElem := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem dbForm_pEnd : dbForm pEnd = fun _ => ⊤ := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem bagForm_pIn : bagForm pIn = bagIn .inE := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem bagForm_pOut : bagForm pOut = bagIn .outE := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem bagForm_pMem : bagForm pMem = bagMem := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem bagForm_pElem : bagForm pElem = bagElem := rfl
omit [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem bagForm_pEnd : bagForm pEnd = bagEnd := rfl

theorem relMap_db {P : Pred} (h : Spec.IsEdb (param0 c) P) (x : Fin P.arity → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db P h) x ↔
      (dbForm P (fun i => (x i).1)).Realize (M := A) (fun p => (x p.1).2 p.2) := Iff.rfl

theorem relMap_bag {P : Pred} (h : Spec.IsEdb (param0 c) P) (x : Fin (P.arity + 1) → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag P h) x ↔
      (bagForm P (fun i => (x i).1)).Realize (M := A) (fun p => (x p.1).2 p.2) := Iff.rfl

theorem pt_eq_iff {x : BB c A} {t : HT} {a b : A} :
    x = (t, ![a, b]) ↔ x.1 = t ∧ x.2 0 = a ∧ x.2 1 = b := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3⟩; exact pt_ext h1 (by simpa using h2) (by simpa using h3)

theorem db_pIn (h : Spec.IsEdb (param0 c) pIn) (x : Fin 1 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db pIn h) x ↔ ∃ s, SSFam s ∧ x 0 = cPt c s := by
  refine (relMap_db (P := pIn) h x).trans ?_
  rw [dbForm_pIn]
  simp only [dbIn, cPt, pt_eq_iff]
  split_ifs with ht
  · simp [ht]
  · simp [ht]

theorem db_pOut (h : Spec.IsEdb (param0 c) pOut) (x : Fin 1 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db pOut h) x ↔ ∃ s, SSFam s ∧ x 0 = cPt c s := by
  refine (relMap_db (P := pOut) h x).trans ?_
  rw [dbForm_pOut]
  simp only [dbIn, cPt, pt_eq_iff]
  split_ifs with ht
  · simp [ht]
  · simp [ht]

theorem db_pMem (h : Spec.IsEdb (param0 c) pMem) (x : Fin 2 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db pMem h) x ↔
      ∃ s y, SSFam s ∧ SSElem y ∧ SSMem y s ∧ x 0 = cPt c s ∧ x 1 = cPt c y := by
  refine (relMap_db (P := pMem) h x).trans ?_
  rw [dbForm_pMem]
  simp only [dbMem, cPt, pt_eq_iff]
  split_ifs with ht
  · simp only [Formula.realize_inf, realize_famF, realize_botF, realize_elemF, realize_memF]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨_, _, h1, h3, h5, ⟨ht.1, rfl, h2⟩, ⟨ht.2, rfl, h4⟩⟩
    · rintro ⟨s, y, hs, hy, hm, ⟨-, rfl, h2⟩, ⟨-, rfl, h4⟩⟩
      exact ⟨hs, h2, hy, h4, hm⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, not_and]
    intro s y _ _ _ h1 h2
    exact fun _ _ => ht ⟨h1.1, h2⟩

theorem db_pElem (h : Spec.IsEdb (param0 c) pElem) (x : Fin 1 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db pElem h) x ↔ ∃ y, SSElem y ∧ x 0 = cPt c y := by
  refine (relMap_db (P := pElem) h x).trans ?_
  rw [dbForm_pElem]
  simp only [dbElem, cPt, pt_eq_iff]
  split_ifs with ht
  · simp [ht]
  · simp [ht]

theorem db_pEnd (h : Spec.IsEdb (param0 c) pEnd) (x : Fin 0 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db pEnd h) x := by
  refine (relMap_db (P := pEnd) h x).mpr ?_
  rw [dbForm_pEnd]
  simp

theorem bag_pIn (h : Spec.IsEdb (param0 c) pIn) (x : Fin 2 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag pIn h) x ↔
      ∃ s, SSFam s ∧ x 0 = (.inE, ![s, Proof.Red.bot A]) ∧ x 1 = cPt c s := by
  refine (relMap_bag (P := pIn) h x).trans ?_
  rw [bagForm_pIn]
  simp only [bagIn, cPt, pt_eq_iff]
  split_ifs with ht
  · simp only [Formula.realize_inf, realize_famF, realize_botF, realize_eqF']
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨_, h4, ⟨ht.1, rfl, h2⟩, ⟨ht.2, h1.symm, h3⟩⟩
    · rintro ⟨s, hs, ⟨-, rfl, h2⟩, ⟨-, h3, h4⟩⟩
      exact ⟨h3.symm, h2, h4, hs⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, not_and]
    intro s _ h1 h2
    intros
    exact absurd ⟨h1.1, h2⟩ ht

theorem bag_pOut (h : Spec.IsEdb (param0 c) pOut) (x : Fin 2 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag pOut h) x ↔
      ∃ s, SSFam s ∧ x 0 = (.outE, ![s, Proof.Red.bot A]) ∧ x 1 = cPt c s := by
  refine (relMap_bag (P := pOut) h x).trans ?_
  rw [bagForm_pOut]
  simp only [bagIn, cPt, pt_eq_iff]
  split_ifs with ht
  · simp only [Formula.realize_inf, realize_famF, realize_botF, realize_eqF']
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨_, h4, ⟨ht.1, rfl, h2⟩, ⟨ht.2, h1.symm, h3⟩⟩
    · rintro ⟨s, hs, ⟨-, rfl, h2⟩, ⟨-, h3, h4⟩⟩
      exact ⟨h3.symm, h2, h4, hs⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, not_and]
    intro s _ h1 h2
    intros
    exact absurd ⟨h1.1, h2⟩ ht

theorem bag_pMem (h : Spec.IsEdb (param0 c) pMem) (x : Fin 3 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag pMem h) x ↔
      ∃ s y, SSFam s ∧ SSElem y ∧ SSMem y s ∧ x 0 = (.memE, ![s, y]) ∧ x 1 = cPt c s ∧
        x 2 = cPt c y := by
  refine (relMap_bag (P := pMem) h x).trans ?_
  rw [bagForm_pMem]
  simp only [bagMem, cPt, pt_eq_iff]
  split_ifs with ht
  · simp only [Formula.realize_inf, realize_famF, realize_botF, realize_eqF', realize_elemF,
      realize_memF]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨_, _, h5, h6, h7, ⟨ht.1, rfl, rfl⟩, ⟨ht.2.1, h1.symm, h3⟩, ⟨ht.2.2, h2.symm, h4⟩⟩
    · rintro ⟨s, y, hs, hy, hm, ⟨-, rfl, rfl⟩, ⟨-, h3, h4⟩, ⟨-, h5, h6⟩⟩
      exact ⟨h3.symm, h5.symm, h4, h6, hs, hy, hm⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, not_and]
    intro s y _ _ _ h1 h2 h3
    intros
    exact absurd ⟨h1.1, h2.1, h3⟩ ht

theorem bag_pElem (h : Spec.IsEdb (param0 c) pElem) (x : Fin 2 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag pElem h) x ↔
      ∃ y, SSElem y ∧ x 0 = (.elemE, ![y, Proof.Red.bot A]) ∧ x 1 = cPt c y := by
  refine (relMap_bag (P := pElem) h x).trans ?_
  rw [bagForm_pElem]
  simp only [bagElem, cPt, pt_eq_iff]
  split_ifs with ht
  · simp only [Formula.realize_inf, realize_elemF, realize_botF, realize_eqF']
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨_, h4, ⟨ht.1, rfl, h2⟩, ⟨ht.2, h1.symm, h3⟩⟩
    · rintro ⟨s, hs, ⟨-, rfl, h2⟩, ⟨-, h3, h4⟩⟩
      exact ⟨h3.symm, h2, h4, hs⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, not_and]
    intro s _ h1 h2
    intros
    exact absurd ⟨h1.1, h2⟩ ht

theorem bag_pEnd (h : Spec.IsEdb (param0 c) pEnd) (x : Fin 1 → BB c A) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag pEnd h) x ↔
      x 0 = (.endE, ![Proof.Red.bot A, Proof.Red.bot A]) := by
  refine (relMap_bag (P := pEnd) h x).trans ?_
  rw [bagForm_pEnd]
  simp only [bagEnd, pt_eq_iff]
  split_ifs with ht
  · simp [ht]
  · simp [ht]

end Proof.Hard
