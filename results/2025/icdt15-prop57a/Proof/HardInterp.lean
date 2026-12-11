import Proof.HardMain
import DescriptiveComplexity.Padding

/-!
# The first-order interpretation of the gadget

An ordered, two-dimensional, tagged interpretation of `Language.editDist` in
`Language.satPair`. Its elements are tagged pairs `(t, w)`; the meaningful ones are

* the two positions `(pos i, (m, m))`, `m` the minimum of the order;
* the variables `(var k, (a, a))`, the relation symbols `(sym k, (a, a))`;
* the atoms `(atom k, (a, b))` (atoms of `q₁`/`q₂` only when `Valid`).

Everything else is junk: it is in no relation.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDHard

/-- The tags of the interpretation. -/
inductive Tg | pos (i : Bool) | var (k : VK) | sym (k : SK) | atom (k : AK)
  deriving DecidableEq, Fintype

instance : Nonempty Tg := ⟨.pos false⟩

/-- The ordered source vocabulary. -/
abbrev OL : Language := Language.satPair.sum Language.order

/-- The clause symbol of a side, over the ordered expansion. -/
abbrev oCl (σ : Bool) : OL.Relations 1 := Sum.inl (clR σ)
/-- The positive occurrence symbol of a side, over the ordered expansion. -/
abbrev oPos (σ : Bool) : OL.Relations 2 := Sum.inl (posR σ)
/-- The negative occurrence symbol of a side, over the ordered expansion. -/
abbrev oNeg (σ : Bool) : OL.Relations 2 := Sum.inl (negR σ)

section Builders

variable {α : Type}

/-- Equality of two variables. -/
def eqF (x y : α) : OL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` is a minimum. -/
noncomputable def mnF (x : α) : OL.Formula α := botF x

/-- The literal `(y, s)` is in clause `c` of side `σ`. -/
def litF (σ s : Bool) (c y : α) : OL.Formula α :=
  (Relations.formula₁ (oCl σ) (Term.var c)).imp
    (if s then Relations.formula₂ (oPos σ) (Term.var c) (Term.var y)
      else Relations.formula₂ (oNeg σ) (Term.var c) (Term.var y))

/-- Validity of the atom of kind `k` at coordinates `(a, b)`. -/
def validF (k : AK) (a b : α) : OL.Formula α :=
  match k with
  | .selQ _ => eqF b a
  | .kQ _ => ⊤
  | .selD σ s => litF σ s a b
  | .kD _ s b' => if s = b' then ⊤ else ∼(eqF b a)
  | .md _ _ => eqF b a
  | .nu => eqF b a
  | .nv => eqF b a

end Builders

/-- `pos`. -/
noncomputable def posF (t : Tg) : OL.Formula (Fin 1 × Fin 2) :=
  match t with
  | .pos _ => mnF (0, 0) ⊓ mnF (0, 1)
  | _ => ⊥

/-- `lt`. -/
noncomputable def ltF (t t' : Tg) : OL.Formula (Fin 2 × Fin 2) :=
  match t, t' with
  | .pos false, .pos true => (mnF (0, 0) ⊓ mnF (0, 1)) ⊓ (mnF (1, 0) ⊓ mnF (1, 1))
  | _, _ => ⊥

/-- `atom1`/`atom2`/`bnd`: atoms of the given kinds that are valid. -/
def atomF (P : AK → Prop) [DecidablePred P] (t : Tg) : OL.Formula (Fin 1 × Fin 2) :=
  match t with
  | .atom k => if P k then validF k (0, 0) (0, 1) else ⊥
  | _ => ⊥

/-- `sym`. -/
def symF (ta ts : Tg) : OL.Formula (Fin 2 × Fin 2) :=
  match ta, ts with
  | .atom k, .sym k' =>
    if k' = symK k then eqF (1, 0) (0, symJ k) ⊓ eqF (1, 1) (0, symJ k) else ⊥
  | _, _ => ⊥

/-- `arg`. -/
noncomputable def argF (ta tp ty : Tg) : OL.Formula (Fin 3 × Fin 2) :=
  match ta, tp, ty with
  | .atom k, .pos i, .var k' =>
    match (argSpec k)[i.toNat]? with
    | some (k'', j) =>
      if k'' = k' then (mnF (1, 0) ⊓ mnF (1, 1)) ⊓ (eqF (2, 0) (0, j) ⊓ eqF (2, 1) (0, j))
      else ⊥
    | none => ⊥
  | _, _, _ => ⊥

/-- The interpretation. -/
noncomputable def interp : FOInterpretation OL Language.editDist Tg 2 where
  relFormula {n} R tags :=
    match n, R with
    | _, .pos => posF (tags 0)
    | _, .lt => ltF (tags 0) (tags 1)
    | _, .ans1 => ⊥
    | _, .ans2 => ⊥
    | _, .atom1 => atomF InQ1 (tags 0)
    | _, .atom2 => atomF InQ2 (tags 0)
    | _, .sym => symF (tags 0) (tags 1)
    | _, .arg => argF (tags 0) (tags 1) (tags 2)
    | _, .bnd => atomF IsDelta (tags 0)

section Semantics

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The minimum of the order. -/
noncomputable def mn (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem isBot_iff {x : A} : IsBot x ↔ x = mn A := by
  constructor
  · intro h
    exact le_antisymm (h _) (Finset.min'_le _ _ (Finset.mem_univ x))
  · rintro rfl b
    exact Finset.min'_le _ _ (Finset.mem_univ b)

/-- The universe of the target structure. -/
abbrev M (A : Type) := Tg × (Fin 2 → A)

/-- The target structure, on the plain product. -/
noncomputable instance instM : Language.editDist.Structure (M A) := interp.mapStructure A

/-- The position elements. -/
noncomputable def posE (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] (i : Bool) :
    Tg × (Fin 2 → A) := (.pos i, ![mn A, mn A])

/-- The variable elements. -/
def varE (w : GV A) : Tg × (Fin 2 → A) := (.var w.1, ![w.2, w.2])

/-- The symbol elements. -/
def symE (g : GS A) : Tg × (Fin 2 → A) := (.sym g.1, ![g.2, g.2])

/-- The atom elements. -/
def atomE (F : AF A) : Tg × (Fin 2 → A) := (.atom F.1, ![F.2.1, F.2.2])

theorem fin2_eq {w : Fin 2 → A} {a b : A} : w = ![a, b] ↔ w 0 = a ∧ w 1 = b := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j <;> simp [h0, h1]

theorem varE_injective : Function.Injective (varE (A := A)) := by
  rintro ⟨k, a⟩ ⟨k', a'⟩ h
  simp only [varE, Prod.mk.injEq, Tg.var.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have := congrFun h 0
  simp at this
  rw [this]

theorem symE_injective : Function.Injective (symE (A := A)) := by
  rintro ⟨k, a⟩ ⟨k', a'⟩ h
  simp only [symE, Prod.mk.injEq, Tg.sym.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have := congrFun h 0
  simp at this
  rw [this]

theorem atomE_injective : Function.Injective (atomE (A := A)) := by
  rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
  simp only [atomE, Prod.mk.injEq, Tg.atom.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  rw [h0, h1]

theorem realize_eqF {α : Type} {x y : α} {v : α → A} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_mnF {α : Type} {x : α} {v : α → A} : (mnF x).Realize v ↔ v x = mn A := by
  rw [mnF, realize_botF, isBot_iff]

theorem realize_litF {α : Type} {σ s : Bool} {c y : α} {v : α → A} :
    (litF σ s c y).Realize v ↔ Lit σ s (v c) (v y) := by
  cases s <;> simp [litF, Lit, DescriptiveComplexity.relMap_sumInl]

theorem realize_validF {α : Type} {k : AK} {a b : α} {v : α → A} :
    (validF k a b).Realize v ↔ Valid (k, v a, v b) := by
  cases k with
  | selQ σ => simp [validF, Valid, realize_eqF]
  | kQ σ => simp [validF, Valid]
  | selD σ s => simp [validF, Valid, realize_litF]
  | kD σ s b' =>
    by_cases h : s = b'
    · simp [validF, Valid, h]
    · simp [validF, Valid, h, realize_eqF]
  | md σ s => simp [validF, Valid, realize_eqF]
  | nu => simp [validF, Valid, realize_eqF]
  | nv => simp [validF, Valid, realize_eqF]

theorem relMap_pos (z : M A) : RelMap edPos ![z] ↔ ∃ i, z = posE A i := by
  obtain ⟨t, w⟩ := z
  change (posF t).Realize _ ↔ _
  cases t <;> simp [posF, posE, realize_mnF, fin2_eq, Prod.mk.injEq]

theorem relMap_lt (z z' : M A) :
    RelMap edLt ![z, z'] ↔ z = posE A false ∧ z' = posE A true := by
  obtain ⟨t, w⟩ := z
  obtain ⟨t', w'⟩ := z'
  change (ltF t t').Realize _ ↔ _
  cases t <;> cases t' <;> simp [ltF, posE, realize_mnF, fin2_eq, Prod.mk.injEq]
  rename_i i i'
  cases i <;> cases i' <;> simp [ltF, realize_mnF, and_assoc]

theorem relMap_ans1 (z z' : M A) : ¬RelMap edAns1 ![z, z'] := fun h => h

theorem relMap_ans2 (z z' : M A) : ¬RelMap edAns2 ![z, z'] := fun h => h

theorem relMap_atomF {P : AK → Prop} [DecidablePred P] (z : M A) :
    (atomF P z.1).Realize (fun p => (![z] p.1).2 p.2) ↔
      ∃ F, z = atomE F ∧ Valid F ∧ P F.1 := by
  obtain ⟨t, w⟩ := z
  cases t with
  | atom k =>
    by_cases hk : P k
    · simp only [atomF, hk, ite_true, realize_validF, atomE]
      constructor
      · intro h
        refine ⟨(k, w 0, w 1), ?_, h, hk⟩
        simp [fin2_eq]
      · rintro ⟨⟨k', a, b⟩, he, hv, -⟩
        simp only [Prod.mk.injEq, Tg.atom.injEq, fin2_eq] at he
        obtain ⟨rfl, h0, h1⟩ := he
        simpa [h0, h1] using hv
    · simp only [atomF, hk, ite_false, Formula.realize_bot, false_iff, not_exists, not_and]
      rintro ⟨k', a, b⟩ he _ hP
      simp only [atomE, Prod.mk.injEq, Tg.atom.injEq] at he
      exact hk (he.1 ▸ hP)
  | _ => simp [atomF, atomE]

theorem relMap_atom1 (z : M A) : RelMap edAtom1 ![z] ↔ ∃ F, z = atomE F ∧ Valid F ∧ InQ1 F.1 := by
  exact relMap_atomF z

theorem relMap_atom2 (z : M A) : RelMap edAtom2 ![z] ↔ ∃ F, z = atomE F ∧ Valid F ∧ InQ2 F.1 := by
  exact relMap_atomF z

theorem relMap_bnd (z : M A) : RelMap edBnd ![z] ↔ ∃ F, z = atomE F ∧ Valid F ∧ IsDelta F.1 := by
  exact relMap_atomF z

theorem relMap_sym (z s : M A) : RelMap edSym ![z, s] ↔ ∃ F, z = atomE F ∧ s = symE (symOf F) := by
  obtain ⟨t, w⟩ := z
  obtain ⟨t', w'⟩ := s
  change (symF t t').Realize (fun p => (![(t, w), (t', w')] p.1).2 p.2) ↔ _
  have hw : w = ![w 0, w 1] := fin2_eq.mpr ⟨rfl, rfl⟩
  constructor
  · intro h
    cases t with
    | atom k =>
      cases t' with
      | sym k' =>
        simp only [symF] at h
        split_ifs at h with hk
        · subst hk
          simp only [Formula.realize_inf, realize_eqF] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
          refine ⟨(k, w 0, w 1), by simp [atomE, ← hw], ?_⟩
          simp only [symE, symOf, Prod.mk.injEq, true_and]
          rw [fin2_eq, ← hw]
          exact ⟨h.1, h.2⟩
        · simp at h
      | _ => simp [symF] at h
    | _ => simp [symF] at h
  · rintro ⟨⟨k, a, b⟩, he, hs⟩
    simp only [atomE, Prod.mk.injEq, Tg.atom.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [symE, symOf, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [symF, ite_true, Formula.realize_inf, realize_eqF]
    simp

theorem argsOf_getElem? (F : AF A) (n : ℕ) :
    (argsOf F)[n]? = ((argSpec F.1)[n]?).map fun p => (p.1, ![F.2.1, F.2.2] p.2) := by
  simp [argsOf]

theorem relMap_arg (z p y : M A) :
    RelMap edArg ![z, p, y] ↔ ∃ F i w, z = atomE F ∧ p = posE A i ∧
      (argsOf F)[i.toNat]? = some w ∧ y = varE w := by
  obtain ⟨t, w⟩ := z
  obtain ⟨tp, wp⟩ := p
  obtain ⟨ty, wy⟩ := y
  change (argF t tp ty).Realize (fun q => (![(t, w), (tp, wp), (ty, wy)] q.1).2 q.2) ↔ _
  have hw : w = ![w 0, w 1] := fin2_eq.mpr ⟨rfl, rfl⟩
  constructor
  · intro h
    cases t with
    | atom k =>
      cases tp with
      | pos i =>
        cases ty with
        | var k' =>
          simp only [argF] at h
          split at h
          · next k'' j hspec =>
            split_ifs at h with hk
            · subst hk
              simp only [Formula.realize_inf, realize_eqF, realize_mnF] at h
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons] at h
              obtain ⟨⟨hp0, hp1⟩, hy0, hy1⟩ := h
              refine ⟨(k, w 0, w 1), i, (k'', w j), by simp [atomE, ← hw], ?_, ?_, ?_⟩
              · simp [posE, fin2_eq, hp0, hp1]
              · rw [argsOf_getElem?]
                simp only [hspec, Option.map_some]
                rw [← hw]
              · simp [varE, fin2_eq, hy0, hy1]
            · simp at h
          · simp at h
        | _ => simp [argF] at h
      | _ => cases ty <;> simp [argF] at h
    | _ => cases tp <;> cases ty <;> simp [argF] at h
  · rintro ⟨⟨k, a, b⟩, i, ⟨k', c⟩, he, hp, hs, hy⟩
    simp only [atomE, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [posE, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [varE, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    rw [argsOf_getElem?] at hs
    obtain ⟨⟨k'', j⟩, hspec, hkj⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at hkj
    obtain ⟨rfl, rfl⟩ := hkj
    simp only [argF, hspec, ite_true, Formula.realize_inf, realize_eqF, realize_mnF]
    simp

end Semantics

end EDHard
