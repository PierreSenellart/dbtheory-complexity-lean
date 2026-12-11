import Proof.PHom
import Proof.Bin

/-!
# The annotated CQ drawn from a wide tile system

The output of the hardness reduction, as a structure defined semantically. Its elements are
tagged 8-tuples of the input. *Base* elements (tag `Sum.inl b`) use two coordinates: the
head, two positions, the examples, the values and the relation names. *Atoms* (tag
`Sum.inr k`) carry the four components owner, relation, first and second argument, two
coordinates each.

The Boolean query has positive examples, one per digit `d` plus a unit example, and one
negative example `B` (present when the instance's order is linear). The product of the
positive examples is the `2ⁿ × 2ⁿ` grid with its two successor relations; `B` holds the
tiles, decorated with a bottom-row mode and two acceptance flags.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Spec (IsHead IsQAtom IsPos IsNeg IsIdx Lt Fact Rel Entry)

/-- Tags of base elements. -/
inductive BT
  | hd | ix0 | ix1 | exD | exU | exN
  | vA (a b : Bool) | vU | vB (r c s : Bool)
  | rH | rV | rSeg | rNS | rBR | rCell | rStart | rEL | rER | rBot | rTop
  deriving DecidableEq, Fintype

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Kinds of atoms. -/
inductive AK
  | dCell (a b : Bool) | dH (a b a' : Bool) | dV (a b b' : Bool) | dStart | dEL (b : Bool)
  | dER (b : Bool) | dBot (a : Bool) | dTop | dSeg (a : Bool) | dNS (a : Bool) | dBR (a : Bool)
  | uCell | uH | uV | uStart | uEL | uER | uBot | uTop | uSeg | uNS | uBR
  | nCell (r c s : Bool) | nH (r c s r' c' s' : Bool) | nV (r c s r' c' s' : Bool)
  | nEL (r c s : Bool) | nER (r c s : Bool) | nStart (r c s : Bool) | nBot (r c s : Bool)
  | nTop (r c s : Bool) | nSeg (r c : Bool) | nNS (r c s : Bool) | nBR (r c s : Bool)
  deriving DecidableEq, Fintype

/-- The tags of the output. -/
abbrev OTag : Type := BT ⊕ AK

/-- The owner of an atom. -/
def ownerTag : AK → BT
  | .dCell .. | .dH .. | .dV .. | .dStart | .dEL .. | .dER .. | .dBot .. | .dTop | .dSeg ..
  | .dNS .. | .dBR .. => .exD
  | .uCell | .uH | .uV | .uStart | .uEL | .uER | .uBot | .uTop | .uSeg | .uNS | .uBR => .exU
  | _ => .exN

/-- The relation name of an atom. -/
def relTag : AK → BT
  | .dCell .. | .uCell | .nCell .. => .rCell
  | .dH .. | .uH | .nH .. => .rH
  | .dV .. | .uV | .nV .. => .rV
  | .dStart | .uStart | .nStart .. => .rStart
  | .dEL .. | .uEL | .nEL .. => .rEL
  | .dER .. | .uER | .nER .. => .rER
  | .dBot .. | .uBot | .nBot .. => .rBot
  | .dTop | .uTop | .nTop .. => .rTop
  | .dSeg .. | .uSeg | .nSeg .. => .rSeg
  | .dNS .. | .uNS | .nNS .. => .rNS
  | .dBR .. | .uBR | .nBR .. => .rBR

/-- The first argument of an atom. -/
def v0Tag : AK → BT
  | .dCell a b => .vA a b
  | .dH a b _ => .vA a b
  | .dV a b _ => .vA a b
  | .dStart => .vA false false
  | .dEL b => .vA false b
  | .dER b => .vA true b
  | .dBot a => .vA a false
  | .dTop => .vA true true
  | .dSeg a | .dNS a | .dBR a => .vA a false
  | .uCell | .uH | .uV | .uStart | .uEL | .uER | .uBot | .uTop | .uSeg | .uNS | .uBR => .vU
  | .nCell r c s | .nEL r c s | .nER r c s | .nStart r c s | .nBot r c s | .nTop r c s
  | .nNS r c s | .nBR r c s => .vB r c s
  | .nH r c s _ _ _ | .nV r c s _ _ _ => .vB r c s
  | .nSeg r c => .vB r c true

/-- The second argument of an atom. -/
def v1Tag : AK → BT
  | .dCell a b => .vA a b
  | .dH _ b a' => .vA a' b
  | .dV a _ b' => .vA a b'
  | .dStart => .vA false false
  | .dEL b => .vA false b
  | .dER b => .vA true b
  | .dBot a => .vA a false
  | .dTop => .vA true true
  | .dSeg a | .dNS a | .dBR a => .vA a false
  | .uCell | .uH | .uV | .uStart | .uEL | .uER | .uBot | .uTop | .uSeg | .uNS | .uBR => .vU
  | .nCell r c s | .nEL r c s | .nER r c s | .nStart r c s | .nBot r c s | .nTop r c s
  | .nNS r c s | .nBR r c s => .vB r c s
  | .nH _ _ _ r' c' s' | .nV _ _ _ r' c' s' => .vB r' c' s'
  | .nSeg r c => .vB r c true

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The least element of the ambient order: the filler of unused coordinates. -/
def IsM (x : A) : Prop := ∀ y, x ≤ y

/-- `d` is in the cell of `u` on the file of the bottom row. -/
def InSeg (d u : A) : Prop := WTLe d u ∧ WTHasFirst d

/-- `u` names a cell of the bottom row that is a position. -/
def Good (u : A) : Prop := WTHasFirst u ∧ ∀ y, InSeg y u → WTDig y

/-- The bit pattern of an increment with carry digit `d'`, read at the digit `d`. -/
def HPat (d d' : A) (a a' : Bool) : Prop :=
  (WMLt WTLe d d' ∧ a = a') ∨ (d = d' ∧ a = false ∧ a' = true) ∨
    (WMLt WTLe d' d ∧ a = true ∧ a' = false)

/-- The coordinates of a canonical base element. -/
def CanonB : BT → A → A → Prop
  | .exD, x0, x1 => WTDig x0 ∧ IsM x1
  | .rH, x0, x1 => WTDig x0 ∧ IsM x1
  | .rV, x0, x1 => WTDig x0 ∧ IsM x1
  | .rBR, x0, x1 => WTDig x0 ∧ IsM x1
  | .vB _ _ s, x0, x1 => WTTile x0 ∧ (s = true → Good x1) ∧ (s = false → IsM x1)
  | .rSeg, x0, x1 => Good x0 ∧ IsM x1
  | .rNS, x0, x1 => Good x0 ∧ WTDig x1
  | _, x0, x1 => IsM x0 ∧ IsM x1

/-- The specific condition of each kind of atom, on its coordinates. -/
def Rule : AK → (Fin 8 → A) → Prop
  | .dH a _ a', c => HPat (c 0) (c 2) a a'
  | .dV _ b b', c => HPat (c 0) (c 2) b b'
  | .dSeg a, c => (a = true ↔ InSeg (c 0) (c 2))
  | .dNS a, c => c 0 = c 3 → (a = true ↔ ¬ InSeg (c 3) (c 2))
  | .dBR a, c => c 0 = c 2 → a = true
  | .nCell .., c => c 4 = c 6 ∧ c 5 = c 7
  | .nH r _ _ r' _ _, c => WTHoriz (c 4) (c 6) ∧ (r' = true → r = true ∨ WTAcc (c 6))
  | .nV _ cc _ r' c' _, c => WTVert (c 4) (c 6) ∧ (c' = true → cc = true ∨ r' = true)
  | .nEL r _ _, c => c 4 = c 6 ∧ c 5 = c 7 ∧ WTEdgeL (c 4) ∧ (r = true → WTAcc (c 4))
  | .nER .., c => c 4 = c 6 ∧ c 5 = c 7 ∧ WTEdgeR (c 4)
  | .nStart .., c => c 4 = c 6 ∧ c 5 = c 7 ∧ WTStart (c 4)
  | .nBot r c' _, c => c 4 = c 6 ∧ c 5 = c 7 ∧ (c' = true → r = true)
  | .nTop _ c' _, c => c 4 = c 6 ∧ c 5 = c 7 ∧ c' = true
  | .nSeg .., c => c 4 = c 6 ∧ c 5 = c 7 ∧ c 5 = c 2 ∧ WTFirst (c 2) (c 4)
  | .nNS _ _ s, c => c 4 = c 6 ∧ c 5 = c 7 ∧ ¬ (s = true ∧ c 5 = c 2)
  | .nBR _ _ s, c => c 4 = c 6 ∧ c 5 = c 7 ∧ (s = true ∨ WTBase (c 4))
  | _, _ => True

/-- The validity of an atom: canonical components, and its specific condition. -/
def AValid (k : AK) (c : Fin 8 → A) : Prop :=
  CanonB (ownerTag k) (c 0) (c 1) ∧ CanonB (relTag k) (c 2) (c 3) ∧
    CanonB (v0Tag k) (c 4) (c 5) ∧ CanonB (v1Tag k) (c 6) (c 7) ∧ Rule k c

end Sem

/-- The universe of the output. -/
def OutT (A : Type) : Type := OTag × (Fin 8 → A)

instance (A : Type) [Finite A] : Finite (OutT A) := inferInstanceAs (Finite (OTag × (Fin 8 → A)))

/-- The atom element of a kind and coordinates. -/
def mkA {A : Type} (k : AK) (c : Fin 8 → A) : OutT A := (.inr k, c)

@[simp] theorem mkA_fst {A : Type} (k : AK) (c : Fin 8 → A) : (mkA k c).1 = .inr k := rfl
@[simp] theorem mkA_snd {A : Type} (k : AK) (c : Fin 8 → A) : (mkA k c).2 = c := rfl

section Struct

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- `z` is the base element with tag `b` and coordinates `x0, x1`. -/
def BaseAt (b : BT) (x0 x1 : A) (z : OutT A) : Prop :=
  z.1 = .inl b ∧ z.2 0 = x0 ∧ z.2 1 = x1 ∧ ∀ i : Fin 8, 2 ≤ i.val → IsM (z.2 i)

/-- `z` is a canonical base element with tag `b`. -/
def IsBase (b : BT) (z : OutT A) : Prop := BaseAt b (z.2 0) (z.2 1) z ∧ CanonB b (z.2 0) (z.2 1)

/-- The facts of the examples. -/
def FactS (e a : OutT A) : Prop :=
  ∃ k, a.1 = .inr k ∧ AValid k a.2 ∧ BaseAt (ownerTag k) (a.2 0) (a.2 1) e

/-- The relation names of the atoms. -/
def RelS (a r : OutT A) : Prop :=
  ∃ k, a.1 = .inr k ∧ AValid k a.2 ∧ BaseAt (relTag k) (a.2 2) (a.2 3) r

/-- The arguments of the atoms. -/
def EntryS (l k v : OutT A) : Prop :=
  ∃ kk, l.1 = .inr kk ∧ AValid kk l.2 ∧
    ((IsBase .ix0 k ∧ BaseAt (v0Tag kk) (l.2 4) (l.2 5) v) ∨
      (IsBase .ix1 k ∧ BaseAt (v1Tag kk) (l.2 6) (l.2 7) v))

variable (A) in
/-- **The output structure.** -/
instance outStr : Spec.L.Structure (OutT A) where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} R xs => match n, R with
    | _, .isHead => IsBase .hd (xs 0)
    | _, .isQAtom => False
    | _, .isPos => IsBase .exD (xs 0) ∨ IsBase .exU (xs 0)
    | _, .isNeg => Lin A ∧ IsBase .exN (xs 0)
    | _, .isIdx => IsBase .ix0 (xs 0) ∨ IsBase .ix1 (xs 0)
    | _, .lt => IsBase .ix0 (xs 0) ∧ IsBase .ix1 (xs 1)
    | _, .fact => FactS (xs 0) (xs 1)
    | _, .rel => RelS (xs 0) (xs 1)
    | _, .entry => EntryS (xs 0) (xs 1) (xs 2)

theorem isHead_iff (z : OutT A) : IsHead z ↔ IsBase .hd z := Iff.rfl
theorem isQAtom_iff (z : OutT A) : IsQAtom z ↔ False := Iff.rfl
theorem isPos_iff (z : OutT A) : IsPos z ↔ IsBase .exD z ∨ IsBase .exU z := Iff.rfl
theorem isNeg_iff (z : OutT A) : IsNeg z ↔ Lin A ∧ IsBase .exN z := Iff.rfl
theorem isIdx_iff (z : OutT A) : IsIdx z ↔ IsBase .ix0 z ∨ IsBase .ix1 z := Iff.rfl
theorem lt_iff (z z' : OutT A) : Lt z z' ↔ IsBase .ix0 z ∧ IsBase .ix1 z' := Iff.rfl
theorem fact_iff (e a : OutT A) : Fact e a ↔ FactS e a := Iff.rfl
theorem rel_iff (a r : OutT A) : Rel a r ↔ RelS a r := Iff.rfl
theorem entry_iff (l k v : OutT A) : Entry l k v ↔ EntryS l k v := Iff.rfl

theorem isM_unique {x y : A} (hx : IsM x) (hy : IsM y) : x = y := le_antisymm (hx y) (hy x)

/-- The base element with given tag and coordinates. -/
def mkB (m : A) (b : BT) (x0 x1 : A) : OutT A := (.inl b, ![x0, x1, m, m, m, m, m, m])

variable {m : A} (hm : IsM m)
include hm

theorem baseAt_iff (b : BT) (x0 x1 : A) (z : OutT A) : BaseAt b x0 x1 z ↔ z = mkB m b x0 x1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨t, f⟩ := z
    simp only at h1 h2 h3 h4
    subst h1
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · exact h2
    · exact h3
    all_goals exact isM_unique (h4 _ (by decide)) hm
  · rintro rfl
    refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
    fin_cases i <;> first | exact hm | (exfalso; simp at hi)

theorem baseAt_mkB (b : BT) (x0 x1 : A) : BaseAt b x0 x1 (mkB m b x0 x1) :=
  (baseAt_iff hm b x0 x1 _).mpr rfl

theorem isBase_iff (b : BT) (z : OutT A) :
    IsBase b z ↔ ∃ x0 x1, CanonB b x0 x1 ∧ z = mkB m b x0 x1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h2, (baseAt_iff hm _ _ _ _).mp h1⟩
  · rintro ⟨x0, x1, h, rfl⟩
    exact ⟨baseAt_mkB hm _ _ _, by simpa [mkB] using h⟩

theorem mkB_inj {b b' : BT} {x0 x1 y0 y1 : A} (h : mkB m b x0 x1 = mkB m b' y0 y1) :
    b = b' ∧ x0 = y0 ∧ x1 = y1 := by
  have h' : ((Sum.inl b, ![x0, x1, m, m, m, m, m, m]) : OTag × (Fin 8 → A)) =
      (Sum.inl b', ![y0, y1, m, m, m, m, m, m]) := h
  simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
  refine ⟨h'.1, by simpa using congrFun h'.2 0, by simpa using congrFun h'.2 1⟩

end Struct

section Props

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]
variable {m : A} (hm : IsM m)
include hm

theorem canonB_m_iff {b : BT} (hb : b = .hd ∨ b = .ix0 ∨ b = .ix1 ∨ b = .exU ∨ b = .exN)
    (x0 x1 : A) : CanonB b x0 x1 ↔ IsM x0 ∧ IsM x1 := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact Iff.rfl

theorem isBase_m_iff {b : BT} (hb : b = .hd ∨ b = .ix0 ∨ b = .ix1 ∨ b = .exU ∨ b = .exN)
    (z : OutT A) : IsBase b z ↔ z = mkB m b m m := by
  rw [isBase_iff hm]
  constructor
  · rintro ⟨x0, x1, h, rfl⟩
    rw [canonB_m_iff hm hb] at h
    rw [isM_unique h.1 hm, isM_unique h.2 hm]
  · rintro rfl
    exact ⟨m, m, (canonB_m_iff hm hb m m).mpr ⟨hm, hm⟩, rfl⟩

/-- The two positions. -/
abbrev i0 (m : A) : OutT A := mkB m .ix0 m m
abbrev i1 (m : A) : OutT A := mkB m .ix1 m m

theorem entryS_iff (l k v : OutT A) : EntryS l k v ↔ ∃ kk, l.1 = .inr kk ∧ AValid kk l.2 ∧
    ((k = i0 m ∧ v = mkB m (v0Tag kk) (l.2 4) (l.2 5)) ∨
      (k = i1 m ∧ v = mkB m (v1Tag kk) (l.2 6) (l.2 7))) := by
  simp only [EntryS, isBase_m_iff hm (b := .ix0) (by simp), isBase_m_iff hm (b := .ix1) (by simp),
    baseAt_iff hm]

theorem i0_ne_i1 : i0 m ≠ i1 m := fun h => by
  have := (mkB_inj hm h).1; cases this

theorem isAtomEl_imp {a : OutT A} (ha : IsAtomEl a) : ∃ k, a.1 = .inr k ∧ AValid k a.2 := by
  rcases ha with ha | ⟨e, -, ⟨k, h1, h2, -⟩⟩
  · exact ha.elim
  · exact ⟨k, h1, h2⟩

theorem hasEntry_iff_out {a : OutT A} (ha : IsAtomEl a) (k : OutT A) :
    HasEntry a k ↔ (k = i0 m ∨ k = i1 m) := by
  obtain ⟨kk, h1, h2⟩ := isAtomEl_imp hm ha
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨kk', -, -, h⟩ := (entryS_iff hm a k v).mp hv
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨mkB m (v0Tag kk) (a.2 4) (a.2 5),
        (entryS_iff hm a (i0 m) _).mpr ⟨kk, h1, h2, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨mkB m (v1Tag kk) (a.2 6) (a.2 7),
        (entryS_iff hm a (i1 m) _).mpr ⟨kk, h1, h2, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem not_headPos (k : OutT A) : ¬ HeadPos k := by
  rintro ⟨h, x, hh, hx⟩
  obtain ⟨kk, h1, -⟩ := hx
  rw [isHead_iff, isBase_m_iff hm (by simp)] at hh
  subst hh
  simp [mkB] at h1

theorem wf_out : Spec.WF (OutT A) := by
  have hix : ∀ z : OutT A, IsIdx z ↔ z = i0 m ∨ z = i1 m := fun z => by
    rw [isIdx_iff, isBase_m_iff hm (by simp), isBase_m_iff hm (by simp)]
  have hlt : ∀ z z' : OutT A, Lt z z' ↔ z = i0 m ∧ z' = i1 m := fun z z' => by
    rw [lt_iff, isBase_m_iff hm (by simp), isBase_m_iff hm (by simp)]
  have hne := i0_ne_i1 hm
  refine ⟨⟨mkB m .hd m m, (isBase_m_iff hm (by simp) _).mpr rfl, fun h' hh' =>
      (isBase_m_iff hm (by simp) _).mp hh'⟩, fun k hk => ?_, fun k k' k'' ⟨h1, h2⟩ => ?_,
    fun k k' ⟨h1, h2⟩ => ?_, fun l k x hx => ?_, fun l k x x' ⟨h1, h2⟩ => ?_,
    fun l k x k' ⟨h1, h2, h3⟩ => ?_, fun a r r' ⟨h1, h2⟩ => ?_, fun a ha => ha.elim,
    fun e a ⟨kk, h1, h2, _⟩ => ⟨mkB m (relTag kk) (a.2 2) (a.2 3), kk, h1, h2, baseAt_mkB hm _ _ _⟩⟩
  · obtain ⟨h1, h2⟩ := (hlt k k).mp hk
    exact hne (h1.symm.trans h2)
  · obtain ⟨-, h1⟩ := (hlt _ _).mp h1
    obtain ⟨h2, -⟩ := (hlt _ _).mp h2
    exact absurd (h2.symm.trans h1) hne
  · rcases (hix k).mp h1 with rfl | rfl <;> rcases (hix k').mp h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((hlt _ _).mpr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr ((hlt _ _).mpr ⟨rfl, rfl⟩))
    · exact Or.inl rfl
  · obtain ⟨kk, -, -, h⟩ := (entryS_iff hm l k x).mp hx
    rw [hix]
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨kk, e1, -, h⟩ := (entryS_iff hm l k x).mp h1
    obtain ⟨kk', e2, -, h'⟩ := (entryS_iff hm l k x').mp h2
    rw [e1, Sum.inr.injEq] at e2
    subst e2
    rcases h with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rcases h' with ⟨hk', rfl⟩ | ⟨hk', rfl⟩
    · rfl
    · exact absurd (hk.symm.trans hk') hne
    · exact absurd (hk'.symm.trans hk) hne
    · rfl
  · obtain ⟨kk, e1, e2, -⟩ := (entryS_iff hm l k x).mp h1
    obtain ⟨rfl, -⟩ := (hlt _ _).mp h3
    exact ⟨mkB m (v0Tag kk) (l.2 4) (l.2 5),
      (entryS_iff hm l (i0 m) _).mpr ⟨kk, e1, e2, Or.inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨k1, e1, -, b1⟩ := (rel_iff a r).mp h1
    obtain ⟨k2, e2, -, b2⟩ := (rel_iff a r').mp h2
    rw [e1, Sum.inr.injEq] at e2
    subst e2
    rw [baseAt_iff hm] at b1 b2
    rw [b1, b2]

theorem structWF_out : StructWF (OutT A) := by
  refine ⟨fun a b ha hb _ k => ?_, fun h k k' x hh hx => ?_, fun h k x hh hx => ?_,
    fun e _ h hh k => ?_⟩
  · rw [hasEntry_iff_out hm ha, hasEntry_iff_out hm hb]
  · exact absurd ⟨h, x, hh, hx⟩ (not_headPos hm k)
  · exact absurd ⟨h, x, hh, hx⟩ (not_headPos hm k)
  · rw [isHead_iff, isBase_m_iff hm (by simp)] at hh
    subst hh
    have hno : ∀ z : OutT A, (∃ b, z.1 = Sum.inl b) → ¬ HasEntry z k := by
      rintro z ⟨b, hz⟩ ⟨v, hv⟩
      obtain ⟨kk, h1, -⟩ := (entry_iff _ _ _).mp hv
      rw [hz] at h1; cases h1
    have he : ∃ b, e.1 = Sum.inl b := by
      rcases ‹IsPos e ∨ IsNeg e› with he | he
      · rcases he with ⟨⟨he, -⟩, -⟩ | ⟨⟨he, -⟩, -⟩
        · exact ⟨_, he⟩
        · exact ⟨_, he⟩
      · obtain ⟨-, ⟨he, -⟩, -⟩ := he
        exact ⟨_, he⟩
    exact iff_of_false (hno e he) (hno _ ⟨_, rfl⟩)

end Props

end Proof
