import Proof.Lists
import DescriptiveComplexity.Relativized

/-!
# Word specifications and the interpretations they define

A *word specification* is a list of segments. A fixed segment is one letter; a chain segment
is repeated once for each `k`-tuple of the input satisfying a formula `ψ`, in lexicographic
order, and each repetition (a *block*) is a list of items: letters, or runs of `unit` letters
whose length is the rank of a coordinate of the tuple plus a constant.

Positions of the word are tagged tuples `(s, l, κ; x)`: `s` the segment, `l` the item in the
block, `κ` the kind (`0` a letter, `1` a rank unit, `2 + i` the `i`-th constant unit), and `x`
holds the tuple of the block, padded with the minimum, its last coordinate holding the element
counted by a rank unit.
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity
open Spec (Tok)

/-- The close target of a letter of a block. -/
inductive Tgt
  | none
  | fix (d : ℕ)
  | loc (l : ℕ)

/-- An item of a block. -/
inductive Item (k : ℕ)
  | tok (t : Tok) (g : Tgt)
  | units (j : Fin k) (c : ℕ)

/-- A segment of a word specification. -/
inductive Seg (L : FirstOrder.Language.{0, 0})
  | fx (t : Tok) (g : Option ℕ)
  | ch (k : ℕ) (ψ : (L.sum Language.order).Formula (Fin k)) (items : List (Item k))

variable {L : FirstOrder.Language.{0, 0}}

/-- Number of coordinates of the tuples of a segment. -/
def Seg.kOf : Seg L → ℕ
  | .fx _ _ => 0
  | .ch k _ _ => k

/-- Number of items of a segment. -/
def Seg.nItems : Seg L → ℕ
  | .fx _ _ => 1
  | .ch _ _ items => items.length

/-- Constant units of an item. -/
def Item.cOf {k : ℕ} : Item k → ℕ
  | .tok _ _ => 0
  | .units _ c => c

/-- Total constant units of a segment. -/
def Seg.sumC : Seg L → ℕ
  | .fx _ _ => 0
  | .ch _ _ items => (items.map Item.cOf).sum

section Bounds

variable (sp : List (Seg L))

/-- Bound on the arities of the tuples. -/
def Kb : ℕ := (sp.map Seg.kOf).sum
/-- Number of segments, plus one. -/
def NS : ℕ := sp.length + 1
/-- Bound on the item indices. -/
def NL : ℕ := (sp.map Seg.nItems).sum + 1
/-- Bound on the kinds. -/
def NK : ℕ := (sp.map Seg.sumC).sum + 3

/-- Tags. -/
abbrev Tag := Fin (NS sp) × Fin (NL sp) × Fin (NK sp)

/-- Dimension. -/
abbrev dimOf : ℕ := Kb sp + 1

instance : NeZero (NS sp) := ⟨by simp [NS]⟩
instance : NeZero (NL sp) := ⟨by simp [NL]⟩
instance : NeZero (NK sp) := ⟨by simp [NK]⟩

/-- A tag from numbers. -/
def mkTag (s l κ : ℕ) : Tag sp := (Fin.ofNat _ s, Fin.ofNat _ l, Fin.ofNat _ κ)

variable {sp}

theorem kOf_le {seg : Seg L} (h : seg ∈ sp) : seg.kOf ≤ Kb sp :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem nItems_lt {seg : Seg L} (h : seg ∈ sp) : seg.nItems < NL sp :=
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem h))

theorem sumC_le {seg : Seg L} (h : seg ∈ sp) : seg.sumC + 3 ≤ NK sp :=
  Nat.add_le_add_right (List.le_sum_of_mem (List.mem_map_of_mem h)) 3

theorem mkTag_val {s l κ : ℕ} (hs : s < sp.length) (hl : l < NL sp) (hκ : κ < NK sp) :
    ((mkTag sp s l κ).1.val = s) ∧ ((mkTag sp s l κ).2.1.val = l) ∧ ((mkTag sp s l κ).2.2.val = κ) := by
  simp only [mkTag, Fin.val_ofNat]
  refine ⟨Nat.mod_eq_of_lt (by simp [NS]; omega), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hκ⟩

end Bounds

/-! ## Semantic reading of the tags -/

section Semantic

variable (sp : List (Seg L)) {A : Type} [LinearOrder A] [Fintype A] [Nonempty A]

/-- The minimum of `A`. -/
noncomputable def amin (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem amin_le (a : A) : amin A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

theorem eq_amin_iff (a : A) : a = amin A ↔ ∀ z, a ≤ z :=
  ⟨fun h z => h ▸ amin_le z, fun h => le_antisymm (h _) (amin_le a)⟩

/-- The letter of a tag. -/
def tokOf (τ : Tag sp) : Tok :=
  match sp[τ.1.val]? with
  | some (.fx t _) => t
  | some (.ch _ _ items) =>
    match items[τ.2.1.val]? with
    | some (.tok t _) => t
    | _ => .unit
  | none => .unit

/-- The kind of the target element for a local target. -/
def kindAt {k : ℕ} (items : List (Item k)) (l : ℕ) : ℕ :=
  match items[l]? with
  | some (.units _ c) => 2 + (c - 1)
  | _ => 0

/-- The close target of a tag: a fixed segment, or an item of the same block with its kind. -/
def tgtOf (τ : Tag sp) : Option (ℕ ⊕ (ℕ × ℕ)) :=
  match sp[τ.1.val]? with
  | some (.fx _ (some d)) => some (.inl (τ.1.val + d))
  | some (.ch _ _ items) =>
    match items[τ.2.1.val]? with
    | some (.tok _ (.fix d)) => some (.inl (τ.1.val + d))
    | some (.tok _ (.loc l)) => some (.inr (l, kindAt items l))
    | _ => none
  | _ => none

variable (A)

/-- Elements of the interpreted structure (before restriction to the domain). -/
abbrev El := Tag sp × (Fin (dimOf sp) → A)

variable {A}

/-- The slot coordinate. -/
def lastI : Fin (dimOf sp) := Fin.last _

/-- The tuple coordinates. -/
def tupI (i : Fin (Kb sp)) : Fin (dimOf sp) := i.castSucc

/-- The canonical tuple. -/
noncomputable def canon : Fin (dimOf sp) → A := fun _ => amin A

/-- The close target of an element. -/
noncomputable def tgtE (u : El sp A) : Option (El sp A) :=
  match tgtOf sp u.1 with
  | none => none
  | some (.inl s) => some (mkTag sp s 0 0, canon sp)
  | some (.inr (l, κ)) => some (mkTag sp u.1.1.val l κ, u.2)

/-- The domain. -/
def DomP {L : FirstOrder.Language.{0, 0}} [L.Structure A] (sp : List (Seg L)) (u : El sp A) : Prop :=
  match sp[u.1.1.val]? with
  | some (.fx _ _) => u.1.2.1.val = 0 ∧ u.1.2.2.val = 0 ∧ ∀ i, u.2 i = amin A
  | some (.ch k ψ items) =>
    ψ.Realize (fun i : Fin k => u.2 (Fin.ofNat _ i.val)) ∧
      (∀ i : Fin (dimOf sp), k ≤ i.val → i.val < Kb sp → u.2 i = amin A) ∧
      match items[u.1.2.1.val]? with
      | some (.tok _ _) => u.1.2.2.val = 0 ∧ u.2 (lastI sp) = amin A
      | some (.units j c) =>
        (u.1.2.2.val = 1 ∧ u.2 (lastI sp) < u.2 (Fin.ofNat _ j.val)) ∨
          (2 ≤ u.1.2.2.val ∧ u.1.2.2.val < c + 2 ∧ u.2 (lastI sp) = amin A)
      | none => False
  | none => False

/-- The slot value of an element. -/
def slotV (u : El sp A) : A ⊕ ℕ :=
  if u.1.2.2.val = 1 then .inl (u.2 (lastI sp)) else .inr u.1.2.2.val

/-- Order on slot values. -/
def SlotLt : A ⊕ ℕ → A ⊕ ℕ → Prop
  | .inl a, .inl b => a < b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr n, .inr m => n < m

/-- The order of the word. -/
def KeyLt (u v : El sp A) : Prop :=
  u.1.1.val < v.1.1.val ∨ (u.1.1.val = v.1.1.val ∧
    (LexLt (fun i => u.2 (tupI sp i)) (fun i => v.2 (tupI sp i)) ∨
      ((fun i => u.2 (tupI sp i)) = (fun i => v.2 (tupI sp i)) ∧
        (u.1.2.1.val < v.1.2.1.val ∨ (u.1.2.1.val = v.1.2.1.val ∧ SlotLt (slotV sp u) (slotV sp v))))))

theorem slotLt_irrefl (x : A ⊕ ℕ) : ¬ SlotLt x x := by
  cases x <;> simp [SlotLt]

theorem slotLt_asymm {x y : A ⊕ ℕ} (h : SlotLt x y) : ¬ SlotLt y x := by
  cases x <;> cases y <;> simp_all [SlotLt] <;> exact le_of_lt h

theorem keyLt_irrefl (u : El sp A) : ¬ KeyLt sp u u := by
  rintro (h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩)
  · exact lt_irrefl _ h
  · exact LexLt.irrefl _ h
  · exact lt_irrefl _ h
  · exact slotLt_irrefl _ h

theorem keyLt_asymm {u v : El sp A} (h : KeyLt sp u v) : ¬ KeyLt sp v u := by
  rintro (h' | ⟨e1, h' | ⟨e2, h' | ⟨e3, h'⟩⟩⟩) <;>
    rcases h with (h | ⟨e1', h | ⟨e2', h | ⟨e3', h⟩⟩⟩) <;>
    first
    | omega
    | exact LexLt.asymm h h'
    | exact LexLt.irrefl _ (e2 ▸ h)
    | exact LexLt.irrefl _ (e2' ▸ h')
    | exact slotLt_asymm h h'

end Semantic

/-! ## Formulas -/

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (a b : α) : (L.sum Language.order).Formula α := Term.equal (Term.var a) (Term.var b)

/-- `a ≤ b`. -/
def leF (a b : α) : (L.sum Language.order).Formula α :=
  Term.le (Term.var (Sum.inl a)) (Term.var (Sum.inl b))

/-- `a < b`. -/
def ltF (a b : α) : (L.sum Language.order).Formula α := ∼(leF b a)

/-- `a` is the minimum. -/
def isMinF (a : α) : (L.sum Language.order).Formula α :=
  BoundedFormula.all (Term.le (Term.var (Sum.inl a)) (Term.var (Sum.inr 0)))

variable {A : Type} [L.Structure A] [LinearOrder A] (v : α → A)

@[simp] theorem realize_eqF (a b : α) : (eqF (L := L) a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_leF (a b : α) : (leF (L := L) a b).Realize v ↔ v a ≤ v b := by
  simp only [leF, Formula.Realize, Term.realize_le, Term.realize_var, Sum.elim_inl]

@[simp] theorem realize_ltF (a b : α) : (ltF (L := L) a b).Realize v ↔ v a < v b := by
  simp only [ltF, Formula.realize_not, realize_leF, not_le]

@[simp] theorem realize_isMinF (a : α) : (isMinF (L := L) a).Realize v ↔ ∀ z, v a ≤ z := by
  simp only [isMinF, Formula.Realize, BoundedFormula.realize_all, Term.realize_le, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  have : ∀ z : A, Fin.snoc (α := fun _ => A) (default : Fin 0 → A) z 0 = z := fun z => by
    simp [Fin.snoc]
  simp only [this]

theorem realize_ite (c : Prop) [Decidable c] (φ ψ : (L.sum Language.order).Formula α) :
    (if c then φ else ψ).Realize v ↔ (if c then φ.Realize v else ψ.Realize v) := by
  split_ifs <;> rfl

end Formulas

section Interp

variable (sp : List (Seg L))

/-- The domain formula. -/
noncomputable def DomF (τ : Tag sp) : (L.sum Language.order).Formula (Fin (dimOf sp)) :=
  match sp[τ.1.val]? with
  | some (.fx _ _) => if τ.2.1.val = 0 ∧ τ.2.2.val = 0 then Formula.iInf fun i => isMinF i else ⊥
  | some (.ch k ψ items) =>
    ψ.relabel (fun i : Fin k => Fin.ofNat _ i.val) ⊓
      Formula.iInf (fun i : Fin (dimOf sp) => if k ≤ i.val ∧ i.val < Kb sp then isMinF i else ⊤) ⊓
      match items[τ.2.1.val]? with
      | some (.tok _ _) => if τ.2.2.val = 0 then isMinF (lastI sp) else ⊥
      | some (.units j c) =>
        (if τ.2.2.val = 1 then ltF (lastI sp) (Fin.ofNat _ j.val) else ⊥) ⊔
          (if 2 ≤ τ.2.2.val ∧ τ.2.2.val < c + 2 then isMinF (lastI sp) else ⊥)
      | none => ⊥
  | none => ⊥

/-- First argument coordinates. -/
abbrev U (i : Fin (dimOf sp)) : Fin 2 × Fin (dimOf sp) := (0, i)
/-- Second argument coordinates. -/
abbrev V (i : Fin (dimOf sp)) : Fin 2 × Fin (dimOf sp) := (1, i)

/-- The formula of the order. -/
noncomputable def LtF (τ τ' : Tag sp) : (L.sum Language.order).Formula (Fin 2 × Fin (dimOf sp)) :=
  if τ.1.val < τ'.1.val then ⊤ else if τ'.1.val < τ.1.val then ⊥ else
    Formula.iSup (fun i : Fin (Kb sp) =>
      Formula.iInf (fun j : Fin (Kb sp) =>
        if j < i then eqF (U sp (tupI sp j)) (V sp (tupI sp j)) else ⊤) ⊓
        ltF (U sp (tupI sp i)) (V sp (tupI sp i))) ⊔
    (Formula.iInf (fun i : Fin (Kb sp) => eqF (U sp (tupI sp i)) (V sp (tupI sp i))) ⊓
      (if τ.2.1.val < τ'.2.1.val then ⊤ else if τ'.2.1.val < τ.2.1.val then ⊥ else
        if τ.2.2.val = 1 ∧ τ'.2.2.val = 1 then ltF (U sp (lastI sp)) (V sp (lastI sp))
        else if τ.2.2.val = 1 then ⊤ else if τ'.2.2.val = 1 then ⊥
        else if τ.2.2.val < τ'.2.2.val then ⊤ else ⊥))

/-- The formula of a letter. -/
def LabF (τ : Tag sp) (t : Tok) : (L.sum Language.order).Formula (Fin 1 × Fin (dimOf sp)) :=
  if tokOf sp τ = t then ⊤ else ⊥

/-- The formula of `close`. -/
noncomputable def CloseF (τ τ' : Tag sp) : (L.sum Language.order).Formula (Fin 2 × Fin (dimOf sp)) :=
  match tgtOf sp τ with
  | none => ⊥
  | some (.inl s) => if τ' = mkTag sp s 0 0 then Formula.iInf fun i => isMinF (V sp i) else ⊥
  | some (.inr (l, κ)) =>
    if τ' = mkTag sp τ.1.val l κ then Formula.iInf fun i => eqF (V sp i) (U sp i) else ⊥

/-- The interpretation defined by a word specification. -/
noncomputable def interp : RelFOInterpretation (L.sum Language.order) Spec.L (Tag sp) (dimOf sp) where
  relFormula := fun {n} R τs =>
    match n, R with
    | _, Spec.Rel.lt => LtF sp (τs 0) (τs 1)
    | _, Spec.Rel.lab t => LabF sp (τs 0) t
    | _, Spec.Rel.close => CloseF sp (τs 0) (τs 1)
  domFormula := DomF sp

variable {sp} {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem realize_DomF (u : El sp A) : (DomF sp u.1).Realize u.2 ↔ DomP sp u := by
  unfold DomF DomP
  rcases u with ⟨τ, x⟩
  dsimp only
  cases hs : sp[τ.1.val]? with
  | none => simp
  | some seg =>
    cases seg with
    | fx t g =>
      simp only [realize_ite, Formula.realize_iInf, realize_isMinF, ← eq_amin_iff]
      split_ifs with h
      · simp [h]
      · simp only [Formula.realize_bot, false_iff]; tauto
    | ch k ψ items =>
      simp only [Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf, realize_ite,
        realize_isMinF, ← eq_amin_iff, Formula.realize_top, and_assoc]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · apply forall_congr'; intro i
        split_ifs with h
        · exact ⟨fun h' _ _ => h', fun h' => h' h.1 h.2⟩
        · exact ⟨fun _ h1 h2 => absurd ⟨h1, h2⟩ h, fun _ => trivial⟩
      · cases hi : items[τ.2.1.val]? with
        | none => simp
        | some it =>
          cases it with
          | tok t g =>
            simp only [realize_ite, realize_isMinF, ← eq_amin_iff]
            split_ifs with h
            · simp [h]
            · simp [h]
          | units j c =>
            simp only [Formula.realize_sup, realize_ite, realize_ltF, realize_isMinF, ← eq_amin_iff]
            split_ifs <;> simp_all

theorem realize_LabF (τ : Tag sp) (t : Tok) (w : Fin 1 × Fin (dimOf sp) → A) :
    (LabF sp τ t).Realize w ↔ tokOf sp τ = t := by
  unfold LabF; split_ifs with h <;> simp [h]

theorem realize_LtF (τ τ' : Tag sp) (w : Fin 2 × Fin (dimOf sp) → A) :
    (LtF sp τ τ').Realize w ↔ KeyLt sp (τ, fun i => w (0, i)) (τ', fun i => w (1, i)) := by
  unfold LtF KeyLt slotV
  dsimp only
  have hlex : (Formula.iSup (fun i : Fin (Kb sp) =>
      Formula.iInf (fun j : Fin (Kb sp) =>
        if j < i then eqF (L := L) (U sp (tupI sp j)) (V sp (tupI sp j)) else ⊤) ⊓
        ltF (L := L) (U sp (tupI sp i)) (V sp (tupI sp i)))).Realize w ↔
      LexLt (fun i => w (0, tupI sp i)) (fun i => w (1, tupI sp i)) := by
    simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf, realize_ite,
      realize_eqF, Formula.realize_top, realize_ltF, LexLt]
    apply exists_congr; intro i
    apply and_congr _ Iff.rfl
    apply forall_congr'; intro j
    split_ifs with h <;> simp [h]
  have heq : (Formula.iInf (fun i : Fin (Kb sp) =>
      eqF (L := L) (U sp (tupI sp i)) (V sp (tupI sp i)))).Realize w ↔
      (fun i => w (0, tupI sp i)) = (fun i => w (1, tupI sp i)) := by
    simp only [Formula.realize_iInf, realize_eqF, funext_iff]
  simp only [realize_ite, Formula.realize_sup, Formula.realize_inf, hlex, heq]
  rcases lt_trichotomy τ.1.val τ'.1.val with h1 | h1 | h1
  · rw [if_pos h1]; exact iff_of_true (Formula.realize_top.mpr trivial) (Or.inl h1)
  · rw [if_neg (by omega), if_neg (by omega)]
    simp only [h1, lt_irrefl, false_or, true_and]
    apply or_congr Iff.rfl; apply and_congr Iff.rfl
    rcases lt_trichotomy τ.2.1.val τ'.2.1.val with h2 | h2 | h2
    · rw [if_pos h2]; exact iff_of_true (Formula.realize_top.mpr trivial) (Or.inl h2)
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [h2, lt_irrefl, false_or, true_and]
      by_cases k1 : τ.2.2.val = 1 <;> by_cases k2 : τ'.2.2.val = 1
      · simp [k1, k2, SlotLt]
      · simp [k1, k2, SlotLt]
      · simp [k1, k2, SlotLt]
      · simp only [k1, k2, and_false, if_false, SlotLt]
        split_ifs with h3 <;> simp [h3]
    · rw [if_neg (by omega), if_pos h2]
      simp only [Formula.realize_bot, false_iff, not_or, not_and]
      exact ⟨by omega, fun _ => by omega⟩
  · rw [if_neg (by omega), if_pos h1]
    simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨by omega, fun h => by omega⟩

theorem realize_CloseF (τ τ' : Tag sp) (w : Fin 2 × Fin (dimOf sp) → A) :
    (CloseF sp τ τ').Realize w ↔ tgtE sp (τ, fun i => w (0, i)) = some (τ', fun i => w (1, i)) := by
  unfold CloseF tgtE
  dsimp only
  cases tgtOf sp τ with
  | none => simp
  | some r =>
    rcases r with s | ⟨l, κ⟩
    · simp only [realize_ite, Formula.realize_iInf, realize_isMinF, ← eq_amin_iff,
        Formula.realize_bot, Option.some.injEq, Prod.mk.injEq]
      split_ifs with h
      · simp only [h, true_and, canon, funext_iff]
        exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
      · simp only [false_iff, not_and]; intro h'; exact absurd h'.symm h
    · simp only [realize_ite, Formula.realize_iInf, realize_eqF, Formula.realize_bot,
        Option.some.injEq, Prod.mk.injEq]
      split_ifs with h
      · simp only [h, true_and, funext_iff]
        exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
      · simp only [false_iff, not_and]; intro h'; exact absurd h'.symm h

end Interp

end Proof
